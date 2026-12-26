module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TruthMines.Results.PazMatrixAlgebraLength.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Matrix-Algebra Length and Specht Unitary-Similarity Terseness: Foundational Lemmas

Building on the core definitions (`exactWordSet`, `wordSet`, `wordSpan`, `generatedSubalgebra`,
`subsetLength`, `StarWord`, `IsUnitarilySimilar`, `TracesAgreeUpTo`, `AllStarTracesAgree`,
`IsSpechtTerseAt`, `spechtTerseness`, and the shortcut length/terseness bounds) from
`Statement.lean`, this module develops the basic ascending-chain, stabilization, and `StarWord`
lemmas used throughout the proofs.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

@[expose] public section

namespace TruthMines.Results.PazMatrixAlgebraLength

section MatrixLength

variable (F : Type*) [Field F] {n : ℕ}

theorem one_mem_exactWordSet_zero {R : Type*} [Semiring R] {m : ℕ}
    (S : Set (Matrix (Fin m) (Fin m) R)) :
    (1 : Matrix (Fin m) (Fin m) R) ∈ exactWordSet S 0 :=
  rfl

theorem one_mem_wordSet {R : Type*} [Semiring R] {m : ℕ}
    (S : Set (Matrix (Fin m) (Fin m) R)) (k : ℕ) :
    (1 : Matrix (Fin m) (Fin m) R) ∈ wordSet S k :=
  ⟨0, Nat.zero_le k, rfl⟩

theorem one_mem_wordSpan (S : Set (Matrix (Fin n) (Fin n) F)) (k : ℕ) :
    (1 : Matrix (Fin n) (Fin n) F) ∈ wordSpan F S k :=
  Submodule.subset_span (one_mem_wordSet S k)

theorem mem_wordSet_one_of_mem {R : Type*} [Semiring R] {m : ℕ}
    {S : Set (Matrix (Fin m) (Fin m) R)} {A : Matrix (Fin m) (Fin m) R} (hA : A ∈ S) :
    A ∈ wordSet S 1 :=
  ⟨1, le_rfl, A, hA, 1, rfl, (mul_one A).symm⟩

theorem subset_wordSpan_one (S : Set (Matrix (Fin n) (Fin n) F)) :
    S ⊆ (wordSpan F S 1 : Set (Matrix (Fin n) (Fin n) F)) :=
  fun _ hA => Submodule.subset_span (mem_wordSet_one_of_mem hA)

theorem wordSet_mono {R : Type*} [Semiring R] {m : ℕ}
    (S : Set (Matrix (Fin m) (Fin m) R)) {j k : ℕ} (hjk : j ≤ k) :
    wordSet S j ⊆ wordSet S k := by
  rintro M ⟨i, hi, hM⟩
  exact ⟨i, le_trans hi hjk, hM⟩

theorem wordSpan_mono (S : Set (Matrix (Fin n) (Fin n) F)) {j k : ℕ} (hjk : j ≤ k) :
    wordSpan F S j ≤ wordSpan F S k :=
  Submodule.span_mono (wordSet_mono S hjk)

theorem mul_mem_exactWordSet {R : Type*} [Semiring R] {m : ℕ}
    {S : Set (Matrix (Fin m) (Fin m) R)} {i j : ℕ}
    {U V : Matrix (Fin m) (Fin m) R}
    (hU : U ∈ exactWordSet S i) (hV : V ∈ exactWordSet S j) :
    U * V ∈ exactWordSet S (i + j) := by
  induction i generalizing U with
  | zero =>
      rcases hU with rfl
      simpa [Nat.zero_add] using hV
  | succ i ih =>
      rcases hU with ⟨A, hA, W, hW, rfl⟩
      rw [Nat.succ_add]
      exact ⟨A, hA, W * V, ih hW, mul_assoc A W V⟩

theorem mul_mem_wordSet {R : Type*} [Semiring R] {m : ℕ}
    {S : Set (Matrix (Fin m) (Fin m) R)} {i j : ℕ}
    {U V : Matrix (Fin m) (Fin m) R}
    (hU : U ∈ wordSet S i) (hV : V ∈ wordSet S j) :
    U * V ∈ wordSet S (i + j) := by
  rcases hU with ⟨i', hi', hU'⟩
  rcases hV with ⟨j', hj', hV'⟩
  exact ⟨i' + j', Nat.add_le_add hi' hj', mul_mem_exactWordSet hU' hV'⟩

theorem mul_mem_wordSpan (S : Set (Matrix (Fin n) (Fin n) F)) {i j : ℕ}
    {U V : Matrix (Fin n) (Fin n) F}
    (hU : U ∈ wordSpan F S i) (hV : V ∈ wordSpan F S j) :
    U * V ∈ wordSpan F S (i + j) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hU
  · intro X hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hV
    · intro Y hY
      exact Submodule.subset_span (mul_mem_wordSet hX hY)
    · simp only [mul_zero, Submodule.zero_mem]
    · intro Yleft Yright _ _ hYleft hYright
      rw [mul_add]
      exact Submodule.add_mem _ hYleft hYright
    · intro c Y _ hY
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hY
  · simp only [zero_mul, Submodule.zero_mem]
  · intro Xleft Xright _ _ hXleft hXright
    rw [add_mul]
    exact Submodule.add_mem _ hXleft hXright
  · intro c X _ hX
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hX

theorem exactWordSet_subset_generatedSubalgebra (S : Set (Matrix (Fin n) (Fin n) F)) (k : ℕ) :
    exactWordSet S k ⊆ (generatedSubalgebra F S : Set (Matrix (Fin n) (Fin n) F)) := by
  induction k with
  | zero =>
      rintro M rfl
      exact (generatedSubalgebra F S).one_mem
  | succ k ih =>
      rintro M ⟨A, hA, W, hW, rfl⟩
      exact (generatedSubalgebra F S).mul_mem (Algebra.subset_adjoin hA) (ih hW)

theorem wordSpan_le_generatedSubalgebra (S : Set (Matrix (Fin n) (Fin n) F)) (k : ℕ) :
    wordSpan F S k ≤ (generatedSubalgebra F S).toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro M ⟨j, _, hM⟩
  exact exactWordSet_subset_generatedSubalgebra F S j hM

theorem iSup_wordSpan_eq_generatedSubalgebra (S : Set (Matrix (Fin n) (Fin n) F)) :
    (⨆ k : ℕ, wordSpan F S k) = (generatedSubalgebra F S).toSubmodule := by
  apply le_antisymm
  · exact iSup_le (wordSpan_le_generatedSubalgebra F S)
  · have hSubalg :
        generatedSubalgebra F S ≤
          { carrier := (⨆ k : ℕ, wordSpan F S k : Submodule F (Matrix (Fin n) (Fin n) F))
            mul_mem' := by
              intro X Y hX hY
              change X ∈ ⨆ k : ℕ, wordSpan F S k at hX
              change Y ∈ ⨆ k : ℕ, wordSpan F S k at hY
              change X * Y ∈ ⨆ k : ℕ, wordSpan F S k
              rw [Submodule.mem_iSup_of_directed _ (fun a b => ⟨max a b,
                wordSpan_mono F S (le_max_left a b), wordSpan_mono F S (le_max_right a b)⟩)] at hX hY ⊢
              rcases hX with ⟨i, hi⟩
              rcases hY with ⟨j, hj⟩
              exact ⟨i + j, mul_mem_wordSpan F S hi hj⟩
            one_mem' := Submodule.mem_iSup_of_mem 0 (one_mem_wordSpan F S 0)
            add_mem' := Submodule.add_mem _
            zero_mem' := Submodule.zero_mem _
            algebraMap_mem' := by
              intro r
              rw [Algebra.algebraMap_eq_smul_one]
              exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 (one_mem_wordSpan F S 0)) } := by
      refine Algebra.adjoin_le ?_
      intro A hA
      exact Submodule.mem_iSup_of_mem 1 (subset_wordSpan_one F S hA)
    intro X hX
    exact hSubalg hX

end MatrixLength
section StabilizationAndSpecht

variable (F : Type*) [Field F] {n : ℕ}

/-- If `F S^{≤ k + 1} ≤ F S^{≤ k}`, then `F S^{≤ m} ≤ F S^{≤ k}` for every `m ≥ k`, and hence
`wordSpan F S k = (generatedSubalgebra F S).toSubmodule`. -/
theorem wordSpan_stabilizes_of_succ_le (S : Set (Matrix (Fin n) (Fin n) F)) {k : ℕ}
    (hStab : wordSpan F S (k + 1) ≤ wordSpan F S k) :
    ∀ m : ℕ, wordSpan F S (k + m) ≤ wordSpan F S k := by
  intro m
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      rw [← Nat.add_assoc]
      refine Submodule.span_le.mpr ?_
      rintro M ⟨j, hj, hM⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · rcases hM with ⟨A, hA, W, hW, rfl⟩
        have hWspan : W ∈ wordSpan F S k :=
          ih (Submodule.subset_span ⟨k + m, le_rfl, hW⟩)
        have hAW : A * W ∈ wordSpan F S (1 + k) :=
          mul_mem_wordSpan F S (subset_wordSpan_one F S hA) hWspan
        rw [Nat.add_comm 1 k] at hAW
        exact hStab hAW
      · exact ih (Submodule.subset_span ⟨j, Nat.lt_succ_iff.mp hlt, hM⟩)

theorem wordSpan_eq_generatedSubalgebra_of_succ_le (S : Set (Matrix (Fin n) (Fin n) F)) {k : ℕ}
    (hStab : wordSpan F S (k + 1) ≤ wordSpan F S k) :
    wordSpan F S k = (generatedSubalgebra F S).toSubmodule := by
  apply le_antisymm (wordSpan_le_generatedSubalgebra F S k)
  rw [← iSup_wordSpan_eq_generatedSubalgebra F S]
  refine iSup_le fun m => ?_
  rcases le_or_gt m k with hmk | hkm
  · exact wordSpan_mono F S hmk
  · have hEq : m = k + (m - k) := (Nat.add_sub_of_le (le_of_lt hkm)).symm
    rw [hEq]
    exact wordSpan_stabilizes_of_succ_le F S hStab (m - k)

/-- Ascending-chain dimension bound on `wordSpan F S k`: since `1 ∈ wordSpan F S 0`, we have
`dim(wordSpan F S 0) ≥ 1` whenever `n ≥ 1`, and stabilization occurs at or before
`finrank F (generatedSubalgebra F S) - 1`. -/
theorem wordSpan_eq_generatedSubalgebra_at_finrank_pred
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    wordSpan F S (Module.finrank F (generatedSubalgebra F S).toSubmodule - 1) =
      (generatedSubalgebra F S).toSubmodule := by
  let d := Module.finrank F (generatedSubalgebra F S).toSubmodule
  by_contra hNe
  have hStrict : ∀ j ≤ d - 1,
      wordSpan F S j < wordSpan F S (j + 1) := by
    intro j hj
    refine lt_of_le_of_ne (wordSpan_mono F S (Nat.le_succ j)) ?_
    intro hEq
    have hGen := wordSpan_eq_generatedSubalgebra_of_succ_le F S (le_of_eq hEq.symm)
    have hLe : wordSpan F S (d - 1) = (generatedSubalgebra F S).toSubmodule :=
      le_antisymm (wordSpan_le_generatedSubalgebra F S _)
        (hGen ▸ wordSpan_mono F S hj)
    exact hNe hLe
  rcases Nat.eq_zero_or_pos n with rfl | hnPos
  · have hTop : (generatedSubalgebra F S).toSubmodule = ⊥ := by
      rw [eq_bot_iff]
      intro M _
      have hZero : M = 0 := Subsingleton.elim M 0
      rw [hZero]
      exact Submodule.zero_mem _
    have hSub : wordSpan F S (d - 1) ≤ (generatedSubalgebra F S).toSubmodule :=
      wordSpan_le_generatedSubalgebra F S (d - 1)
    have hBot : wordSpan F S (d - 1) = ⊥ := le_bot_iff.mp (hTop ▸ hSub)
    exact hNe (hBot.trans hTop.symm)
  · have : Nonempty (Fin n) := ⟨⟨0, hnPos⟩⟩
    have hOneNe : (1 : Matrix (Fin n) (Fin n) F) ≠ 0 := by
      intro hOneZero
      have hEntry := congrFun (congrFun hOneZero ⟨0, hnPos⟩) ⟨0, hnPos⟩
      exact one_ne_zero hEntry
    have hZeroPos : 1 ≤ Module.finrank F (wordSpan F S 0) := by
      have hBot : (⊥ : Submodule F (Matrix (Fin n) (Fin n) F)) < wordSpan F S 0 := by
        rw [bot_lt_iff_ne_bot]
        intro hEqBot
        have hMem := one_mem_wordSpan F S 0
        rw [hEqBot] at hMem
        exact hOneNe hMem
      have hBotLt := Submodule.finrank_lt_finrank_of_lt hBot
      omega
    have hdPos : 1 ≤ d :=
      le_trans hZeroPos (Submodule.finrank_mono (wordSpan_le_generatedSubalgebra F S 0))
    have hChain : ∀ j ≤ d, j + 1 ≤ Module.finrank F (wordSpan F S j) := by
      intro j
      induction j with
      | zero =>
          intro _
          simpa using hZeroPos
      | succ j ih =>
          intro hjd
          have hjLe : j ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hjd)
          have hLt := Submodule.finrank_lt_finrank_of_lt (hStrict j hjLe)
          have hPrev := ih (le_trans (Nat.le_succ j) hjd)
          omega
    have hAtD : d + 1 ≤ Module.finrank F (wordSpan F S d) := hChain d le_rfl
    have hBoundD : Module.finrank F (wordSpan F S d) ≤ d :=
      Submodule.finrank_mono (wordSpan_le_generatedSubalgebra F S d)
    omega

theorem exists_wordSpan_eq_generatedSubalgebra (S : Set (Matrix (Fin n) (Fin n) F)) :
    ∃ k : ℕ, wordSpan F S k = (generatedSubalgebra F S).toSubmodule :=
  ⟨_, wordSpan_eq_generatedSubalgebra_at_finrank_pred F S⟩

theorem wordSpan_subsetLength_eq (S : Set (Matrix (Fin n) (Fin n) F)) :
    wordSpan F S (subsetLength F S) = (generatedSubalgebra F S).toSubmodule :=
  Nat.sInf_mem (exists_wordSpan_eq_generatedSubalgebra F S)

theorem subsetLength_le_iff (S : Set (Matrix (Fin n) (Fin n) F)) (k : ℕ) :
    subsetLength F S ≤ k ↔ wordSpan F S k = (generatedSubalgebra F S).toSubmodule := by
  constructor
  · intro hLe
    exact le_antisymm (wordSpan_le_generatedSubalgebra F S k)
      (wordSpan_subsetLength_eq F S ▸ wordSpan_mono F S hLe)
  · intro hEq
    exact Nat.sInf_le hEq

theorem subsetLength_le_finrank_pred (S : Set (Matrix (Fin n) (Fin n) F)) :
    subsetLength F S ≤ Module.finrank F (generatedSubalgebra F S).toSubmodule - 1 :=
  (subsetLength_le_iff F S _).mpr (wordSpan_eq_generatedSubalgebra_at_finrank_pred F S)

theorem subsetLength_le_sq_pred (S : Set (Matrix (Fin n) (Fin n) F)) :
    subsetLength F S ≤ n * n - 1 := by
  refine le_trans (subsetLength_le_finrank_pred F S) ?_
  have hSub : Module.finrank F (generatedSubalgebra F S).toSubmodule ≤
      Module.finrank F (Matrix (Fin n) (Fin n) F) :=
    Submodule.finrank_le _
  have hMat : Module.finrank F (Matrix (Fin n) (Fin n) F) = n * n := by
    simp [Module.finrank_matrix, Fintype.card_fin]
  omega

namespace StarWord

/-- Concatenation of two formal `StarWord`s. -/
def append : StarWord → StarWord → StarWord
  | empty, v => v
  | mulSelf u, v => mulSelf (append u v)
  | mulStar u, v => mulStar (append u v)

/-- Formal involution reversing a `StarWord` and swapping `mulSelf` with `mulStar`, corresponding
to matrix conjugate transpose `(w(A, Aᴴ))ᴴ = w*(A, Aᴴ)`. -/
def inv : StarWord → StarWord
  | empty => empty
  | mulSelf w => append w.inv (mulStar empty)
  | mulStar w => append w.inv (mulSelf empty)

theorem length_append (u v : StarWord) :
    (append u v).length = u.length + v.length := by
  induction u with
  | empty => simp [append, length]
  | mulSelf u ih =>
      simp only [append, length, ih]
      omega
  | mulStar u ih =>
      simp only [append, length, ih]
      omega

theorem length_inv (w : StarWord) : w.inv.length = w.length := by
  induction w with
  | empty => rfl
  | mulSelf w ih => simp [inv, length_append, length, ih]
  | mulStar w ih => simp [inv, length_append, length, ih]

theorem eval_append {R : Type*} [Semiring R] [StarRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (u v : StarWord) :
    (append u v).eval A = u.eval A * v.eval A := by
  induction u with
  | empty => simp [append, eval]
  | mulSelf u ih => simp [append, eval, ih, mul_assoc]
  | mulStar u ih => simp [append, eval, ih, mul_assoc]

theorem eval_inv {R : Type*} [Semiring R] [StarRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (w : StarWord) :
    w.inv.eval A = (w.eval A)ᴴ := by
  induction w with
  | empty => simp [inv, eval]
  | mulSelf w ih =>
      simp [inv, eval, eval_append, ih, Matrix.conjTranspose_mul]
  | mulStar w ih =>
      simp [inv, eval, eval_append, ih, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem eval_mem_wordSet {R : Type*} [Semiring R] [StarRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (w : StarWord) :
    w.eval A ∈ wordSet ({A, Aᴴ} : Set (Matrix (Fin m) (Fin m) R)) w.length := by
  induction w with
  | empty => exact one_mem_wordSet _ 0
  | mulSelf w ih =>
      rcases ih with ⟨j, hj, hMem⟩
      exact ⟨j + 1, Nat.succ_le_succ hj, A, Or.inl rfl, w.eval A, hMem, rfl⟩
  | mulStar w ih =>
      rcases ih with ⟨j, hj, hMem⟩
      exact ⟨j + 1, Nat.succ_le_succ hj, Aᴴ, Or.inr rfl, w.eval A, hMem, rfl⟩

end StarWord

theorem isUnitarilySimilar_implies_allStarTracesAgree {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℂ} (hSim : IsUnitarilySimilar A B) :
    AllStarTracesAgree A B := by
  rcases hSim with ⟨U, hU, rfl⟩
  have hMul : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hU)
  have hMulRev : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hEval : ∀ w : StarWord, w.eval (U * A * Uᴴ) = U * w.eval A * Uᴴ := by
    intro w
    induction w with
    | empty => simp [StarWord.eval, hMul]
    | mulSelf w ih =>
        calc
          (StarWord.mulSelf w).eval (U * A * Uᴴ)
              = (U * A * Uᴴ) * (U * w.eval A * Uᴴ) := by simp [StarWord.eval, ih]
          _ = U * (A * ((Uᴴ * U) * w.eval A)) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (StarWord.mulSelf w).eval A * Uᴴ := by simp [StarWord.eval, hMulRev]
    | mulStar w ih =>
        have hConj : (U * A * Uᴴ)ᴴ = U * Aᴴ * Uᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        calc
          (StarWord.mulStar w).eval (U * A * Uᴴ)
              = (U * Aᴴ * Uᴴ) * (U * w.eval A * Uᴴ) := by simp [StarWord.eval, ih, hConj]
          _ = U * (Aᴴ * ((Uᴴ * U) * w.eval A)) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (StarWord.mulStar w).eval A * Uᴴ := by simp [StarWord.eval, hMulRev]
  intro w
  rw [hEval w, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMulRev, one_mul]

end StabilizationAndSpecht

end TruthMines.Results.PazMatrixAlgebraLength
