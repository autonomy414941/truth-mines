module

public import TruthMines.Results.PairedTrees.Span

/-! Squared path decay.

A step starts by crossing the specified letter. The next letter can be
anything except its inverse. Each product of transition matrices contributes
its Gram matrix, so the trace at depth n is the sum of squared Frobenius
norms over all reduced continuations of length n. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]

variable (U : (s : Letter T) → Matrix A (P s.2) ℂ)

/-- Starting at a port of `s`, cross to the corresponding port of its
inverse, then choose the next letter. -/
def turn (s u : Letter T) : Matrix (P s.2) (P u.2) ℂ :=
  (U (rev s))ᴴ * U u

/-- Sum of path Gramians for a fixed number of turns. -/
def paths : ℕ → (s : Letter T) → Matrix (P s.2) (P s.2) ℂ
  | 0, _ => 1
  | n + 1, s => ∑ u ∈ univ.erase (rev s),
      turn U s u * paths n u * (turn U s u)ᴴ

/-- Summability of the squared reduced path matrices. In the scalar case
this is the usual squared-turn series, in normalized coordinates. -/
def Decay : Prop := ∀ s, Summable (fun n => paths U n s)

theorem paths_psd (n : ℕ) (s : Letter T) : (paths U n s).PosSemidef := by
  induction n generalizing s with
  | zero => rw [paths]; exact PosSemidef.one
  | succ n ih =>
    rw [paths]
    exact posSemidef_sum _ fun u _ => (ih u).mul_mul_conjTranspose_same _

open scoped MatrixOrder in
theorem total_psd (s : Letter T) : (∑' n, paths U n s).PosSemidef :=
  nonneg_iff_posSemidef.mp (tsum_nonneg fun n => (paths_psd U n s).nonneg)

theorem hasSum_sandwich {I J : Type} [Fintype I] (M : Matrix J I ℂ)
    {f : ℕ → Matrix I I ℂ} {F : Matrix I I ℂ} (h : HasSum f F) :
    HasSum (fun n => M * f n * Mᴴ) (M * F * Mᴴ) := by
  have hc : Continuous (fun X : Matrix I I ℂ => M * X * Mᴴ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have ht := (hc.tendsto F).comp h
  simpa only [HasSum, Function.comp_def, Matrix.mul_sum, Matrix.sum_mul] using ht

variable {U}

theorem Decay.recursion (hd : Decay U) (s : Letter T) :
    ∑' n, paths U n s = 1 + ∑ u ∈ univ.erase (rev s),
      turn U s u * (∑' n, paths U n u) * (turn U s u)ᴴ := by
  rw [(hd s).tsum_eq_zero_add, paths]
  congr 1
  simp only [paths]
  exact (hasSum_sum (fun u _ => hasSum_sandwich (turn U s u) (hd u).hasSum)).tsum_eq

/-- Summing by first turn yields the same energy at both ends of a port. -/
def Decay.energy (hd : Decay U) (hi : ∀ s, (U s)ᴴ * U s = 1) : Energy U where
  iso := hi
  F s := ∑' n, paths U n s
  psd := total_psd U
  split s := by
    let F := fun s => ∑' n, paths U n s
    let W := fun s => U s * F s * (U s)ᴴ
    change (U s)ᴴ * (1 + ∑ u, W u) * U s = F s + ∑' n, paths U n (rev s)
    rw [hd.recursion (rev s)]
    simp only [turn, rev_rev, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← Finset.add_sum_erase _ W (mem_univ s), Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_one, Matrix.add_mul, Matrix.add_mul, hi, Matrix.mul_sum, Matrix.sum_mul]
    have hself : (U s)ᴴ * W s * U s = F s := by
      unfold W
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_assoc, hi,
        Matrix.mul_one]
    rw [hself, add_comm 1, add_assoc, add_comm _ 1]
    rcases s with ⟨(_ | _), t⟩ <;> simp only [W, F, Matrix.mul_assoc] <;> rfl

end TruthMines.Results.PairedTrees
