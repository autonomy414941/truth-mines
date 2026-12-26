module

public import TruthMines.Results.PlaneRank.Blocks
public import Mathlib.Tactic.Ring

/-! # The oriented edge matrix of the complete graph -/

@[expose] public section

open Matrix Finset
open scoped Classical

namespace TruthMines.Results.PlaneRank

/-- One orientation per unordered pair of vertices numbered from 0 to n. -/
abbrev Edge (n : ℕ) := Σ j : Fin (n + 1), Fin j.val

namespace Edge

variable {n : ℕ}

def left (e : Edge n) : Fin (n + 1) := ⟨e.2.val, e.2.isLt.trans e.1.isLt⟩
def right (e : Edge n) : Fin (n + 1) := e.1

theorem lt (e : Edge n) : left e < right e := e.2.isLt

theorem twice_card (n : ℕ) : Fintype.card (Edge n) * 2 = (n + 1) * n := by
  simp only [Edge, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id_mul_two, Nat.add_sub_cancel]

theorem ext {e f : Edge n} (hl : left e = left f) (hr : right e = right f) : e = f := by
  rcases e with ⟨i,a⟩
  rcases f with ⟨j,b⟩
  change i = j at hr
  subst j
  have he : a = b := Fin.ext (congrArg (fun z : Fin (n + 1) => z.val) hl)
  rw [he]

variable (K : Type*) [Field K]

def delta (i j : Fin (n + 1)) : K := if i = j then 1 else 0

def boundary (n : ℕ) : Matrix (Edge n) (Fin (n + 1)) K :=
  .of fun e i => delta K (left e) i - delta K (right e) i

theorem rank_boundary (n : ℕ) : (boundary K n).rank ≤ n := by
  have h := rank_defect (boundary K n) (fun _ => 1)
    (fun h => one_ne_zero (α := K) (congrFun h 0)) (by
      ext e
      simp [mulVec, dotProduct, boundary, delta, sum_sub_distrib])
  rw [Fintype.card_fin] at h
  omega

/-- Ordering the pairs makes the reversed-edge term vanish, including
in characteristic two. -/
theorem gram (e f : Edge n) :
    (1 - delta K (left e) (right f)) * (1 - delta K (left f) (right e)) -
      (1 - delta K (left e) (left f)) * (1 - delta K (right e) (right f)) +
      (1 : Matrix (Edge n) (Edge n) K) e f =
      (boundary K n * (boundary K n)ᵀ) e f := by
  have hrev : delta K (left e) (right f) * delta K (left f) (right e) = 0 := by
    by_cases h : left e = right f
    · have h' : left f ≠ right e := ((lt f).trans (h ▸ lt e)).ne
      simp [delta, h']
    · simp [delta, h]
  have hdiag : (1 : Matrix (Edge n) (Edge n) K) e f =
      delta K (left e) (left f) * delta K (right e) (right f) := by
    by_cases h : e = f
    · subst f
      simp [delta]
    · by_cases he : left e = left f
      · have h' : right e ≠ right f := fun hh => h (ext he hh)
        simp [h, h', delta]
      · simp [h, he, delta]
  have hm : (boundary K n * (boundary K n)ᵀ) e f =
      (delta K (left e) (left f) - delta K (left e) (right f)) -
      (delta K (left f) (right e) - delta K (right e) (right f)) := by
    simp [boundary, delta, mul_apply, sub_mul, ite_mul, sum_sub_distrib, eq_comm]
  rw [hm, hdiag]
  apply sub_eq_zero.mp
  convert hrev using 1
  ring

end Edge
end TruthMines.Results.PlaneRank
