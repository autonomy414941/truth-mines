module

public import TruthMines.Core.Verification.ExponentTuple
public import TruthMines.Core.Algebra.ArtinianMinorEngine

/-! # Polynomial interpretation of exponent payloads

The actual finite-support exponent function preserves addition and interprets
the computable homogeneous and Artinian degree checks.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Verification.ExponentTuple

open TruthMines.Core.Algebra.ArtinianMinorEngine
open scoped BigOperators

theorem ofFun_toFun (n : ℕ) (x : Tuple n) : ofFun n (toFun n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a, b⟩
    change (a, ofFun n (toFun n b)) = (a, b)
    rw [ih]

theorem toFun_injective (n : ℕ) : Function.Injective (toFun n) :=
  fun a b h => by rw [← ofFun_toFun n a, ← ofFun_toFun n b, h]

theorem toFun_add (n : ℕ) (a b : Tuple n) (i : Fin (n + 1)) :
    toFun n (add n a b) i = toFun n a i + toFun n b i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih a.2 b.2 j

theorem degree_eq_sum (n : ℕ) (x : Tuple n) :
    degree n x = ∑ i : Fin (n + 1), toFun n x i := by
  induction n with
  | zero => simp [degree, toFun]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change x.1 + degree n x.2 = x.1 + ∑ i : Fin (n + 1), toFun n x.2 i
    rw [ih]

theorem allBelow_iff (n d : ℕ) (x : Tuple n) :
    allBelow n d x = true ↔ ∀ i : Fin (n + 1), toFun n x i < d := by
  induction n with
  | zero => simp [allBelow, toFun]
  | succ n ih =>
    rw [Fin.forall_fin_succ]
    simp only [allBelow, Bool.and_eq_true, decide_eq_true_eq]
    change (x.1 < d ∧ allBelow n d x.2 = true) ↔
      x.1 < d ∧ ∀ i : Fin (n + 1), toFun n x.2 i < d
    exact and_congr_right fun _ => ih x.2

noncomputable def toFinsupp (n : ℕ) (x : Tuple n) : Fin (n + 1) →₀ ℕ :=
  (finsuppEquivFun (n + 1)).symm (toFun n x)

@[simp] theorem toFinsupp_apply (n : ℕ) (x : Tuple n) (i : Fin (n + 1)) :
    toFinsupp n x i = toFun n x i := by
  change finsuppEquivFun (n + 1) ((finsuppEquivFun (n + 1)).symm (toFun n x)) i = _
  rw [(finsuppEquivFun (n + 1)).apply_symm_apply]

theorem toFinsupp_injective (n : ℕ) : Function.Injective (toFinsupp n) :=
  fun _ _ h => toFun_injective n ((finsuppEquivFun (n + 1)).symm.injective h)

theorem toFinsupp_add (n : ℕ) (a b : Tuple n) :
    toFinsupp n (add n a b) = toFinsupp n a + toFinsupp n b := by
  ext i
  simp only [Finsupp.coe_add, Pi.add_apply, toFinsupp_apply]
  exact toFun_add n a b i

theorem degree_toFinsupp (n : ℕ) (x : Tuple n) :
    (toFinsupp n x).degree = degree n x := by
  rw [Finsupp.degree_eq_sum]
  simp only [toFinsupp_apply]
  exact (degree_eq_sum n x).symm

theorem isHomogDeg_iff (n j : ℕ) (x : Tuple n) :
    isHomogDeg n j x = true ↔ (toFinsupp n x).degree = j := by
  simp only [isHomogDeg, beq_iff_eq, degree_toFinsupp]

theorem isArtinianDeg_iff (n d j : ℕ) (x : Tuple n) :
    isArtinianDeg n d j x = true ↔
      (toFinsupp n x).degree = j ∧ ∀ i : Fin (n + 1), toFinsupp n x i < d := by
  simp only [isArtinianDeg, Bool.and_eq_true, allBelow_iff, isHomogDeg_iff, toFinsupp_apply]
  exact and_comm

end TruthMines.Core.Verification.ExponentTuple
