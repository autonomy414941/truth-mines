import EqualRankEulerParameterScratch

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (n : ℕ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL (n + 1) v
local notation "Bv" => finitePlaceBorel (n + 1) v
local notation "Wt" => (Fin (n + 1) → ℤ)

/-- The two existing presentations of the unipotent in the actual finite
completion: a unit diagonal in the Borel and the native matrix subgroup. -/
theorem nativeUnipotent_mem_iff_borelDiagonal (b : Bv) :
    b.val ∈ Gn.N (n + 1) Fv ↔ upperBorelDiagonal (n + 1) b = 1 := by
  constructor
  · intro h
    funext i
    apply Units.ext
    have h₀ := (Gn.mem_N b.val).1 h (show i ≤ i from le_rfl)
    simpa only [Matrix.one_apply_eq, upperBorelDiagonal_val, Pi.one_apply, Units.val_one] using h₀
  · intro h
    apply (Gn.mem_N b.val).2
    intro i j hij
    rcases eq_or_lt_of_le hij with he | hl
    · subst j
      have h₀ := congrArg (fun a : Fin (n + 1) → Fvˣ => (a i : Fv)) h
      simpa only [Matrix.one_apply_eq, upperBorelDiagonal_val, Pi.one_apply, Units.val_one] using h₀
    · simpa [Matrix.one_apply, ne_of_gt hl] using b.property.1 hl

/-- A non-dominant diagonal already has zero Whittaker coefficient.
The extra finite-place cutoff removes exactly the negative partitions. -/
theorem equalRankGroupTest_zero_off_nonnegativeChamber (A B : Gv → ℂ) (t : ℂ)
    (hA : ∀ ell : Wt, ¬ Antitone ell →
      A (diagonalInBorel (fun i => v.uniformizer ^ ell i)).val = 0)
    (ell : Wt) (hout : ¬ (Antitone ell ∧ ∀ i, 0 ≤ ell i)) :
    equalRankGroupTest v n A B t (diagonalInBorel (fun i => v.uniformizer ^ ell i)).val = 0 := by
  rw [equalRankGroupTest_diagonal]
  by_cases hl : 0 ≤ ell (Fin.last n)
  · have ha : ¬ Antitone ell := fun ha =>
      hout ⟨ha, fun i => hl.trans (ha (Fin.le_last i))⟩
    simp only [ite_eq_left hl, hA ell ha, zero_mul]
  · rw [ite_eq_right hl]

/-- Reindex the same-rank cell sum by the genuine nonnegative chamber.
The transform admits both the complex Haar-weighted term and its
nonnegative absolute-integrability expression. -/
theorem equalRank_tsum_nonnegativeChamber {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (A B : Gv → ℂ) (t : ℂ)
    (hA : ∀ ell : Wt, ¬ Antitone ell →
      A (diagonalInBorel (fun i => v.uniformizer ^ ell i)).val = 0)
    (T : Wt → ℂ → E) (hT : ∀ ell, T ell 0 = 0) :
    (∑' ell : Wt, T ell
        (equalRankGroupTest v n A B t (diagonalInBorel (fun i => v.uniformizer ^ ell i)).val)) =
      ∑' ell : {ell : Wt // Antitone ell ∧ ∀ i, 0 ≤ ell i},
        T ell.val (equalRankGroupTest v n A B t
          (diagonalInBorel (fun i => v.uniformizer ^ ell.val i)).val) := by
  let f (ell : Wt) : E :=
    T ell (equalRankGroupTest v n A B t (diagonalInBorel (fun i => v.uniformizer ^ ell i)).val)
  have hs : Function.support f ⊆ {ell | Antitone ell ∧ ∀ i, 0 ≤ ell i} := by
    intro ell he
    by_contra h
    apply he
    dsimp only [f]
    rw [equalRankGroupTest_zero_off_nonnegativeChamber v n A B t hA ell h, hT]
  exact (tsum_subtype_eq_of_support_subset hs).symm

#print axioms nativeUnipotent_mem_iff_borelDiagonal
#print axioms equalRankGroupTest_zero_off_nonnegativeChamber
#print axioms equalRank_tsum_nonnegativeChamber

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
