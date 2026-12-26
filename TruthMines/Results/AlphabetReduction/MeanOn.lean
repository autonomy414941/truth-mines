module

public import TruthMines.Results.AlphabetReduction.Cylinder
public import TruthMines.Results.AlphabetReduction.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform mixtures on a subtree and their two child states. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D I : Type} [Nonempty D] [Fintype I]

def mix (ρ : D → DensityMatrix I) (s : Finset D) : DensityMatrix I :=
  if h : s.Nonempty then
    { mat := (s.card : ℝ)⁻¹ • ∑ x ∈ s, (ρ x).mat
      posSemidef := (Matrix.posSemidef_sum s fun x _ => (ρ x).posSemidef).smul
        (show (0:ℝ) ≤ (s.card : ℝ)⁻¹ by positivity)
      trace_one := by
        have hp : (s.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
        rw [trace_smul, trace_sum]
        simp [Complex.real_smul, DensityMatrix.trace_one, hp] }
  else ρ (Classical.arbitrary D)

theorem mix_mat (ρ : D → DensityMatrix I) (s : Finset D) (h : s.Nonempty) :
    (mix ρ s).mat = (s.card : ℝ)⁻¹ • ∑ x ∈ s, (ρ x).mat := by
  rw [mix, dite_eq_left h]

theorem mix_test [DecidableEq I] (ρ : D → DensityMatrix I) (s : Finset D)
    (h : s.Nonempty) (M : FinitePOVM Bool I) :
    (M.outcomeLaw (mix ρ s)).w true =
      (s.card : ℝ)⁻¹ * ∑ x ∈ s, (M.outcomeLaw (ρ x)).w true := by
  simp only [FinitePOVM.outcomeLaw, mix_mat ρ s h, Matrix.mul_smul, Matrix.mul_sum,
    trace_smul, trace_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

theorem mix_marginal {Q R : Type} [Fintype Q] [Fintype R] (ρ : D → DensityMatrix (Q × R))
    (s : Finset D) (h : s.Nonempty) {L : Matrix R R ℂ}
    (hr : ∀ x, partialTraceLeft (ρ x).mat = L) :
    (mix ρ s).marginalRight.mat = L := by
  change partialTraceLeft (mix ρ s).mat = L
  have he : partialTraceLeft (∑ x ∈ s, (ρ x).mat) = ∑ x ∈ s, partialTraceLeft (ρ x).mat :=
    map_sum partialTraceLeftLin _ s
  rw [mix_mat _ _ h]
  change partialTraceLeft ((↑((s.card : ℝ)⁻¹) : ℂ) • ∑ x ∈ s, (ρ x).mat) = _
  rw [partialTraceLeft_smul, he]
  simp only [hr, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hp : (s.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp [hp]

variable {N : ℕ}

theorem fibre_nonempty (p : Word N) (k : ℕ) : (fibre p k).Nonempty :=
  ⟨p,(in_fibre _ _ _).mpr fun _ _ => rfl⟩

theorem branch_nonempty (p : Word N) (i : Fin N) (c : Bool) : (branch p i c).Nonempty := by
  rw [branch_step]
  exact fibre_nonempty _ _

/-- Equal-cardinality children make the uniform parent state. -/
theorem mix_branch (ρ : Word N → DensityMatrix I) (p : Word N) (i : Fin N) :
    mix ρ (fibre p i.val) = meanState fair (fun c => mix ρ (branch p i c)) := by
  apply DensityMatrix.ext
  rw [mean_mat, mix_mat _ _ (fibre_nonempty _ _), mix_mat _ _ (branch_nonempty _ _ _),
    mix_mat _ _ (branch_nonempty _ _ _), twice_card p i false, card_branch p i false,
    card_branch p i true, ← branch_union p i, sum_union (branch_disjoint p i)]
  rw [← smul_add, smul_smul, Nat.cast_mul, Nat.cast_ofNat, mul_inv]

end TruthMines.Results.AlphabetReduction
