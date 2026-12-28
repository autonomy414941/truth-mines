module

public import TruthMines.Results.UniformSquarefree.BadInputs
public import TruthMines.Results.SquarefreeBoxes.FibreBound

/-! # Escaping exceptional sets by the choice of parameters -/

@[expose] public section

open Filter Real Finset SquarefreeBoxes MvPolynomial
  TruthMines.Core.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
namespace UniformSquarefree

variable {κ τ : Type} {u : Ultrafilter κ} {t : κ → τ → ℕ} {H : κ → ℝ}

lemma eventually_nonzero (ha : AlgebraicIndependent ℚ (coord u t))
    {P : MvPolynomial τ ℚ} (hP : P ≠ 0) : ∀ᶠ i in u, aeval (point (t i)) P ≠ 0 := by
  have he : aeval (coord u t) P ≠ 0 := fun h => hP (algebraicIndependent_iff.mp ha _ h)
  rw [eval_mk] at he
  exact Ultrafield.mk_ne_zero.mp he

lemma eventually_inside [Fintype τ] (ha : AlgebraicIndependent ℚ (coord u t))
    (ht : ∀ i j, (t i j : ℝ) ≤ H i) : ∀ᶠ i in u, Inside (H i) (t i) := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [eventually_nonzero ha (X_ne_zero j)] with i hi
  rw [aeval_X] at hi
  exact ⟨Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hi),ht i j⟩

lemma eventually_output (ha : AlgebraicIndependent ℚ (coord u t))
    {G : MvPolynomial τ ℤ} (hG : G ≠ 0) : ∀ᶠ i in u, output G (t i) ≠ 0 := by
  have hn := (map_injective (Int.castRingHom ℚ) Int.cast_injective).ne hG |>.trans_eq (map_zero _)
  filter_upwards [eventually_nonzero ha hn] with i hi
  rw [rational_output] at hi
  exact Int.cast_ne_zero.mp hi

open Polynomial in
lemma Bounded.content {f : ℤ[X]} {X : ℝ} (hb : Bounded f X) (hf : f ≠ 0) :
    (f.content.natAbs : ℝ) ≤ X := by
  have hd : f.content.natAbs ∣ (f.coeff f.natDegree).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (content_dvd_coeff _)
  exact (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr
    (leadingCoeff_ne_zero.mpr hf)) hd)).trans (hb f.natDegree)

end UniformSquarefree
