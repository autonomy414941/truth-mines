module

public import TruthMines.Results.UnitLengths.Peaks
import Mathlib.Tactic.Linarith

/-!
# Rational correlations

Equal matrix coefficients imply that the cross-correlation matrix
and the autocorrelation matrix have the same row Gram matrix, even
when neither set of translates spans the whole coordinate space.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MulAction

variable (G : Type*) [Group G] [Fintype G] {X Y : Type*} [MulAction G X] [MulAction G Y]

def corr (u : X → ℚ) (v : Y → ℚ) (x : X) : Y → ℚ :=
  ∑ g : G, (u (g • x)) • (fun y => v (g • y))

lemma corr_apply (u : X → ℚ) (v : Y → ℚ) (x : X) (y : Y) :
    corr G u v x y = ∑ g : G, u (g • x) * v (g • y) := by
  simp [corr, Finset.sum_apply]

lemma corr_move (u : X → ℚ) (v : Y → ℚ) (g : G) (x : X) (y : Y) :
    corr G u v (g • x) (g • y) = corr G u v x y := by
  rw [corr_apply, corr_apply]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (by simp [mul_smul])

lemma corr_swap (u : X → ℚ) (v : Y → ℚ) (x : X) (y : Y) :
    corr G u v x y = corr G v u y x := by
  simp only [corr_apply,mul_comm]

lemma corr_pos (u : X → ℚ) {x : X} (hx : u x ≠ 0) : 0 < corr G u u x x := by
  rw [corr_apply]
  exact Finset.sum_pos' (fun g _ => mul_self_nonneg _)
    ⟨1,Finset.mem_univ _,by rw [one_smul]; exact mul_self_pos.mpr hx⟩

lemma corr_mass [Fintype Y] (u : X → ℚ) (v : Y → ℚ) (hv : ∑ y, v y = 0) (x : X) :
    ∑ y, corr G u v x y = 0 := by
  simp only [corr_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro g _
  rw [← Finset.mul_sum, show (∑ i, v (g • i)) = ∑ i, v i from Equiv.sum_comp (toPerm g) v, hv, mul_zero]

variable [Fintype X] [Fintype Y]

omit [Fintype G] in
lemma translated_dot (u : X → ℚ) (g h : G) :
    (fun x => u (g • x)) ⬝ᵥ (fun x => u (h • x)) = u ⬝ᵥ (fun x => u ((h*g⁻¹) • x)) := by
  exact Fintype.sum_equiv (toPerm g) _ _ (by simp [mul_smul])

lemma corr_gram (u : X → ℚ) (v : Y → ℚ)
    (he : ∀ g : G, u ⬝ᵥ (fun x => u (g • x)) = v ⬝ᵥ (fun y => v (g • y))) (x z : X) :
    corr G u v x ⬝ᵥ corr G u v z = corr G u u x ⬝ᵥ corr G u u z := by
  simp only [corr, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, translated_dot G, he]

end TruthMines.Results.UnitLengths
