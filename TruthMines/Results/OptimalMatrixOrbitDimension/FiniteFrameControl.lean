module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-! # Quantitative recovery from a full-size family of distance differences -/

@[expose] public section

open Module
open scoped BigOperators InnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem frame_recovers [FiniteDimensional ℝ H] (w : ι → H)
    {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hcard : Module.finrank ℝ H ≤ Fintype.card ι)
    (hframe : ∀ x : ι → ℝ, q * ∑ i, (x i)^2 ≤ ‖∑ i, x i • w i‖^2)
    (v : H) (hsmall : ∀ i, |⟪w i,v⟫_ℝ| ≤ C) :
    q * ‖v‖^2 ≤ (Fintype.card ι : ℝ) * C^2 := by
  classical
  have hi : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.mpr (fun x hx i => ?_)
    have hh := hframe x
    rw [hx] at hh
    have hs : (x i)^2 ≤ ∑ j, (x j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hh
    by_contra hxi
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hs), mul_pos hq (sq_pos_of_ne_zero hxi)]
  have hdim := hi.fintype_card_le_finrank.antisymm hcard
  let b := basisOfLinearIndependentOfCardEqFinrank' w hi hdim
  let x : ι → ℝ := fun i => b.repr v i
  have hw : ∀ i, b i = w i := fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' w hi hdim) i
  have hv : ∑ i, x i • w i = v := by
    simpa only [x, ← hw] using b.sum_repr v
  have hl := hframe x
  rw [hv] at hl
  let z := fun i => ⟪w i,v⟫_ℝ
  have hdot : ∑ i, x i * z i = ‖v‖^2 := by
    calc
      _ = ⟪∑ i, x i • w i, v⟫_ℝ := by simp [z, sum_inner, real_inner_smul_left]
      _ = _ := by rw [hv, real_inner_self_eq_norm_sq]
  have hsum : ∑ i, (z i)^2 ≤ (Fintype.card ι : ℝ) * C^2 := by
    calc
      ∑ i, (z i)^2 ≤ ∑ _i : ι, C^2 := Finset.sum_le_sum (fun i _ => by
        have h := (sq_le_sq₀ (abs_nonneg (z i)) hC).mpr (hsmall i)
        simpa using h)
      _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x z
  rw [hdot] at hcs
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa using mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) (sq_nonneg C)
  · have hvpos : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hh := calc
      q * (‖v‖^2)^2 ≤ q * ((∑ i, x i ^ 2) * ∑ i, z i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hq.le
      _ = (q * ∑ i, x i ^ 2) * ∑ i, z i ^ 2 := by ring
      _ ≤ ‖v‖^2 * ((Fintype.card ι : ℝ)*C^2) :=
        mul_le_mul hl hsum (Finset.sum_nonneg fun i _ => sq_nonneg _) hvpos.le
    exact (mul_le_mul_iff_right₀ hvpos).mp (by nlinarith only [hh])

end TruthMines.Results.OptimalMatrixOrbitDimension
