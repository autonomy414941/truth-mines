module

public import TruthMines.Results.SyncTrace.Coefficients

/-!
# A right inverse for the two input letters
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}

def determinant (C : Emission) (z q : ℂ) :=
  coeff C z q 0 0*coeff C z q 1 1 - coeff C z q 0 1*coeff C z q 1 0

def detMean (C : Emission) :=
  countMean (C 0) 0*countMean (C 1) 1 - countMean (C 0) 1*countMean (C 1) 0

lemma Regular.detMean_le (hC : Regular C H n) : 1 ≤ H^2*|detMean C| := by
  have he : detMean C = meanLength (C 0)*(countMean (C 1) 1-countMean (C 0) 1) := by
    have hu := count_add (C 1)
    rw [hC.mean_eq 1] at hu
    rw [detMean,show countMean (C 0) 0 = _ from eq_sub_of_add_eq (count_add (C 0)),
      show countMean (C 1) 0 = _ from eq_sub_of_add_eq hu]
    ring
  rw [he,abs_mul,abs_of_pos hC.mean_pos,abs_sub_comm]
  linarith only [mul_le_mul hC.lower hC.distinct zero_le_one (by linarith [hC.lower])]

lemma Regular.det_le (hC : Regular C H n) (hm : Margin H δ)
    (hz : Near (2*H*δ) z) (hq : Near (2*H*δ) q) :
    1 ≤ 2*H^2*‖determinant C z q‖ := by
  have he : ‖determinant C z q-(detMean C:ℂ)‖ ≤ 8*H^3*δ := by
    rw [determinant,detMean,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,
      sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (hC.coeff_prod hz hq 0 1)
      (hC.coeff_prod hz hq 1 0)).trans_eq (by ring))
  have ht := norm_le_norm_sub_add (detMean C:ℂ) (determinant C z q)
  rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs] at ht
  have hh := ht.trans (add_le_add he le_rfl)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg H),hC.detMean_le,hm.small]

lemma cramer_bound (hH : 0 < H) (hd : 1 ≤ 2*H^2*‖q‖)
    (hz : ‖z‖ ≤ H) (hv : ‖v‖ ≤ H) (ha : ‖α‖ ≤ 1) (hb : ‖β‖ ≤ 1) :
    ‖(z*α-v*β)/q‖ ≤ 4*H^3 := by
  have hq : 0 < ‖q‖ := pos_of_mul_pos_right (by linarith : 0 < 2*H^2*‖q‖) (by positivity)
  rw [norm_div,div_le_iff₀ hq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hz ha (norm_nonneg _) hH.le)
    (mul_le_mul hv hb (norm_nonneg _) hH.le)).trans
      (by linarith only [mul_le_mul_of_nonneg_left hd hH.le])

lemma Regular.solve (hC : Regular C H n) (hm : Margin H δ)
    (hz : Near (2*H*δ) z) (hq : Near (2*H*δ) q) (he : ∀ b, ‖e b‖ ≤ 1) :
    ∃ c : Sym → ℂ, (∀ b, ‖c b‖ ≤ 4*H^3) ∧ ∀ b, cm (C b) (drive z q c) = e b := by
  let D := determinant C z q
  have hd := hC.det_le hm hz hq
  have hp : D ≠ 0 := norm_pos_iff.mp
    (pos_of_mul_pos_right (by linarith : 0 < 2*H^2*‖determinant C z q‖) (by positivity))
  let a := coeff C z q
  let c (b : Sym) := if b = 0 then (a 1 1*e 0-a 0 1*e 1)/D
    else (a 0 0*e 1-a 1 0*e 0)/D
  have ha (b j : Sym) : ‖a b j‖ ≤ H := hC.coeff_le hz hq b j
  refine ⟨c,fun b => ?_,fun b => ?_⟩
  · unfold c
    split <;> exact cramer_bound hC.pos hd (ha _ _) (ha _ _) (he _) (he _)
  rw [drive_cm]
  fin_cases b <;> simp only [c,ite_eq_left rfl,ite_eq_right (by decide : (1:Sym) ≠ 0)] <;>
    field_simp <;> unfold D a determinant <;> norm_num <;> ring

end

end TruthMines.Results.SyncTrace
