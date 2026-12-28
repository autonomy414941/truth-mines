module

public import TruthMines.Results.UniformSquarefree.Witness

/-! # Turning generic estimates into a polynomial-sized auxiliary integer -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma make_witness {f : ℤ[X]} {d N r L : ℕ} {H ε B K A : ℝ} {D : ℤ}
    {τ : Type} {p : Poly τ} {t : τ → ℕ}
    (hi : Input f d N H) (hr : 0 < r) (hε : 0 < ε) (hB : 1 ≤ B)
    (hc : ShortClassBound p t (B * H) ε K)
    (hD : Resultant (fibre p t) D) (hne : D ≠ 0) (hd : |(D : ℝ)| ≤ A * H^L)
    (hq : rat f ∣ rat (fibre p t)) :
    Witness f (r+1) N H ε (L+1) (max A ((2*K + (p.natDegree + 1)) * B^ε)) := by
  have hp := zero_lt_one.trans_le hi.one
  have hb := zero_lt_one.trans_le hB
  have hh := le_mul_of_one_le_left hp.le hB
  refine ⟨(f.content * D).natAbs,Int.natAbs_pos.mpr
    (mul_ne_zero (mt content_eq_zero_iff.mp hi.ne_zero) hne),?_,thin hr hD hq,?_⟩
  · rw [Int.natAbs_mul,Nat.cast_mul,abs_cast D]
    calc
      _ ≤ H * (A * H^L) := mul_le_mul (hi.bounded.content hi.ne_zero) hd
        (abs_nonneg _) hp.le
      _ = A * H^(L+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  have he := bad_inputs hc hD hne hq hr hi.pos (hi.fits.trans hh) (hi.one.trans hh) hε
  refine he.trans ?_
  rw [Real.mul_rpow hb.le hp.le]
  have hw := window_pos hi.pos (r+1)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) hw.le) (by positivity))
  exact le_of_eq (by ring)

end UniformSquarefree
