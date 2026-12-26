module

public import TruthMines.Results.GeometricFractions.Activity

/-!
# Ruling out rational formal series

Take a representation of minimum height among all positions of one
coordinate. The zeroth coefficient section divides its height by at
least two, even at the smallest scale.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

variable {I K : Type} [Field K] {o : Orbit I K}
    {n q H : ℕ} {a b : K[X]} {i : I}

def LinearAt (y : K⟦X⟧) (H : ℕ) :=
  ∃ a b : K[X], b.coeff 0 ≠ 0 ∧ (a : K⟦X⟧) + b * y = 0 ∧ a.natDegree ≤ H ∧ b.natDegree ≤ H

theorem Orbit.nonzero {σ : K →+* ℝ} (hd : Distinct σ o.t) (n : ℕ) (i : I) : o.y n i ≠ 0 := by
  intro hz
  have step (m : ℕ) (hm : o.y m i = 0) : o.t m i = 0 ∧ o.y (m+1) i = 0 := by
    rw [o.scale,dilate,mul_eq_zero] at hm
    have hw : o.w m i = 0 := by
      ext k
      rw [← PowerSeries.coeff_expand_mul (o.q m) (o.pos m).ne' _ k,
        hm.resolve_left PowerSeries.X_ne_zero,map_zero,map_zero]
    have he := o.change m i
    simp [Frame.step,Frame.low,Frame.high,hw] at he
    have hh := congrArg PowerSeries.constantCoeff he
    simp [o.origin] at hh
    exact ⟨hh,by simpa [hh] using he.symm⟩
  obtain ⟨m,hm,ht⟩ := frequently_atTop.mp (hd.active i) n
  apply ht
  apply (step m _).1
  clear ht
  induction m, hm using Nat.le_induction with
  | base => exact hz
  | succ m hm ih => exact (step m ih).2

private theorem contract (hq : 0 < q) (w : K⟦X⟧)
    (h : (a : K⟦X⟧) + (b : K⟦X⟧) * (PowerSeries.X * PowerSeries.expand q hq.ne' w) = 0) :
    (takeClass q 0 a.divX : K⟦X⟧) + (takeClass q 0 b : K⟦X⟧) * w = 0 := by
  have ha : a.coeff 0 = 0 := by simpa using congrArg PowerSeries.constantCoeff h
  have hx : Polynomial.X * a.divX = a := by simpa [ha] using Polynomial.X_mul_divX_add a
  have hh : (a.divX : K⟦X⟧) + PowerSeries.expand q hq.ne' w * b = 0 := by
    apply mul_left_cancel₀ PowerSeries.X_ne_zero
    rw [mul_add,← Polynomial.coe_X,← Polynomial.coe_mul,hx,Polynomial.coe_X,mul_zero,
      ← mul_assoc,mul_comm _ (b : K⟦X⟧)]
    exact h
  ext k
  rw [map_add,Polynomial.coeff_coe,take_coeff hq,mul_comm _ w,take_mul hq hq]
  have he := congrArg (PowerSeries.coeff (q*k+0)) hh
  rwa [map_add,Polynomial.coeff_coe] at he

private theorem degree (hq : 0 < q) (ha : a.natDegree ≤ H) :
    (takeClass q 0 a).natDegree ≤ H/q := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [take_coeff hq,add_zero,mul_comm]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt ((Nat.div_lt_iff_lt_mul hq).mp hk))

private theorem pass_linear {v w : K⟦X⟧} {t : K}
    (h : (a : K⟦X⟧) + (b : K⟦X⟧) * w = 0)
    (hu : (Frame.step (PowerSeries.C t)).low v * w = (Frame.step (PowerSeries.C t)).high v)
    (hz : PowerSeries.constantCoeff v = 0) (hb : b.coeff 0 ≠ 0)
    (h₁ : a.natDegree ≤ H) (h₂ : b.natDegree ≤ H) : LinearAt v H := by
  let A := a * Polynomial.C (1+t) + b * Polynomial.C (-t)
  let B := a * Polynomial.C t + b * Polynomial.C (1-t)
  have he : (A : K⟦X⟧) + (B : K⟦X⟧) * v = 0 := by
    simp only [Frame.step,Frame.low,Frame.high] at hu
    simp only [A,B,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,map_add,map_one,
      map_neg,map_sub,Polynomial.coe_neg,Polynomial.coe_sub,Polynomial.coe_one]
    linear_combination (1+PowerSeries.C t+PowerSeries.C t*v)*h - (b : K⟦X⟧)*hu
  have ha : A.coeff 0 = 0 := by simpa [hz] using congrArg PowerSeries.constantCoeff he
  refine ⟨A,B,?_,he,?_,?_⟩
  · intro hn
    apply hb
    have hh : b = B * Polynomial.C (1+t) - A * Polynomial.C t := by
      simp only [A,B,map_one,map_add,map_sub,map_neg]
      ring
    rw [hh,Polynomial.coeff_sub,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,ha,hn]
    ring
  all_goals exact (Polynomial.natDegree_add_le ..).trans (max_le
    ((Polynomial.natDegree_mul_C_le ..).trans h₁) ((Polynomial.natDegree_mul_C_le ..).trans h₂))

theorem Orbit.linear_step (h : LinearAt (o.y n i) H) :
    LinearAt (o.y (n+1) i) (H/o.q n) := by
  obtain ⟨a,b,hb,he,h₁,h₂⟩ := h
  rw [o.scale,dilate] at he
  have hn := o.pos n
  apply pass_linear (contract hn (o.w n i) he) (o.change n i) (o.origin (n+1) i)
  · simpa [take_coeff hn] using hb
  · apply degree hn
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · exact degree hn h₂

theorem Orbit.irrational {σ : K →+* ℝ} (hd : Distinct σ o.t)
    (n : ℕ) (i : I) (H : ℕ) : ¬ LinearAt (o.y n i) H := by
  induction H using Nat.strong_induction_on generalizing n with
  | h H ih =>
    intro h
    by_cases hz : H = 0
    · subst H
      obtain ⟨a,b,hb,he,h₁,h₂⟩ := h
      have ha : a.coeff 0 = 0 := by simpa [o.origin] using congrArg PowerSeries.constantCoeff he
      have he' : (b : K⟦X⟧) ≠ 0 := by
        intro h
        exact hb (by simpa using congrArg PowerSeries.constantCoeff h)
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h₁),ha,map_zero,
        Polynomial.coe_zero,zero_add] at he
      exact (mul_ne_zero he' (Orbit.nonzero hd n i)) he
    exact ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (o.grow n)) _ (Orbit.linear_step h)

end TruthMines.GeometricFractions
