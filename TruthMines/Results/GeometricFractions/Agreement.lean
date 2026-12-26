module

public import TruthMines.Results.GeometricFractions.Formal
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Congruences for finite tails

The formal and numerical constructions will use the same pairs of
polynomials. Agreement to order m means equality modulo T^m.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

variable {K I : Type} [Field K]

def Agree (m : ℕ) (f g : K⟦X⟧) := PowerSeries.X ^ m ∣ f - g

namespace Agree

variable {m q : ℕ} {f g x y : K⟦X⟧}

theorem iff_coeff : Agree m f g ↔ ∀ k < m, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  simp [Agree,PowerSeries.X_pow_dvd_iff,sub_eq_zero]

theorem refl (m : ℕ) (f : K⟦X⟧) : Agree m f f := by simp [Agree]

theorem symm (h : Agree m f g) : Agree m g f :=
  iff_coeff.mpr fun k hk => (iff_coeff.mp h k hk).symm

theorem trans (h : Agree m f g) (h' : Agree m g x) : Agree m f x :=
  iff_coeff.mpr fun k hk => (iff_coeff.mp h k hk).trans (iff_coeff.mp h' k hk)

theorem mono (h : Agree m f g) (h' : q ≤ m) : Agree q f g :=
  iff_coeff.mpr fun k hk => iff_coeff.mp h k (hk.trans_le h')

theorem add (h : Agree m f g) (h' : Agree m x y) : Agree m (f+x) (g+y) := by
  rw [Agree,add_sub_add_comm]
  exact dvd_add h h'

theorem mul (h : Agree m f g) (h' : Agree m x y) : Agree m (f*x) (g*y) := by
  rw [Agree, show f*x-g*y = (f-g)*x+g*(x-y) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)

theorem pow (h : Agree m f g) (n : ℕ) : Agree m (f^n) (g^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact refl ..
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem prod {S : Finset I} {f g : I → K⟦X⟧} (h : ∀ i, Agree m (f i) (g i)) :
    Agree m (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact refl ..
  | @insert a S ha ih => rw [prod_insert ha,prod_insert ha]; exact (h a).mul ih

theorem expand (h : Agree (m+1) f g) (hq : 2 ≤ q) :
    Agree (m+2) (PowerSeries.expand q (by omega) f) (PowerSeries.expand q (by omega) g) := by
  rw [Agree,← map_sub]
  obtain ⟨z,hz⟩ := h
  rw [hz,map_mul, map_pow,PowerSeries.expand_X,← pow_mul]
  have hv := Nat.mul_le_mul_right (m+1) hq
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem polynomial {A B : K[X]} (h : Agree m (A : K⟦X⟧) B) :
    Polynomial.X ^ m ∣ A-B := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  simpa [Polynomial.coeff_sub,sub_eq_zero] using iff_coeff.mp h k hk

end Agree

theorem coe_expand {q : ℕ} (hq : 0 < q) (P : K[X]) :
    (Polynomial.expand K q P : K⟦X⟧) = PowerSeries.expand q hq.ne' P := by
  ext k
  rw [Polynomial.coeff_coe,Polynomial.coeff_expand hq,PowerSeries.coeff_expand,Polynomial.coeff_coe]

end TruthMines.GeometricFractions
