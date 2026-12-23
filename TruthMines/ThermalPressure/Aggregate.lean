module

public import TruthMines.ThermalPressure.Nearby
public import TruthMines.ThermalPressure.Packing
public import TruthMines.ThermalPressure.Bounded

/-!
# Summing the entropy estimate over all spatial plaquettes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem packed_cost {k t m : ℕ} {r η M : ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (ht : 0 < t) (hp : t < 2*m) (hr : 0 ≤ r) (he : 0 ≤ η) (hm : 0 < M)
    (W : Face L → Op L) (hw : ∀ f, ‖W f‖ ≤ M) (hs : ∀ f, Inside (region k (sides f)) (W f)) :
    let T := transfer 2 (cube L) hβ
    r^(2*m) * (∑ f, (band T (2*m) r (star (W f)) - 2 * thermalSq T (2*m) (W f) - η)) *
      (M⁻¹^2 * η * M⁻¹^2) ≤ (neighbors k : ℝ) * (2048 * thermalCost T t (2*m)) := by
  let T := transfer 2 (cube L) hβ
  let a := M⁻¹^2 * η * M⁻¹^2
  let u (f : Face L) := band T (2*m) r (star (W f)) - 2 * thermalSq T (2*m) (W f) - η
  let w (f : Face L) := r^(2*m) * u f * a
  let R (f g : Face L) := Disjoint (region k (sides f)) (region k (sides g))
  have hR (f g : Face L) (h : g ∉ nearby k f) : R f g ∧ R g f :=
    ⟨nearby_disjoint k h, (nearby_disjoint k h).symm⟩
  have h (s : Finset (Face L)) (_ : s ⊆ Finset.univ)
      (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) :
      ∑ f ∈ s, w f ≤ 2048 * thermalCost T t (2*m) := by
    simp only [w, ← Finset.sum_mul, ← Finset.mul_sum]
    refine bounded_cost T ht hp hr he hm W hw s fun i hi j hj hij => ?_
    have hd := hc i hi j hj hij
    exact ⟨(hs i).adjoint.commute (hs j).adjoint hd, (hs i).adjoint.commute (hs j) hd⟩
  have hb := packing w (nearby k) (nearby_card k) (nearby_self k) hR Finset.univ h
  simp only [w, ← Finset.sum_mul, ← Finset.mul_sum] at hb
  exact hb

theorem aggregate {ε d : ℝ} (x w : Face L → ℝ)
    (h : ∀ f, x f ≤ ε/3 + d * w f) :
    (∑ f, x f) - ε * L^3 ≤ d * ∑ f, w f := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, face_count,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at ht
  linarith

theorem combine_bounds {r d a D w x y : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (ha : 0 < a)
    (hx : x ≤ d*w) (hw : r*w*a ≤ D*(2048*y)) :
    r*x ≤ d * D * 2048 / a * y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hr) ha.le).trans ?_
  linarith [mul_le_mul_of_nonneg_left hw hd.le]

end TruthMines.ThermalPressure
