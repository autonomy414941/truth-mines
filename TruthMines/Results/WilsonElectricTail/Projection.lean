module

public import TruthMines.Results.WilsonElectricTail.PositiveWeights

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

private theorem centered (n : ℕ) (x y a : G) :
    (∫ z, (((n : ℝ)+1) * χ n (x*z⁻¹) - χ n (x*a⁻¹) * χ n (a*z⁻¹)) *
      (((n : ℝ)+1) * χ n (y*z⁻¹) - χ n (y*a⁻¹) * χ n (a*z⁻¹)) ∂dg) =
      ((n : ℝ)+1) * χ n (x*y⁻¹) - χ n (x*a⁻¹) * χ n (y*a⁻¹) := by
  let d := (n : ℝ)+1
  let c := χ n (x*a⁻¹)
  let e := χ n (y*a⁻¹)
  let f := fun u z : G => χ n (u*z⁻¹)
  have cf (u) : Continuous (f u) := by unfold f; fun_prop
  have h (z : G) : (d * f x z - c * f a z) * (d * f y z - e * f a z) =
      d^2 * (f x z * f y z) - d*e * (f x z * f a z) -
      d*c * (f y z * f a z) + c*e * (f a z * f a z) := by ring
  change (∫ z, (d * f x z - c * f a z) * (d * f y z - e * f a z) ∂dg) = _
  simp_rw [h]
  rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop)),
    integral_sub (cInt (by fun_prop)) (cInt (by fun_prop)),
    integral_sub (cInt (by fun_prop)) (cInt (by fun_prop))]
  simp_rw [integral_const_mul, f, spin_gram, mul_inv_cancel, χ_id]
  dsimp [d,c,e]
  field_simp
  ring

theorem deviation (n : ℕ) (a : G) :
    RP (fun x y => ((n : ℝ)+1) * χ n (x*y⁻¹) - χ n (x*a⁻¹) * χ n (y*a⁻¹)) := by
  simp_rw [← centered]
  exact RP.gram dg (fun z x => ((n : ℝ)+1) * χ n (x*z⁻¹) - χ n (x*a⁻¹) * χ n (a*z⁻¹))
    (by unfold Function.uncurry; fun_prop)

/-- A single matrix element of the electric projection gives a lower bound.
This inequality is valid for signed test functions. -/
theorem projection_test (n : ℕ) {f : G → ℝ} (hf : Continuous f) :
    (∫ x, χ n x * f x ∂dg)^2 ≤
      ((n : ℝ)+1) * ∫ p : G × G, χ n (p.1*p.2⁻¹) * (f p.1 * f p.2) ∂dg.prod dg := by
  have h := ((deviation n 1).mul (RP.sq hf)).mean dg
  simp only [inv_one, mul_one] at h
  have he (p : G × G) :
      (((n : ℝ)+1) * χ n (p.1*p.2⁻¹) - χ n p.1 * χ n p.2) * (f p.1 * f p.2) =
      ((n : ℝ)+1) * (χ n (p.1*p.2⁻¹) * (f p.1 * f p.2)) -
      (χ n p.1 * f p.1) * (χ n p.2 * f p.2) := by ring
  simp_rw [he] at h
  rw [integral_sub (cInt (by fun_prop)) (cInt (by fun_prop)), integral_const_mul,
    integral_prod_mul (fun x => χ n x * f x) (fun y => χ n y * f y)] at h
  rw [sq]
  exact sub_nonneg.mp h

end TruthMines.Results.WilsonElectricTail
