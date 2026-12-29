module

public import TruthMines.Results.WilsonElectricTail.Leading

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

namespace Band

/-- The tensor-power test includes a trivial summand to capture lower degrees. -/
def mass (k : ℕ) (f : G → ℝ) : ℝ :=
  ∫ p : G × G, (1 + χ 1 (p.1*p.2⁻¹))^k * (f p.1 * f p.2) ∂dg.prod dg

private theorem weight_pos (k : ℕ) :
    RP (fun x y : G => (1 + χ 1 (x*y⁻¹))^k) :=
  (RP.one.add (RP.spin 1 continuous_id)).pow k

private theorem lower {k : ℕ} {f t : G → ℝ} (hf : Continuous f) (ht : Continuous t)
    {d : ℝ} (hd : RP (fun x y => d * (1 + χ 1 (x*y⁻¹)) - t x * t y))
    (h : mass (k+1) f = 0) : mass k (fun x => t x * f x) = 0 := by
  have hp := ((weight_pos k).mul (RP.sq (ht.mul hf))).mean dg
  have he := (hd.mul ((weight_pos k).mul (RP.sq hf))).mean dg
  have m (p : G × G) :
      (d * (1 + χ 1 (p.1*p.2⁻¹)) - t p.1 * t p.2) *
      ((1 + χ 1 (p.1*p.2⁻¹))^k * (f p.1 * f p.2)) =
      d * ((1 + χ 1 (p.1*p.2⁻¹))^(k+1) * (f p.1 * f p.2)) -
      (1 + χ 1 (p.1*p.2⁻¹))^k * ((t p.1 * f p.1) * (t p.2 * f p.2)) := by ring
  simp_rw [m] at he
  rw [integral_sub (cInt (by fun_prop)) (cInt (by fun_prop)), integral_const_mul] at he
  change 0 ≤ d * mass (k+1) f - mass k (fun x => t x * f x) at he
  rw [h, mul_zero, sub_nonneg] at he
  exact le_antisymm he hp

private theorem test {k : ℕ} {f g : G → ℝ} (hg : Band k g)
    (hf : Continuous f) (h : mass k f = 0) : (∫ x, f x * g x ∂dg) = 0 := by
  induction hg generalizing f with
  | const a =>
    simp only [mass, pow_zero, one_mul, integral_prod_mul f f, mul_self_eq_zero] at h
    rw [integral_mul_const, h, zero_mul]
  | step _ ih =>
    apply ih hf
    have hd : RP (fun x y : G => 1 * (1 + χ 1 (x*y⁻¹)) - 1*1) := by
      simpa using RP.spin 1 (continuous_id (X := G))
    simpa using lower (t := fun _ => 1) hf continuous_const hd h
  | push _ a ih =>
    have hd : RP (fun x y : G => 2 * (1 + χ 1 (x*y⁻¹)) - χ 1 (x*a⁻¹) * χ 1 (y*a⁻¹)) := by
      convert (RP.one.scale (by norm_num : (0 : ℝ) ≤ 2)).add (deviation 1 a) using 1
      funext x y
      push_cast
      ring
    have ht : Continuous (fun x => χ 1 (x*a⁻¹)) := by fun_prop
    have e := ih (ht.mul hf) (lower hf ht hd h)
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using e
  | sub u v ih ij =>
    simp_rw [mul_sub]
    rw [integral_sub (cInt (by exact hf.mul u.cont)) (cInt (by exact hf.mul v.cont)), ih hf h, ij hf h, sub_self]

private theorem mass_spin {k n : ℕ} (h : k < n) (a : G) :
    mass k (fun x => χ n (x*a⁻¹)) = 0 := by
  unfold mass
  rw [integral_prod _ (cInt (by fun_prop))]
  have he (x : G) :
      (∫ y, (1 + χ 1 (x*y⁻¹))^k * (χ n (x*a⁻¹) * χ n (y*a⁻¹)) ∂dg) = 0 := by
    simp_rw [χ_symm 1 x, mul_left_comm _ (χ n (x*a⁻¹))]
    rw [integral_const_mul, ← integral_mul_right_eq_self _ x]
    simp_rw [mul_inv_cancel_right, mul_assoc]
    have hc (g y : G) : (1 + χ 1 (g*y))^k = (1 + χ 1 (y*g))^k := by rw [χ_swap 1 g]
    rw [central_spin _ (Leading.weight k).cont hc, (Leading.weight k).coeff n h.le,
      ite_eq_right h.ne', zero_div, zero_mul, mul_zero]
  simp only [he, integral_zero]

/-- Degrees below the measured spin vanish, even when all other factors
in a monomial point in different group directions. -/
theorem vanish {k n : ℕ} {g : G → ℝ} (hg : Band k g) (h : k < n) (a : G) :
    (∫ x, χ n (x*a⁻¹) * g x ∂dg) = 0 :=
  hg.test (by fun_prop) (mass_spin h a)

end Band

end TruthMines.Results.WilsonElectricTail
