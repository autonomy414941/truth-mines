module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bianchi and gauge contractions in a finite frame

These identities are independent of the choice of chart and number of frame
vectors. The genuine Levi-Civita curvature and harmonic subsidiary wave supply
their tensorial and differential hypotheses in the spatial-data application.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Core.Geometry.Lorentzian.HarmonicGaugeAlgebra


/-- The second contraction, with the index convention of the chart Ricci tensor.
The inputs are the once-contracted Bianchi identity, trace commutation, and
antisymmetry in the first lowered pair of the covariant curvature derivative. -/
theorem contract_second_bianchi {ι : Type*} [Fintype ι]
    (k : ι → ι → ℝ) (sym : ∀ a b, k a b = k b a)
    (dR L : ι → ι → ι → ι → ι → ℝ) (dRic : ι → ι → ι → ℝ)
    (raised : ∀ t a b i j, dR t a b i j = ∑ e, k a e * L t e b i j)
    (skew : ∀ t e b i j, L t e b i j = - L t b e i j)
    (trace : ∀ t e j, (∑ i, dR t i e i j) = dRic e t j)
    (once : ∀ b i j, (∑ t, dR t t b i j) = dRic b i j - dRic b j i) (j : ι) :
    2 * (∑ b, ∑ i, k b i * dRic b i j) = ∑ b, ∑ i, k b i * dRic b j i := by
  classical
  have reverse (F : ι → ι → ι → ℝ) :
      (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ b, ∑ a, F a b c := by
    calc
      _ = ∑ a, ∑ c, ∑ b, F a b c := sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ c, ∑ a, ∑ b, F a b c := sum_comm
      _ = _ := sum_congr rfl (fun _ _ => sum_comm)
  have switch (t i : ι) : (∑ b, k b i * dR t t b i j) = -(∑ e, k t e * dR t i e i j) := by
    simp_rw [raised, mul_sum]
    rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b _
    rw [skew t e b i j, sym b i]
    ring
  have row (t : ι) : (∑ i, ∑ b, k b i * dR t t b i j) = -(∑ e, k t e * dRic e t j) := by
    simp_rw [switch t]
    rw [sum_neg_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← mul_sum, trace]
  have lhs : (∑ b, ∑ i, k b i * ∑ t, dR t t b i j) = -(∑ t, ∑ e, k t e * dRic e t j) := by
    simp_rw [mul_sum]
    rw [reverse]
    simpa only [sum_neg_distrib] using sum_congr (rfl : (univ : Finset ι) = univ) (fun t _ => row t)
  have rhs : (∑ b, ∑ i, k b i * ∑ t, dR t t b i j) =
      (∑ b, ∑ i, k b i * dRic b i j) - ∑ b, ∑ i, k b i * dRic b j i := by
    simp_rw [once, mul_sub,sum_sub_distrib]
  have perm : (∑ t, ∑ e, k t e * dRic e t j) = ∑ b, ∑ i, k b i * dRic b i j := by
    rw [sum_comm]
    exact sum_congr rfl (fun b _ => sum_congr rfl (fun i _ => by rw [sym i b]))
  rw [rhs,perm] at lhs
  linarith

/-- In a symmetric reduced equation, the twice-contracted Bianchi identity implies the trace equation for the gauge Hessian. -/
theorem trace_symmetric_gradient {ι : Type*} [Fintype ι]
    (k : ι → ι → ℝ) (sy : ∀ a b, k a b = k b a)
    (K D : ι → ι → ι → ℝ) (sk : ∀ a b j, K a b j = K b a j)
    (jet : ∀ b i j, 2 * D b i j = K i b j + K i j b) (j : ι)
    (bianchi : 2 * (∑ b, ∑ i, k b i * D b i j) = ∑ b, ∑ i, k b i * D b j i) :
    (∑ b, ∑ i, k b i * K b i j) = 0 := by
  classical
  let T (F : ι → ι → ℝ) := ∑ b, ∑ i, k b i * F b i
  have scalar (F A B : ι → ι → ℝ) (h : ∀ b i, 2 * F b i = A b i + B b i) :
      2 * T F = T A + T B := by
    dsimp only [T]
    simp_rw [Finset.mul_sum]
    rw [←Finset.sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [←Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    calc
      2 * (k b i * F b i) = k b i * (2 * F b i) := by ring
      _ = _ := by rw [h,mul_add]
  let R := T (fun b i => K i j b)
  have one := scalar (fun b i=>D b i j) (fun b i=>K b i j) (fun b i=>K i j b)
    (fun b i=> (jet b i j).trans (by rw [sk i b j]))
  have two := scalar (fun b i=>D b j i) (fun b i=>K j b i) (fun b i=>K j i b)
    (fun b i=>jet b j i)
  have first : T (fun b i => K j b i) = R := by
    dsimp only [T,R]
    rw [Finset.sum_comm (f:=fun b i=>k b i * K j b i)]
    refine sum_congr rfl fun b _=>sum_congr rfl fun i _=>?_
    rw [sy i b,sk j i b]
  have second : T (fun b i => K j i b) = R := by
    apply congrArg T
    funext b i; exact sk j i b
  rw [first,second] at two
  change 2 * T (fun b i=>D b i j) = T (fun b i=>D b j i) at bianchi
  change 2 * T (fun b i=>D b i j) = T (fun b i=>K b i j) + R at one
  change T (fun b i=>K b i j) = 0
  linarith

/-- On an initial slice where the harmonic gauge vanishes, the symmetric reduced
Ricci tensor has only normal gauge derivatives. The normal Einstein constraints
then kill *all* these derivatives, for any shift consistent with the stated nonzero normal inverse component. -/
theorem normal_constraints_force_gauge_velocity {I : Type*} [Fintype I] [DecidableEq I]
    (n : I) (k R : I → I → ℝ) (v : I → ℝ)
    (sym : ∀ a b, k a b = k b a) (timelike : k n n ≠ 0)
    (red : ∀ i j, 2 * R i j = (if i = n then v j else 0) + (if j = n then v i else 0))
    (constraint : ∀ j, 2 * (∑ i, k n i * R i j) -
      (if j = n then ∑ a, ∑ b, k a b * R a b else 0) = 0) : ∀ j, v j = 0 := by
  classical
  have row (j : I) : 2 * (∑ i, k n i * R i j) =
      k n n * v j + (if j = n then ∑ i, k n i * v i else 0) := by
    calc
      _ = ∑ i, k n i * (2 * R i j) := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        simp_rw [red, mul_add, sum_add_distrib]
        by_cases e : j = n <;> simp [e, mul_ite]
  have trL : (∑ a, ∑ b, k a b * (if a = n then v b else 0)) = ∑ b, k n b * v b := by
    rw [sum_comm]
    simp [mul_ite]
  have trR : (∑ a, ∑ b, k a b * (if b = n then v a else 0)) = ∑ a, k n a * v a := by
    simp only [mul_ite, mul_zero, sum_ite_eq']
    refine sum_congr rfl fun a _ => ?_
    simp [sym a n]
  have tr : (∑ a, ∑ b, k a b * R a b) = ∑ a, k n a * v a := by
    have twice : 2 * (∑ a, ∑ b, k a b * R a b) =
        (∑ b, k n b * v b) + ∑ a, k n a * v a := by
      calc
        _ = ∑ a, ∑ b, k a b * (2 * R a b) := by
          simp only [mul_sum]
          exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
        _ = _ := by simp_rw [red, mul_add, sum_add_distrib]; rw [trL, trR]
    linarith
  intro j
  have h := constraint j
  rw [row, tr] at h
  exact (mul_eq_zero.mp (by linarith : k n n * v j = 0)).resolve_left timelike

end TruthMines.Core.Geometry.Lorentzian.HarmonicGaugeAlgebra
