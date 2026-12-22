module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.WeylArea
public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerOrbit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genuine local Weyl coordinates and the conformal orbit metric

This is part of the local Weyl reduction for stationary-axisymmetric vacuum metrics.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open TruthMines.Core.Geometry.Lorentzian.Ernst

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux

noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative (Plane)

def covector (α : Fin 2 → ℝ) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (α 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (α 1)

theorem covector_apply (α : Fin 2 → ℝ) (v : Plane) :
    covector α v = α 0*v.1+α 1*v.2 := by simp [covector,mul_comm]

def conjugacyForm (q : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : Plane → ℝ) (p : Plane) : Plane →L[ℝ] ℝ :=
  covector (meridionalHodge (q p) ![(fderiv ℝ ρ p) (1,0),(fderiv ℝ ρ p) (0,1)])

private theorem bilinear_symmetric_of_cross
    (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) (h : B (1,0) (0,1) = B (0,1) (1,0))
    (x y : Plane) : B x y = B y x := by
  have dec (v : Plane) : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
    ext <;> simp
  have expand (u v : Plane) : B u v =
      u.1*v.1*B (1,0) (1,0) + u.1*v.2*B (1,0) (0,1) +
      u.2*v.1*B (0,1) (1,0) + u.2*v.2*B (0,1) (0,1) := by
    conv_lhs => rw [dec u,dec v]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  rw [expand x y,expand y x,h]
  ring

/-- The analytic primitive for the actual Hodge-conjugate one-form, reusing
Mathlib's constructive Poincaré lemma for convex orbit-coordinate charts.
The cross derivative equality is the closedness condition to be supplied
by the vacuum orbit-area equation. -/
private theorem weyl_jacobian_numerator_pos {A B C r s : ℝ} (hA : 0 < A)
    (hG : 0 < A*C-B^2) (hgrad : r ≠ 0 ∨ s ≠ 0) :
    0 < C*r^2-2*B*r*s+A*s^2 := by
  have he : C*r^2-2*B*r*s+A*s^2 =
      A*(s-(B/A)*r)^2 + (A*C-B^2)/A*r^2 := by field_simp [hA.ne']; ring
  rw [he]
  by_cases hr : r=0
  · have hs : s ≠ 0 := hgrad.resolve_left (by simp [hr])
    simp [hr, mul_pos hA (sq_pos_of_ne_zero hs)]
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (div_pos hG hA) (sq_pos_of_ne_zero hr))


open Filter
open scoped Topology Matrix

/-- The standard density-weighted raised gradient in an orbit chart. -/
def densitizedGradient (q : Plane → Matrix (Fin 2) (Fin 2) ℝ) (ρ : Plane → ℝ)
    (p : Plane) : Fin 2 → ℝ :=
  fun i => √(q p).det * (((q p)⁻¹) *ᵥ ![(fderiv ℝ ρ p) (1,0),(fderiv ℝ ρ p) (0,1)]) i

/-- The scalar Laplace–Beltrami operator in volume divergence coordinates. -/
def densityLaplacian (q : Plane → Matrix (Fin 2) (Fin 2) ℝ) (ρ : Plane → ℝ) (p : Plane) : ℝ :=
  ((fderiv ℝ (fun x => densitizedGradient q ρ x 0) p) (1,0) +
    (fderiv ℝ (fun x => densitizedGradient q ρ x 1) p) (0,1)) / √(q p).det

private theorem hodge_eq_flux (q : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 2 → ℝ)
    (hs : q 0 1 = q 1 0) (hd : 0 < q.det) :
    meridionalHodge q α 0 = -(√q.det * (q⁻¹ *ᵥ α) 1) ∧
      meridionalHodge q α 1 = √q.det * (q⁻¹ *ᵥ α) 0 := by
  have hr := Real.sqrt_pos.mpr hd
  have hsq : (√q.det)^2 = q.det := Real.sq_sqrt hd.le
  have scale : √q.det * q.det⁻¹ = (√q.det)⁻¹ := by
    field_simp [hr.ne',hd.ne']
    nlinarith only [hsq]
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two]
  constructor
  · simp [meridionalHodge,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hs]
    simp only [mul_add,mul_neg,← mul_assoc,scale,div_eq_mul_inv]
    ring
  · simp [meridionalHodge,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hs]
    simp only [mul_add,mul_neg,← mul_assoc,scale,div_eq_mul_inv]
    ring

private theorem closure_of_harmonic (q : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : Plane → ℝ) {S : Set Plane} (hS : IsOpen S)
    (hs : ∀ x ∈ S, q x 0 1 = q x 1 0)
    (hd : ∀ x ∈ S, 0 < (q x).det)
    (hm : DifferentiableOn ℝ (conjugacyForm q ρ) S)
    (hh : ∀ x ∈ S, densityLaplacian q ρ x = 0) :
    ∀ p ∈ S, (fderiv ℝ (conjugacyForm q ρ) p) (1,0) (0,1) =
      (fderiv ℝ (conjugacyForm q ρ) p) (0,1) (1,0) := by
  intro p hp
  let A := conjugacyForm q ρ
  let X : Plane := (1,0)
  let Y : Plane := (0,1)
  have hA : DifferentiableAt ℝ A p := hm.differentiableAt (hS.mem_nhds hp)
  have ht (v : Plane) : HasFDerivAt (fun x => A x v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ A p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hA.hasFDerivAt
  have hXY : (fun x => A x X) =ᶠ[𝓝 p] fun x => -(densitizedGradient q ρ x 1) := by
    filter_upwards [hS.mem_nhds hp] with x hx
    simpa [A,X,conjugacyForm,covector_apply,densitizedGradient] using
      (hodge_eq_flux (q x) ![(fderiv ℝ ρ x) (1,0),(fderiv ℝ ρ x) (0,1)] (hs x hx) (hd x hx)).1
  have hYX : (fun x => A x Y) =ᶠ[𝓝 p] fun x => densitizedGradient q ρ x 0 := by
    filter_upwards [hS.mem_nhds hp] with x hx
    simpa [A,Y,conjugacyForm,covector_apply,densitizedGradient] using
      (hodge_eq_flux (q x) ![(fderiv ℝ ρ x) (1,0),(fderiv ℝ ρ x) (0,1)] (hs x hx) (hd x hx)).2
  have dx : HasFDerivAt (fun x => -(densitizedGradient q ρ x 1))
      ((ContinuousLinearMap.apply ℝ ℝ X).comp (fderiv ℝ A p)) p :=
    (ht X).congr_of_eventuallyEq hXY.symm
  have dy : HasFDerivAt (fun x => densitizedGradient q ρ x 0)
      ((ContinuousLinearMap.apply ℝ ℝ Y).comp (fderiv ℝ A p)) p :=
    (ht Y).congr_of_eventuallyEq hYX.symm
  have dx' : fderiv ℝ (fun x => densitizedGradient q ρ x 1) p =
      -((ContinuousLinearMap.apply ℝ ℝ X).comp (fderiv ℝ A p)) :=
    (dx.neg.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by funext t; simp))).fderiv
  have hz := hh p hp
  unfold densityLaplacian at hz
  rw [div_eq_zero_iff] at hz
  have hsum := hz.resolve_right (Real.sqrt_pos.mpr (hd p hp)).ne'
  rw [dx',dy.fderiv] at hsum
  change (fderiv ℝ A p) X Y + -(fderiv ℝ A p) Y X = 0 at hsum
  exact eq_of_sub_eq_zero hsum

open scoped ContDiff

private theorem linear_on_plane (L : Plane →L[ℝ] ℝ) (w : Plane) :
    L w = w.1*L (1,0)+w.2*L (0,1) := by
  have h : w = w.1 • ((1,0) : Plane) + w.2 • ((0,1) : Plane) := by
    apply Prod.ext <;> simp
  calc
    L w = L (w.1 • ((1,0) : Plane) + w.2 • ((0,1) : Plane)) := congrArg (fun v => L v) h
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

private theorem product_pairing_injective (L K : Plane →L[ℝ] ℝ)
    (h : L (1,0)*K (0,1)-L (0,1)*K (1,0) ≠ 0) :
    Function.Injective (L.prod K) := by
  have hker (w : Plane) (hw : (L.prod K) w = 0) : w = 0 := by
    have r₀ : L w = 0 := congrArg Prod.fst hw
    have r₁ : K w = 0 := congrArg Prod.snd hw
    rw [linear_on_plane L] at r₀
    rw [linear_on_plane K] at r₁
    have ha : (L (1,0)*K (0,1)-L (0,1)*K (1,0))*w.1 = 0 := by
      linear_combination K (0,1)*r₀-L (0,1)*r₁
    have hb : (L (1,0)*K (0,1)-L (0,1)*K (1,0))*w.2 = 0 := by
      linear_combination L (1,0)*r₁-K (1,0)*r₀
    exact Prod.ext ((mul_eq_zero.mp ha).resolve_left h) ((mul_eq_zero.mp hb).resolve_left h)
  intro u v huv
  apply sub_eq_zero.mp
  exact hker (u-v) (by rw [map_sub,huv,sub_self])

private theorem weylDerivative_equiv
    (q : Plane → Matrix (Fin 2) (Fin 2) ℝ) (ρ : Plane → ℝ) (p : Plane)
    (hs : q p 0 1 = q p 1 0) (hd : 0 < (q p).det) (hA : 0 < q p 0 0)
    (hgrad : (fderiv ℝ ρ p) (1,0) ≠ 0 ∨ (fderiv ℝ ρ p) (0,1) ≠ 0) :
    ∃ B : Plane ≃L[ℝ] Plane, (B : Plane →L[ℝ] Plane) =
      (fderiv ℝ ρ p).prod (conjugacyForm q ρ p) := by
  let L := fderiv ℝ ρ p
  let K := conjugacyForm q ρ p
  let B := L.prod K
  have hq : 0 < q p 0 0*q p 1 1-(q p 0 1)^2 := by
    simpa [Matrix.det_fin_two,← hs,pow_two] using hd
  have hJ : 0 < L (1,0)*K (0,1)-L (0,1)*K (1,0) := by
    have hn : 0 < q p 1 1*(L (1,0))^2-2*q p 0 1*L (1,0)*L (0,1)+q p 0 0*(L (0,1))^2 :=
      weyl_jacobian_numerator_pos hA hq hgrad
    have hsqrt := Real.sqrt_pos.mpr hd
    have he : L (1,0)*K (0,1)-L (0,1)*K (1,0) =
        (q p 1 1*(L (1,0))^2-2*q p 0 1*L (1,0)*L (0,1)+q p 0 0*(L (0,1))^2)/√(q p).det := by
      simp only [K,conjugacyForm,covector_apply,mul_zero,mul_one,zero_add,add_zero]
      change L (1,0)*((q p 1 1 * L (1,0) - q p 1 0 * L (0,1))/√(q p).det) -
        L (0,1)*((q p 0 1 * L (1,0) - q p 0 0 * L (0,1))/√(q p).det) = _
      rw [← hs]
      ring
    rw [he]
    exact div_pos hn hsqrt
  have hInj : Function.Injective B := product_pairing_injective L K hJ.ne'
  have hBinj : Function.Injective B.toLinearMap := hInj
  let e₀ : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective B.toLinearMap ⟨hBinj,LinearMap.injective_iff_surjective.mp hBinj⟩).toContinuousLinearEquiv
  exact ⟨e₀,rfl⟩

/-- A genuine local coordinate chart at any noncritical point of the Weyl radius. -/
private theorem local_weyl_chart_of_conjugacy (q : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ z : Plane → ℝ) (p : Plane)
    (hs : q p 0 1 = q p 1 0) (hd : 0 < (q p).det) (hA : 0 < q p 0 0)
    (hρ : ContDiffAt ℝ ∞ ρ p) (hz : ContDiffAt ℝ ∞ z p)
    (hderz : HasFDerivAt z (conjugacyForm q ρ p) p)
    (hgrad : (fderiv ℝ ρ p) (1,0) ≠ 0 ∨ (fderiv ℝ ρ p) (0,1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, p ∈ e.source ∧
      (e : Plane → Plane) = fun y => (ρ y,z y) := by
  obtain ⟨B,hB⟩ := weylDerivative_equiv q ρ p hs hd hA hgrad
  let W := fun y => (ρ y,z y)
  have hW : ContDiffAt ℝ ∞ W p := hρ.prodMk hz
  have hder : HasFDerivAt W (B : Plane →L[ℝ] Plane) p := by
    rw [hB]
    exact (hρ.differentiableAt (by simp)).hasFDerivAt.prodMk hderz
  have hstrict := hW.hasStrictFDerivAt' hder (by simp)
  exact ⟨hstrict.toOpenPartialHomeomorph W,hstrict.mem_toOpenPartialHomeomorph_source,rfl⟩

open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative (S BMat planarBasis)

/-- The differential quadratic form appearing in the oriented Weyl Jacobian. -/
def weylNumerator (q : Plane → BMat) (ρ : Plane → ℝ) (y : Plane) : ℝ :=
  q y 1 1 * (first ρ 0 y)^2 - 2*q y 0 1 * first ρ 0 y * first ρ 1 y + q y 0 0 * (first ρ 1 y)^2

/-- The conformal factor of the physical orbit metric in Weyl coordinates. -/
def weylFactor (q : Plane → BMat) (ρ : Plane → ℝ) (y : Plane) : ℝ :=
  (q y).det / weylNumerator q ρ y

private theorem first_smooth {ρ : Plane → ℝ} {p : Plane} (hρ : ContDiffAt ℝ ∞ ρ p) (a : S) :
    ContDiffAt ℝ ∞ (first ρ a) p := by
  apply directional_contDiffAt
  simpa using hρ

private theorem determinant_smooth {q : Plane → BMat} {p : Plane}
    (hc : ∀ i j : S, ContDiffAt ℝ ∞ (fun y => q y i j) p) :
    ContDiffAt ℝ ∞ (fun y => (q y).det) p := by
  simp_rw [Matrix.det_fin_two]
  exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))

private theorem conjugacy_smooth (q : Plane → BMat) (ρ : Plane → ℝ) {p : Plane}
    (hd : 0 < (q p).det) (hc : ∀ i j : S, ContDiffAt ℝ ∞ (fun y => q y i j) p)
    (hρ : ContDiffAt ℝ ∞ ρ p) :
    ContDiffAt ℝ ∞ (conjugacyForm q ρ) p := by
  let A (y : Plane) := q y 0 0
  let B (y : Plane) := q y 0 1
  let C (y : Plane) := q y 1 0
  let D (y : Plane) := q y 1 1
  let R (y : Plane) := √(q y).det
  let w₀ (y : Plane) := (B y * first ρ 0 y - A y * first ρ 1 y) / R y
  let w₁ (y : Plane) := (D y * first ρ 0 y - C y * first ρ 1 y) / R y
  have hR : ContDiffAt ℝ ∞ R p := (determinant_smooth hc).sqrt hd.ne'
  have hRn : R p ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have h₀ : ContDiffAt ℝ ∞ w₀ p :=
    (((hc 0 1).mul (first_smooth hρ 0)).sub ((hc 0 0).mul (first_smooth hρ 1))).div hR hRn
  have h₁ : ContDiffAt ℝ ∞ w₁ p :=
    (((hc 1 1).mul (first_smooth hρ 0)).sub ((hc 1 0).mul (first_smooth hρ 1))).div hR hRn
  let lx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let ly := ContinuousLinearMap.snd ℝ ℝ ℝ
  have heq : conjugacyForm q ρ = fun y => w₀ y • lx + w₁ y • ly := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    simp [conjugacyForm,covector_apply,meridionalHodge,w₀,w₁,A,B,C,D,R,lx,ly,first,directional,E,planarBasis]
  rw [heq]
  exact (h₀.smul_const lx).add (h₁.smul_const ly)

private theorem primitive_smooth (q : Plane → BMat) (ρ z : Plane → ℝ)
    {U : Set Plane} (ho : IsOpen U) {p : Plane} (hp : p ∈ U)
    (hΦ : ContDiffAt ℝ ∞ (conjugacyForm q ρ) p)
    (hz : ∀ y ∈ U, HasFDerivAt z (conjugacyForm q ρ y) y) : ContDiffAt ℝ ∞ z p := by
  rw [contDiffAt_infty]
  intro n
  cases n with
  | zero =>
      apply contDiffAt_zero.mpr
      exact ⟨U,ho.mem_nhds hp,fun y hy => (hz y hy).continuousAt.continuousWithinAt⟩
  | succ n =>
      apply (contDiffAt_succ_iff_hasFDerivAt (n := n)).mpr
      exact ⟨conjugacyForm q ρ,⟨U,ho.mem_nhds hp,hz⟩,(contDiffAt_infty.mp hΦ) n⟩

private theorem weylFactor_smooth {q : Plane → BMat} {ρ : Plane → ℝ} {p : Plane}
    (hc : ∀ i j : S, ContDiffAt ℝ ∞ (fun y => q y i j) p) (hρ : ContDiffAt ℝ ∞ ρ p)
    (hn : 0 < weylNumerator q ρ p) : ContDiffAt ℝ ∞ (weylFactor q ρ) p := by
  have h₀ := first_smooth hρ 0
  have h₁ := first_smooth hρ 1
  have ha : ContDiffAt ℝ ∞ (fun y => q y 1 1 * (first ρ 0 y)^2) p := (hc 1 1).mul (h₀.pow 2)
  have hb : ContDiffAt ℝ ∞ (fun y => 2*q y 0 1 * first ρ 0 y * first ρ 1 y) p :=
    (((contDiffAt_const (c := (2:ℝ))).mul (hc 0 1)).mul h₀).mul h₁
  have hc' : ContDiffAt ℝ ∞ (fun y => q y 0 0 * (first ρ 1 y)^2) p := (hc 0 0).mul (h₁.pow 2)
  exact (determinant_smooth hc).div ((ha.sub hb).add hc') hn.ne'

private theorem conformal_gram_from_hodge (q : Matrix (Fin 2) (Fin 2) ℝ)
    (α : Fin 2 → ℝ) (hs : q 0 1 = q 1 0) (hd : 0 < q.det)
    (hN : 0 < q 1 1 * (α 0)^2 - 2 * q 0 1 * α 0 * α 1 + q 0 0 * (α 1)^2) :
    let ℓ := q.det / (q 1 1 * (α 0)^2 - 2*q 0 1 * α 0 * α 1 + q 0 0 * (α 1)^2)
    0 < ℓ ∧ q = ℓ •
      (Matrix.vecMulVec α α + Matrix.vecMulVec (meridionalHodge q α) (meridionalHodge q α)) := by
  let A := q 0 0
  let B := q 0 1
  let C := q 1 1
  let r := α 0
  let s := α 1
  let Δ := q.det
  let d := √Δ
  let n := C*r^2 - 2*B*r*s + A*s^2
  have hn : 0 < n := hN
  have hΔ : 0 < Δ := hd
  have hdet : Δ = A*C-B^2 := by
    change q.det = q 0 0 * q 1 1 - (q 0 1)^2
    rw [Matrix.det_fin_two,←hs,pow_two]
  have hd2 : d*d = Δ := by
    rw [← pow_two]
    exact Real.sq_sqrt hΔ.le
  have hh00 : r*r + ((B*r-A*s)/d)*((B*r-A*s)/d) = A*n/Δ := by
    rw [div_mul_div_comm,hd2]
    field_simp [hΔ.ne']
    dsimp only [n]
    rw [hdet]
    ring
  have hh01 : r*s + ((B*r-A*s)/d)*((C*r-B*s)/d) = B*n/Δ := by
    rw [div_mul_div_comm,hd2]
    field_simp [hΔ.ne']
    dsimp only [n]
    rw [hdet]
    ring
  have hh11 : s*s + ((C*r-B*s)/d)*((C*r-B*s)/d) = C*n/Δ := by
    rw [div_mul_div_comm,hd2]
    field_simp [hΔ.ne']
    dsimp only [n]
    rw [hdet]
    ring
  have cancel (a : ℝ) : (Δ/n)*(a*n/Δ) = a := by
    field_simp [hΔ.ne',hn.ne']
  refine ⟨div_pos hΔ hn,?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change A = (Δ/n)*(r*r + ((B*r-A*s)/d)*((B*r-A*s)/d))
    rw [hh00,cancel]
  · change B = (Δ/n)*(r*s + ((B*r-A*s)/d)*((C*r-q 1 0*s)/d))
    rw [← hs,hh01,cancel]
  · change q 1 0 = (Δ/n)*(s*r + ((C*r-q 1 0*s)/d)*((B*r-A*s)/d))
    rw [← hs,mul_comm s r,mul_comm ((C*r-B*s)/d) ((B*r-A*s)/d),hh01,cancel]
  · change C = (Δ/n)*(s*s + ((C*r-q 1 0*s)/d)*((C*r-q 1 0*s)/d))
    rw [← hs,hh11,cancel]



open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives


/-- The smooth local conjugate chart puts the positive orbit metric in
conformal coordinates with a smooth, explicit positive factor. -/
private theorem local_conformal_weyl_chart_of_conjugacy (q : Plane → BMat)
    (ρ z : Plane → ℝ) {U : Set Plane} (ho : IsOpen U) {p : Plane} (hp : p ∈ U)
    (hs : ∀ y ∈ U, q y 0 1 = q y 1 0) (hd : ∀ y ∈ U, 0 < (q y).det)
    (hA : ∀ y ∈ U, 0 < q y 0 0)
    (hc : ∀ y ∈ U, ∀ i j : S, ContDiffAt ℝ ∞ (fun x => q x i j) y)
    (hr : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y)
    (hz : ∀ y ∈ U, HasFDerivAt z (conjugacyForm q ρ y) y)
    (hgrad : (fderiv ℝ ρ p) (1,0) ≠ 0 ∨ (fderiv ℝ ρ p) (0,1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, p ∈ e.source ∧
      (e : Plane → Plane) = (fun y => (ρ y,z y)) ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (weylFactor q ρ) e.source ∧
      ∀ y ∈ e.source, 0 < weylFactor q ρ y ∧ q y = weylFactor q ρ y •
        (Matrix.vecMulVec (fun a => first ρ a y) (fun a => first ρ a y) +
          Matrix.vecMulVec (fun a => first z a y) (fun a => first z a y)) := by
  have hZ (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ z y :=
    primitive_smooth q ρ z ho hy (conjugacy_smooth q ρ (hd y hy) (hc y hy) (hr y hy)) hz
  obtain ⟨e,he,heq⟩ := local_weyl_chart_of_conjugacy q ρ z p (hs p hp) (hd p hp)
    (hA p hp) (hr p hp) (hZ p hp) (hz p hp) hgrad
  have hN : ∀ᶠ y in 𝓝 p, (fderiv ℝ ρ y) (1,0) ≠ 0 ∨ (fderiv ℝ ρ y) (0,1) ≠ 0 := by
    cases hgrad with
    | inl hn => exact ((first_smooth (hr p hp) 0).continuousAt.eventually_ne hn).mono fun y hy => Or.inl hy
    | inr hn => exact ((first_smooth (hr p hp) 1).continuousAt.eventually_ne hn).mono fun y hy => Or.inr hy
  have hUp : ∀ᶠ y in 𝓝 p, y ∈ U := ho.mem_nhds hp
  obtain ⟨W,hW,hWo,hpW⟩ := mem_nhds_iff.mp (hUp.and hN)
  let e' := e.restr W
  have heS : e'.source = e.source ∩ W := e.restr_source' W hWo
  have heq' : (e' : Plane → Plane) = (fun y => (ρ y,z y)) := heq
  have hSub : e'.source ⊆ U := by
    intro y hy
    rw [heS] at hy
    exact (hW hy.2).1
  have hNon (y : Plane) (hy : y ∈ e'.source) :
      (fderiv ℝ ρ y) (1,0) ≠ 0 ∨ (fderiv ℝ ρ y) (0,1) ≠ 0 := by
    rw [heS] at hy
    exact (hW hy.2).2
  have hfAt (y : Plane) (hy : y ∈ e'.source) : ContDiffAt ℝ ∞ e' y := by
    rw [heq']
    exact (hr y (hSub hy)).prodMk (hZ y (hSub hy))
  have hiAt (x : Plane) (hx : x ∈ e'.target) : ContDiffAt ℝ ∞ e'.symm x := by
    let y := e'.symm x
    have hy : y ∈ e'.source := e'.map_target hx
    have hyU := hSub hy
    obtain ⟨B,hB⟩ := weylDerivative_equiv q ρ y (hs y hyU) (hd y hyU) (hA y hyU) (hNon y hy)
    have hder : HasFDerivAt e' (B : Plane →L[ℝ] Plane) y := by
      rw [hB,heq']
      exact ((hr y hyU).differentiableAt (by simp)).hasFDerivAt.prodMk (hz y hyU)
    exact e'.contDiffAt_symm hx hder (hfAt y hy)
  have hNum (y : Plane) (hy : y ∈ e'.source) : 0 < weylNumerator q ρ y := by
    have hyU := hSub hy
    have hd' : 0 < q y 0 0 * q y 1 1 - (q y 0 1)^2 := by
      simpa [Matrix.det_fin_two,← hs y hyU,pow_two] using hd y hyU
    exact weyl_jacobian_numerator_pos (hA y hyU) hd' (hNon y hy)
  refine ⟨e',heS.symm ▸ ⟨he,hpW⟩,heq',hSub,
    (fun y hy => (hfAt y hy).contDiffWithinAt), (fun x hx => (hiAt x hx).contDiffWithinAt),
    (fun y hy => (weylFactor_smooth (hc y (hSub hy)) (hr y (hSub hy)) (hNum y hy)).contDiffWithinAt),?_⟩
  intro y hy
  have hyU := hSub hy
  let α : Fin 2 → ℝ := fun a => first ρ a y
  have hh : meridionalHodge (q y) α = fun a => first z a y := by
    funext a
    unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
    rw [(hz y hyU).fderiv]
    fin_cases a <;> simp [conjugacyForm,covector_apply,meridionalHodge,first,directional,E,planarBasis,α]
  have hq := conformal_gram_from_hodge (q y) α (hs y hyU) (hd y hyU) (hNum y hy)
  rw [hh] at hq
  exact hq



end
end TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux
open TruthMines.Core.Geometry.Lorentzian.Ernst
open scoped Topology ContDiff

private theorem first_sqrt_entry {f : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p)
    (hn : f p ≠ 0) (a : S) :
    first (fun y => √(f y)) a p = first f a p/(2*√(f p)) := by
  unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
  rw [(hf.hasFDerivAt.sqrt hn).fderiv]
  simp [div_eq_mul_inv,mul_comm]

private theorem first_div_entry {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hn : g p ≠ 0) (a : S) :
    first (fun y => f y/g y) a p = (first f a p*g p-f p*first g a p)/(g p)^2 := by
  have hi : HasFDerivAt (fun y => (g y)⁻¹) ((-((g p)^2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hn).comp_hasFDerivAt p hg.hasFDerivAt
  have hei : first (fun y => (g y)⁻¹) a p = (-((g p)^2)⁻¹)*first g a p := by
    unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
    rw [hi.fderiv]
    rfl
  rw [show (fun y => f y/g y) = (fun y => f y*(g y)⁻¹) by funext y; exact div_eq_mul_inv _ _,
    first_mul hf hi.differentiableAt,hei]
  field_simp [hn]
  ring

private theorem flux_entry_formula (q : Plane → BMat) (ρ : Plane → ℝ) (y : Plane)
    (hs : q y 0 1 = q y 1 0) (hd : 0 < (q y).det) (a : S) :
    densitizedGradient q ρ y a =
      raisedFluxNumerator (q y 0 0) (q y 0 1) (q y 1 1) (fun k => first ρ k y) a / √(q y).det := by
  let α : S → ℝ := ![(fderiv ℝ ρ y) (1,0),(fderiv ℝ ρ y) (0,1)]
  have he := hodge_eq_flux (q y) α hs hd
  fin_cases a
  · calc
      densitizedGradient q ρ y 0 = meridionalHodge (q y) α 1 := he.2.symm
      _ = _ := by simp [raisedFluxNumerator,meridionalHodge,α,first,TruthMines.Core.Geometry.Lorentzian.Ernst.directional,
          TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.planarBasis,
          TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives.E,hs]
  · calc
      densitizedGradient q ρ y 1 = -meridionalHodge (q y) α 0 := by rw [he.1,neg_neg]; rfl
      _ = _ := by
        simp [raisedFluxNumerator,meridionalHodge,α,first,TruthMines.Core.Geometry.Lorentzian.Ernst.directional,
          TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.planarBasis,
          TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives.E,hs]
        ring

/-- Identify the two standard formulas for the same scalar Laplace–Beltrami
operator without assuming that the supplied orbit chart is conformal. -/
theorem covariant_laplace_eq_density (q : Plane → BMat) (ρ : Plane → ℝ) {U : Set Plane} (ho : IsOpen U)
    (hs : ∀ p ∈ U, q p 0 1 = q p 1 0)
    (hd : ∀ p ∈ U, 0 < (q p).det)
    (hc : ∀ p ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun y => q y i j) p)
    {p : Plane} (hp : p ∈ U) (hρ : ContDiffAt ℝ 2 ρ p) :
    scalarCovariantLaplace (q p)⁻¹ (firstBlock q p) (fun i => first ρ i p) (fun i j => second ρ i j p) =
      densityLaplacian q ρ p := by
  let A := fun y => q y 0 0
  let B := fun y => q y 0 1
  let C := fun y => q y 1 1
  let D := fun y => √(q y).det
  let N := fun y => raisedFluxNumerator (A y) (B y) (C y) (fun i => first ρ i y)
  have hA : DifferentiableAt ℝ A p := (hc p hp 0 0).differentiableAt (by norm_num)
  have hB : DifferentiableAt ℝ B p := (hc p hp 0 1).differentiableAt (by norm_num)
  have hC : DifferentiableAt ℝ C p := (hc p hp 1 1).differentiableAt (by norm_num)
  have hR (i : S) : DifferentiableAt ℝ (first ρ i) p :=
    (first_contDiffAt hρ i).differentiableAt (by norm_num)
  have hdet (y : Plane) (hy : y ∈ U) : (q y).det = A y*C y-B y*B y := by
    rw [Matrix.det_fin_two,← hs y hy]
  have hev : (fun y => (q y).det) =ᶠ[𝓝 p] fun y => A y*C y-B y*B y := by
    filter_upwards [ho.mem_nhds hp] with y hy using hdet y hy
  have hDt : DifferentiableAt ℝ (fun y => (q y).det) p :=
    ((hA.mul hC).sub (hB.mul hB)).congr_of_eventuallyEq hev
  have hD : DifferentiableAt ℝ D p := (hDt.hasFDerivAt.sqrt (hd p hp).ne').differentiableAt
  have hDnz : D p ≠ 0 := (Real.sqrt_pos.mpr (hd p hp)).ne'
  have hN (i : S) : DifferentiableAt ℝ (fun y => N y i) p := by
    fin_cases i
    · exact (hC.mul (hR 0)).sub (hB.mul (hR 1))
    · exact (hA.mul (hR 1)).sub (hB.mul (hR 0))
  have hFlux (i : S) : first (fun y => densitizedGradient q ρ y i) i p =
      (first (fun y => N y i) i p * D p - N p i * first D i p)/(D p)^2 := by
    have heq : (fun y => densitizedGradient q ρ y i) =ᶠ[𝓝 p] fun y => N y i/D y := by
      filter_upwards [ho.mem_nhds hp] with y hy using flux_entry_formula q ρ y (hs y hy) (hd y hy) i
    exact (first_eq heq i).trans (first_div_entry (hN i) hD hDnz i)
  have hD₁ (i : S) :
      first D i p = determinantFirst (A p) (B p) (C p) (fun k => first A k p) (fun k => first B k p)
        (fun k => first C k p) i / (2*D p) := by
    change first (fun y => √(q y).det) i p = _
    rw [first_sqrt_entry hDt (hd p hp).ne',first_eq hev,
      first_sub (f := fun y => A y*C y) (g := fun y => B y*B y) (hA.mul hC) (hB.mul hB),
      first_mul hA hC,first_mul hB hB]
    unfold determinantFirst D
    ring
  have hN₀ : first (fun y => N y 0) 0 p =
      first C 0 p*first ρ 0 p+C p*second ρ 0 0 p-first B 0 p*first ρ 1 p-B p*second ρ 0 1 p := by
    change first (fun y => C y*first ρ 0 y-B y*first ρ 1 y) 0 p = _
    rw [first_sub (f := fun y => C y*first ρ 0 y) (g := fun y => B y*first ρ 1 y)
      (hC.mul (hR 0)) (hB.mul (hR 1)),first_mul hC (hR 0),first_mul hB (hR 1)]
    unfold second
    ring
  have hN₁ : first (fun y => N y 1) 1 p =
      first A 1 p*first ρ 1 p+A p*second ρ 1 1 p-first B 1 p*first ρ 0 p-B p*second ρ 1 0 p := by
    change first (fun y => A y*first ρ 1 y-B y*first ρ 0 y) 1 p = _
    rw [first_sub (f := fun y => A y*first ρ 1 y) (g := fun y => B y*first ρ 0 y)
      (hA.mul (hR 1)) (hB.mul (hR 0)),first_mul hA (hR 1),first_mul hB (hR 0)]
    unfold second
    ring
  have hdx : A p*C p-(B p)^2 = (D p)^2 := by
    unfold D
    rw [Real.sq_sqrt (hd p hp).le,hdet p hp,pow_two]
  have he := laplace_divergence_jet (A p) (B p) (C p) (by rw [hdx]; exact pow_ne_zero _ hDnz)
    (fun k => first A k p) (fun k => first B k p) (fun k => first C k p)
    (fun k => first ρ k p) (fun k l => second ρ k l p)
  have hs' : (fun k => sym2 (first A k p) (first B k p) (first C k p)) = firstBlock q p := by
    funext k
    exact repr_sym2 (firstBlock q p k) (firstBlock_offdiag ho hp hs k)
  dsimp only at he
  rw [repr_sym2 (q p) (hs p hp),hs'] at he
  rw [he]
  change _ = (first (fun y => densitizedGradient q ρ y 0) 0 p +
    first (fun y => densitizedGradient q ρ y 1) 1 p)/D p
  rw [hFlux 0,hFlux 1,hD₁ 0,hD₁ 1,hN₀,hN₁,hdx]
  unfold raisedFluxNumeratorDivergence N
  field_simp [hDnz]
  ring


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section

open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.Ernst
open scoped Topology Manifold ContDiff

private theorem conjugacy_diffAt (q : Plane → BMat) (ρ : Plane → ℝ) {U : Set Plane} (ho : IsOpen U)
    (hd : ∀ p ∈ U, 0 < (q p).det)
    (hc : ∀ p ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun y => q y i j) p)
    {p : Plane} (hp : p ∈ U) (hρ : ContDiffAt ℝ 2 ρ p) :
    DifferentiableAt ℝ (conjugacyForm q ρ) p := by
  let x₁ := fun y => q y 0 0
  let x₂ := fun y => q y 0 1
  let x₃ := fun y => q y 1 0
  let x₄ := fun y => q y 1 1
  let D := fun y => √(q y).det
  let ω₀ := fun y => (x₂ y * first ρ 0 y - x₁ y * first ρ 1 y) / D y
  let ω₁ := fun y => (x₄ y * first ρ 0 y - x₃ y * first ρ 1 y) / D y
  have hx₁ : DifferentiableAt ℝ x₁ p := (hc p hp 0 0).differentiableAt (by norm_num)
  have hx₂ : DifferentiableAt ℝ x₂ p := (hc p hp 0 1).differentiableAt (by norm_num)
  have hx₃ : DifferentiableAt ℝ x₃ p := (hc p hp 1 0).differentiableAt (by norm_num)
  have hx₄ : DifferentiableAt ℝ x₄ p := (hc p hp 1 1).differentiableAt (by norm_num)
  have hr (i : S) : DifferentiableAt ℝ (first ρ i) p :=
    (first_contDiffAt hρ i).differentiableAt (by norm_num)
  have hev : (fun y => (q y).det) =ᶠ[𝓝 p] fun y => x₁ y*x₄ y-x₂ y*x₃ y := by
    filter_upwards [ho.mem_nhds hp] with y _ using Matrix.det_fin_two (q y)
  have hDt : DifferentiableAt ℝ (fun y => (q y).det) p :=
    ((hx₁.mul hx₄).sub (hx₂.mul hx₃)).congr_of_eventuallyEq hev
  have hD : DifferentiableAt ℝ D p := (hDt.hasFDerivAt.sqrt (hd p hp).ne').differentiableAt
  have hDnz : D p ≠ 0 := (Real.sqrt_pos.mpr (hd p hp)).ne'
  have hInv : DifferentiableAt ℝ (fun y => (D y)⁻¹) p :=
    ((hasDerivAt_inv hDnz).comp_hasFDerivAt p hD.hasFDerivAt).differentiableAt
  have hw₀ : DifferentiableAt ℝ ω₀ p := by
    rw [show ω₀ = (x₂ * first ρ 0 - x₁ * first ρ 1) * fun y => (D y)⁻¹ by
      funext y
      exact div_eq_mul_inv _ _]
    exact ((hx₂.mul (hr 0)).sub (hx₁.mul (hr 1))).mul hInv
  have hw₁ : DifferentiableAt ℝ ω₁ p := by
    rw [show ω₁ = (x₄ * first ρ 0 - x₃ * first ρ 1) * fun y => (D y)⁻¹ by
      funext y
      exact div_eq_mul_inv _ _]
    exact ((hx₄.mul (hr 0)).sub (hx₃.mul (hr 1))).mul hInv
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S' := ContinuousLinearMap.snd ℝ ℝ ℝ
  have heq : conjugacyForm q ρ = fun y => ω₀ y • F + ω₁ y • S' := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    simp [conjugacyForm,covector_apply,meridionalHodge,ω₀,ω₁,first,TruthMines.Core.Geometry.Lorentzian.Ernst.directional,
          TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.planarBasis,
          TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives.E,
      x₁,x₂,x₃,x₄,D,F,S']
  rw [heq]
  exact (hw₀.smul_const F).add (hw₁.smul_const S')


/-- The base radius identifies the genuine Killing orbit Gram, not an
independent scalar supplied to the field equations. -/
theorem native_killing_area_eq {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ,V) ∞ X] (g : PseudoRiemannianMetric 𝓘(ℝ,V) X)
    (c : OpenPartialHomeomorph X V) {p : X} (hp : p ∈ c.source) (q G : Plane → BMat)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative q G) :
    radius G (proj (c p)) = killingAreaRadius g p
      (coordinateField c (.inr 0) p) (coordinateField c (.inr 1) p) := by
  have he (i j : S) :
      g.form p (coordinateField c (.inr i) p) (coordinateField c (.inr j) p) = G (proj (c p)) i j := by
    have hh := congrArg (fun A : Matrix F F ℝ => A (.inr i) (.inr j)) hrep.self_of_nhds
    change g.form (c.symm (c p)) (coordinateField c (.inr i) (c.symm (c p)))
      (coordinateField c (.inr j) (c.symm (c p))) = _ at hh
    rwa [c.left_inv hp] at hh
  have hGram : G (proj (c p)) = killingGram g p (coordinateField c (.inr 0) p) (coordinateField c (.inr 1) p) := by
    ext i j
    fin_cases i <;> fin_cases j <;> exact (he _ _).symm
  exact congrArg (fun A : BMat => √(-A.det)) hGram

/-- Fix the two cyclic coordinates and vary only the orbit-plane coordinates. -/
def sample (a b : ℝ) (y : Plane) : V := chartProduct.symm (y,(a,b))

private theorem proj_sample (a b : ℝ) (y : Plane) : proj (sample a b y) = y := by
  change (chartProduct (chartProduct.symm (y,(a,b)))).1 = y
  rw [chartProduct.apply_symm_apply]


/-- In a supplied circular vacuum chart, a convex regular orbit patch has
a genuine local Weyl conjugate. Vacuum supplies harmonicity; no potential
or stationary Weyl coordinates are assumed. Global orbit charts and the
absence of critical points are outside this statement. -/
theorem vacuum_circle_chart_has_weyl_conjugate {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ,V) ∞ X] (g : PseudoRiemannianMetric 𝓘(ℝ,V) X)
    (D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : X → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (c : OpenPartialHomeomorph X V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ X)
    (q G : Plane → BMat) {U : Set Plane} (ho : IsOpen U) (hconv : Convex ℝ U) (t φ : ℝ)
    (hqs : ∀ y ∈ U, q y 0 1 = q y 1 0)
    (hGs : ∀ y ∈ U, ∀ i j : S, G y i j = G y j i)
    (hqd : ∀ y ∈ U, 0 < (q y).det) (hGd : ∀ y ∈ U, (G y).det < 0)
    (hqc : ∀ y ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun z => q z i j) y)
    (hGc : ∀ y ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun z => G z i j) y)
    (hY : ∀ y ∈ U, sample t φ y ∈ c.target)
    (hrep : ∀ y ∈ U, blockMetric g c =ᶠ[𝓝 (sample t φ y)] blockRepresentative q G)
    (hVac : ∀ y ∈ U, ricciTensor D (hreg) ht
      (c.symm (sample t φ y)) = 0) :
    ∃ z : Plane → ℝ, ∀ y ∈ U, HasFDerivAt z (conjugacyForm q (radius G) y) y := by
  have hρ (y) (hy : y ∈ U) : ContDiffAt ℝ 2 (radius G) y :=
    radius_contDiffAt ho hy (fun p hp => hGs p hp 0 1) (hGd y hy) (hGc y hy)
  have hdiff : DifferentiableOn ℝ (conjugacyForm q (radius G)) U := by
    intro y hy
    exact (conjugacy_diffAt q (radius G) ho hqd hqc hy (hρ y hy)).differentiableWithinAt
  have hh (y) (hy : y ∈ U) : densityLaplacian q (radius G) y = 0 := by
    let x := c.symm (sample t φ y)
    have hx : x ∈ c.source := c.map_target (hY y hy)
    have hright : c x = sample t φ y := c.right_inv (hY y hy)
    have hyx : proj (c x) = y := hright ▸ proj_sample t φ y
    have hRep : blockMetric g c =ᶠ[𝓝 (c x)] blockRepresentative q G := by
      rw [hright]
      exact hrep y hy
    have hVac' := hVac y hy
    have hA := intrinsic_vacuum_area_covariant_harmonic g D hg ht hreg c hc hx q G ho
      (hyx ▸ hy) hqs hGs hqd hGd hqc hGc hRep hVac'
    dsimp only at hA
    rw [hyx,covariant_laplace_eq_density q (radius G) ho hqs hqd hqc hy (hρ y hy)] at hA
    exact hA
  have hC := closure_of_harmonic q (radius G) ho hqs hqd hdiff hh
  exact hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric ho hdiff
    (fun p hp u v => bilinear_symmetric_of_cross _ (hC p hp) u v)


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section

open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open scoped Topology ContDiff Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]

private theorem sample_smooth (a b : ℝ) : ContDiff ℝ ∞ (sample a b) :=
  chartProduct.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)

private theorem actual_gram_smooth (g : PseudoRiemannianMetric 𝓘(ℝ,V) X)
    (c : OpenPartialHomeomorph X V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ X)
    {x : V} (hx : x ∈ c.target) (i j : F) :
    ContDiffAt ℝ ∞ (fun y => blockMetric g c y i j) x := by
  let p := c.symm x
  have hp : p ∈ c.source := c.map_target hx
  have hpair : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (g.pairField (coordinateField c i) (coordinateField c j)) p := by
    have hsec : ContMDiffAt 𝓘(ℝ,V) ((𝓘(ℝ,V)).prod 𝓘(ℝ,ℝ)) ∞
        (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial X ℝ) q
          (g.form q (coordinateField c i q) (coordinateField c j q))) p :=
      (g.smooth_form p).clm_bundle_apply₂ (AtlasChart.field_smooth c hc _ hp) (AtlasChart.field_smooth c hc _ hp)
    exact (Bundle.contMDiffAt_section p).mp hsec
  exact (hpair.comp x (contMDiffAt_symm_of_mem_maximalAtlas hc hx)).contDiffAt

private theorem true_blocks_smooth_symmetric (g : PseudoRiemannianMetric 𝓘(ℝ,V) X) (c : OpenPartialHomeomorph X V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ X) (a b : ℝ) (q G : Plane → BMat)
    {y : Plane} (hy : sample a b y ∈ c.target)
    (hrep : blockMetric g c =ᶠ[𝓝 (sample a b y)] blockRepresentative q G) :
    (∀ i j : S, q y i j = q y j i) ∧ (∀ i j : S, G y i j = G y j i) ∧
    (∀ i j : S, ContDiffAt ℝ ∞ (fun z => q z i j) y) ∧
    (∀ i j : S, ContDiffAt ℝ ∞ (fun z => G z i j) y) := by
  have hpt := hrep.self_of_nhds
  have hv (i j : F) :
      blockMetric g c (sample a b y) i j =
        Matrix.fromBlocks (q y) 0 0 (G y) i j := by
    have hh := congrArg (fun A : Matrix F F ℝ => A i j) hpt
    simpa only [blockRepresentative, proj_sample] using hh
  have hsym (i j : F) : blockMetric g c (sample a b y) i j = blockMetric g c (sample a b y) j i :=
    g.symmetric _ _ _
  have hgerm (i j : F) :
      (fun z => blockMetric g c (sample a b z) i j) =ᶠ[𝓝 y]
        fun z => Matrix.fromBlocks (q z) 0 0 (G z) i j := by
    filter_upwards [hrep.comp_tendsto (sample_smooth a b).continuous.continuousAt] with z hz
    have hh := congrArg (fun A : Matrix F F ℝ => A i j) hz
    simpa only [Function.comp_apply,blockRepresentative,proj_sample] using hh
  have hcd (i j : F) : ContDiffAt ℝ ∞ (fun z => Matrix.fromBlocks (q z) 0 0 (G z) i j) y :=
    ((actual_gram_smooth g c hc hy i j).comp y (sample_smooth a b).contDiffAt).congr_of_eventuallyEq (hgerm i j).symm
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => hcd (.inl i) (.inl j),fun i j => hcd (.inr i) (.inr j)⟩
  · exact (hv (.inl i) (.inl j)).symm.trans ((hsym (.inl i) (.inl j)).trans (hv (.inl j) (.inl i)))
  · exact (hv (.inr i) (.inr j)).symm.trans ((hsym (.inr i) (.inr j)).trans (hv (.inr j) (.inr i)))


/-- Smooth local Weyl coordinates and smooth conformal orbit factor at a
noncritical point of a genuine circular vacuum chart. The cyclic fields
and the area function are identified on the actual chart slice. -/
theorem vacuum_circle_chart_has_local_weyl_coordinates {X : Type*}
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    (g : PseudoRiemannianMetric 𝓘(ℝ,V) X)
    (D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : X → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (c : OpenPartialHomeomorph X V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ X)
    (q G : Plane → BMat) {U : Set Plane} (ho : IsOpen U) (hconv : Convex ℝ U) (a b : ℝ)
    (hqd : ∀ y ∈ U, 0 < (q y).det) (hGd : ∀ y ∈ U, (G y).det < 0)
    (hY : ∀ y ∈ U, sample a b y ∈ c.target)
    (hrep : ∀ y ∈ U, blockMetric g c =ᶠ[𝓝 (sample a b y)] blockRepresentative q G)
    (hVac : ∀ y ∈ U, ricciTensor D hreg ht (c.symm (sample a b y)) = 0)
    {p : Plane} (hp : p ∈ U) (hmetric : ∀ y ∈ U, 0 < q y 0 0)
    (hgrad : (fderiv ℝ (radius G) p) (1,0) ≠ 0 ∨ (fderiv ℝ (radius G) p) (0,1) ≠ 0) :
    (∀ k : S, g.IsIntrinsicKillingOn (coordinateField c (.inr k)) ((c.symm ∘ sample a b) '' U)) ∧
    (∀ y ∈ U, let x := c.symm (sample a b y)
      radius G y = killingAreaRadius g x (coordinateField c (.inr 0) x) (coordinateField c (.inr 1) x)) ∧
    ∃ (z : Plane → ℝ) (e : OpenPartialHomeomorph Plane Plane), p ∈ e.source ∧
      (e : Plane → Plane) = (fun y => (radius G y,z y)) ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ z U ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (weylFactor q (radius G)) e.source ∧
      (∀ y ∈ U, HasFDerivAt z (conjugacyForm q (radius G) y) y) ∧
      ∀ y ∈ e.source, 0 < weylFactor q (radius G) y ∧ q y = weylFactor q (radius G) y •
        (Matrix.vecMulVec (fun k => first (radius G) k y) (fun k => first (radius G) k y) +
          Matrix.vecMulVec (fun k => first z k y) (fun k => first z k y)) := by
  have hB (y) (hy : y ∈ U) := true_blocks_smooth_symmetric g c hc a b q G (hY y hy) (hrep y hy)
  have hqs (y) (hy : y ∈ U) := (hB y hy).1 0 1
  have hGs (y) (hy : y ∈ U) := (hB y hy).2.1
  have hQc (y) (hy : y ∈ U) := (hB y hy).2.2.1
  have hGc (y) (hy : y ∈ U) := (hB y hy).2.2.2
  have hQ2 (y) (hy : y ∈ U) (i j : S) : ContDiffAt ℝ 2 (fun z => q z i j) y :=
    (hQc y hy i j).of_le (by simp)
  have hG2 (y) (hy : y ∈ U) (i j : S) : ContDiffAt ℝ 2 (fun z => G z i j) y :=
    (hGc y hy i j).of_le (by simp)
  let W := (c.symm ∘ sample a b) '' U
  have hReg : RegularBlocks q G U := ⟨ho,
    fun y hy => isUnit_iff_ne_zero.mpr (hqd y hy).ne',
    fun y hy => isUnit_iff_ne_zero.mpr (hGd y hy).ne,
    fun y hy i j => (hQc y hy i j).differentiableAt (by simp),
    fun y hy i j => (hGc y hy i j).differentiableAt (by simp)⟩
  have hSource : W ⊆ c.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_target (hY y hy)
  have hProj : ∀ x ∈ W, proj (c x) ∈ U := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [Function.comp_apply,c.right_inv (hY y hy),proj_sample] using hy
  have hSheet : ∀ x ∈ W, blockMetric g c =ᶠ[𝓝 (c x)] blockRepresentative q G := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [Function.comp_apply,c.right_inv (hY y hy)] using hrep y hy
  refine ⟨fun k => circular_coordinate_isKillingOn g D hg ht c hc hReg hSource hProj hSheet k,?_,?_⟩
  · intro y hy x
    have hx : x ∈ c.source := c.map_target (hY y hy)
    have hright : c x = sample a b y := c.right_inv (hY y hy)
    have hR := native_killing_area_eq g c hx q G (by simpa only [hright] using hrep y hy)
    rwa [hright,proj_sample] at hR
  obtain ⟨z,hz⟩ := vacuum_circle_chart_has_weyl_conjugate g D hg ht hreg c hc q G ho hconv a b
    hqs hGs hqd hGd hQ2 hG2 hY hrep hVac
  have hR (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ (radius G) y :=
    radius_contDiffAt ho hy (fun x hx => hGs x hx 0 1) (hGd y hy) (hGc y hy)
  have hZ (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ z y :=
    primitive_smooth q (radius G) z ho hy (conjugacy_smooth q (radius G) (hqd y hy) (hQc y hy) (hR y hy)) hz
  obtain ⟨e,he,heq,hU,heSmooth,hiSmooth,hFactor,hconf⟩ :=
    local_conformal_weyl_chart_of_conjugacy q (radius G) z ho hp hqs hqd hmetric hQc hR hz hgrad
  exact ⟨z,e,he,heq,hU,fun y hy => (hZ y hy).contDiffWithinAt,heSmooth,hiSmooth,hFactor,hz,hconf⟩


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
