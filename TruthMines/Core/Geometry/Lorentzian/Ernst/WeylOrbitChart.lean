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
# Smooth conjugate coordinates and the conformal orbit-plane metric

This is part of the local Weyl reduction for stationary-axisymmetric vacuum metrics.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open TruthMines.Core.Geometry.Lorentzian.Ernst

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux

noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative (OrbitPlane)

def covector (α : Fin 2 → ℝ) : OrbitPlane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (α 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (α 1)

theorem covector_apply (α : Fin 2 → ℝ) (v : OrbitPlane) :
    covector α v = α 0*v.1+α 1*v.2 := by simp [covector,mul_comm]

def conjugacyForm (q : OrbitPlane → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : OrbitPlane → ℝ) (p : OrbitPlane) : OrbitPlane →L[ℝ] ℝ :=
  covector (meridionalHodge (q p) ![(fderiv ℝ ρ p) (1,0),(fderiv ℝ ρ p) (0,1)])

theorem bilinear_symmetric_of_cross
    (B : OrbitPlane →L[ℝ] OrbitPlane →L[ℝ] ℝ) (h : B (1,0) (0,1) = B (0,1) (1,0))
    (x y : OrbitPlane) : B x y = B y x := by
  have dec (v : OrbitPlane) : v = v.1 • ((1,0) : OrbitPlane) + v.2 • ((0,1) : OrbitPlane) := by
    ext <;> simp
  have expand (u v : OrbitPlane) : B u v =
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
def densitizedGradient (q : OrbitPlane → Matrix (Fin 2) (Fin 2) ℝ) (ρ : OrbitPlane → ℝ)
    (p : OrbitPlane) : Fin 2 → ℝ :=
  fun i => √(q p).det * (((q p)⁻¹) *ᵥ ![(fderiv ℝ ρ p) (1,0),(fderiv ℝ ρ p) (0,1)]) i

/-- The scalar Laplace–Beltrami operator in volume divergence coordinates. -/
def densityLaplacian (q : OrbitPlane → Matrix (Fin 2) (Fin 2) ℝ) (ρ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  ((fderiv ℝ (fun x => densitizedGradient q ρ x 0) p) (1,0) +
    (fderiv ℝ (fun x => densitizedGradient q ρ x 1) p) (0,1)) / √(q p).det

theorem hodge_eq_flux (q : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 2 → ℝ)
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

theorem closure_of_harmonic (q : OrbitPlane → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : OrbitPlane → ℝ) {U : Set OrbitPlane} (hS : IsOpen U)
    (hs : ∀ x ∈ U, q x 0 1 = q x 1 0)
    (hd : ∀ x ∈ U, 0 < (q x).det)
    (hm : DifferentiableOn ℝ (conjugacyForm q ρ) U)
    (hh : ∀ x ∈ U, densityLaplacian q ρ x = 0) :
    ∀ p ∈ U, (fderiv ℝ (conjugacyForm q ρ) p) (1,0) (0,1) =
      (fderiv ℝ (conjugacyForm q ρ) p) (0,1) (1,0) := by
  intro p hp
  let A := conjugacyForm q ρ
  let X : OrbitPlane := (1,0)
  let Y : OrbitPlane := (0,1)
  have hA : DifferentiableAt ℝ A p := hm.differentiableAt (hS.mem_nhds hp)
  have ht (v : OrbitPlane) : HasFDerivAt (fun x => A x v)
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

private theorem linear_on_plane (L : OrbitPlane →L[ℝ] ℝ) (w : OrbitPlane) :
    L w = w.1*L (1,0)+w.2*L (0,1) := by
  have h : w = w.1 • ((1,0) : OrbitPlane) + w.2 • ((0,1) : OrbitPlane) := by
    apply Prod.ext <;> simp
  calc
    L w = L (w.1 • ((1,0) : OrbitPlane) + w.2 • ((0,1) : OrbitPlane)) := congrArg (fun v => L v) h
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

private theorem product_pairing_injective (L K : OrbitPlane →L[ℝ] ℝ)
    (h : L (1,0)*K (0,1)-L (0,1)*K (1,0) ≠ 0) :
    Function.Injective (L.prod K) := by
  have hker (w : OrbitPlane) (hw : (L.prod K) w = 0) : w = 0 := by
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
    (q : OrbitPlane → Matrix (Fin 2) (Fin 2) ℝ) (ρ : OrbitPlane → ℝ) (p : OrbitPlane)
    (hs : q p 0 1 = q p 1 0) (hd : 0 < (q p).det) (hA : 0 < q p 0 0)
    (hgrad : (fderiv ℝ ρ p) (1,0) ≠ 0 ∨ (fderiv ℝ ρ p) (0,1) ≠ 0) :
    ∃ B : OrbitPlane ≃L[ℝ] OrbitPlane, (B : OrbitPlane →L[ℝ] OrbitPlane) =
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
  let e₀ : OrbitPlane ≃L[ℝ] OrbitPlane :=
    (LinearEquiv.ofBijective B.toLinearMap ⟨hBinj,LinearMap.injective_iff_surjective.mp hBinj⟩).toContinuousLinearEquiv
  exact ⟨e₀,rfl⟩

/-- A genuine local coordinate chart at any noncritical point of the Weyl radius. -/
private theorem local_weyl_chart_of_conjugacy (q : OrbitPlane → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ z : OrbitPlane → ℝ) (p : OrbitPlane)
    (hs : q p 0 1 = q p 1 0) (hd : 0 < (q p).det) (hA : 0 < q p 0 0)
    (hρ : ContDiffAt ℝ ∞ ρ p) (hz : ContDiffAt ℝ ∞ z p)
    (hderz : HasFDerivAt z (conjugacyForm q ρ p) p)
    (hgrad : (fderiv ℝ ρ p) (1,0) ≠ 0 ∨ (fderiv ℝ ρ p) (0,1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph OrbitPlane OrbitPlane, p ∈ e.source ∧
      (e : OrbitPlane → OrbitPlane) = fun y => (ρ y,z y) := by
  obtain ⟨B,hB⟩ := weylDerivative_equiv q ρ p hs hd hA hgrad
  let W := fun y => (ρ y,z y)
  have hW : ContDiffAt ℝ ∞ W p := hρ.prodMk hz
  have hder : HasFDerivAt W (B : OrbitPlane →L[ℝ] OrbitPlane) p := by
    rw [hB]
    exact (hρ.differentiableAt (by simp)).hasFDerivAt.prodMk hderz
  have hstrict := hW.hasStrictFDerivAt' hder (by simp)
  exact ⟨hstrict.toOpenPartialHomeomorph W,hstrict.mem_toOpenPartialHomeomorph_source,rfl⟩

open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative (OrbitSlot OrbitMatrix planarBasis)

/-- The differential quadratic form appearing in the oriented Weyl Jacobian. -/
def weylNumerator (q : OrbitPlane → OrbitMatrix) (ρ : OrbitPlane → ℝ) (y : OrbitPlane) : ℝ :=
  q y 1 1 * (first ρ 0 y)^2 - 2*q y 0 1 * first ρ 0 y * first ρ 1 y + q y 0 0 * (first ρ 1 y)^2

/-- The conformal factor of the physical orbit metric in Weyl coordinates. -/
def weylFactor (q : OrbitPlane → OrbitMatrix) (ρ : OrbitPlane → ℝ) (y : OrbitPlane) : ℝ :=
  (q y).det / weylNumerator q ρ y

private theorem first_smooth {ρ : OrbitPlane → ℝ} {p : OrbitPlane} (hρ : ContDiffAt ℝ ∞ ρ p) (a : OrbitSlot) :
    ContDiffAt ℝ ∞ (first ρ a) p := by
  apply directional_contDiffAt
  simpa using hρ

private theorem determinant_smooth {q : OrbitPlane → OrbitMatrix} {p : OrbitPlane}
    (hc : ∀ i j : OrbitSlot, ContDiffAt ℝ ∞ (fun y => q y i j) p) :
    ContDiffAt ℝ ∞ (fun y => (q y).det) p := by
  simp_rw [Matrix.det_fin_two]
  exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))

theorem conjugacy_smooth (q : OrbitPlane → OrbitMatrix) (ρ : OrbitPlane → ℝ) {p : OrbitPlane}
    (hd : 0 < (q p).det) (hc : ∀ i j : OrbitSlot, ContDiffAt ℝ ∞ (fun y => q y i j) p)
    (hρ : ContDiffAt ℝ ∞ ρ p) :
    ContDiffAt ℝ ∞ (conjugacyForm q ρ) p := by
  let A (y : OrbitPlane) := q y 0 0
  let B (y : OrbitPlane) := q y 0 1
  let C (y : OrbitPlane) := q y 1 0
  let D (y : OrbitPlane) := q y 1 1
  let R (y : OrbitPlane) := √(q y).det
  let w₀ (y : OrbitPlane) := (B y * first ρ 0 y - A y * first ρ 1 y) / R y
  let w₁ (y : OrbitPlane) := (D y * first ρ 0 y - C y * first ρ 1 y) / R y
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
    simp [conjugacyForm,covector_apply,meridionalHodge,w₀,w₁,A,B,C,D,R,lx,ly,first,directional,planarBasis]
  rw [heq]
  exact (h₀.smul_const lx).add (h₁.smul_const ly)

theorem primitive_smooth (q : OrbitPlane → OrbitMatrix) (ρ z : OrbitPlane → ℝ)
    {U : Set OrbitPlane} (ho : IsOpen U) {p : OrbitPlane} (hp : p ∈ U)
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

private theorem weylFactor_smooth {q : OrbitPlane → OrbitMatrix} {ρ : OrbitPlane → ℝ} {p : OrbitPlane}
    (hc : ∀ i j : OrbitSlot, ContDiffAt ℝ ∞ (fun y => q y i j) p) (hρ : ContDiffAt ℝ ∞ ρ p)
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
theorem local_conformal_weyl_chart_of_conjugacy (q : OrbitPlane → OrbitMatrix)
    (ρ z : OrbitPlane → ℝ) {U : Set OrbitPlane} (ho : IsOpen U) {p : OrbitPlane} (hp : p ∈ U)
    (hs : ∀ y ∈ U, q y 0 1 = q y 1 0) (hd : ∀ y ∈ U, 0 < (q y).det)
    (hA : ∀ y ∈ U, 0 < q y 0 0)
    (hc : ∀ y ∈ U, ∀ i j : OrbitSlot, ContDiffAt ℝ ∞ (fun x => q x i j) y)
    (hr : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y)
    (hz : ∀ y ∈ U, HasFDerivAt z (conjugacyForm q ρ y) y)
    (hgrad : (fderiv ℝ ρ p) (1,0) ≠ 0 ∨ (fderiv ℝ ρ p) (0,1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph OrbitPlane OrbitPlane, p ∈ e.source ∧
      (e : OrbitPlane → OrbitPlane) = (fun y => (ρ y,z y)) ∧ e.source ⊆ U ∧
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
  have heq' : (e' : OrbitPlane → OrbitPlane) = (fun y => (ρ y,z y)) := heq
  have hSub : e'.source ⊆ U := by
    intro y hy
    rw [heS] at hy
    exact (hW hy.2).1
  have hNon (y : OrbitPlane) (hy : y ∈ e'.source) :
      (fderiv ℝ ρ y) (1,0) ≠ 0 ∨ (fderiv ℝ ρ y) (0,1) ≠ 0 := by
    rw [heS] at hy
    exact (hW hy.2).2
  have hfAt (y : OrbitPlane) (hy : y ∈ e'.source) : ContDiffAt ℝ ∞ e' y := by
    rw [heq']
    exact (hr y (hSub hy)).prodMk (hZ y (hSub hy))
  have hiAt (x : OrbitPlane) (hx : x ∈ e'.target) : ContDiffAt ℝ ∞ e'.symm x := by
    let y := e'.symm x
    have hy : y ∈ e'.source := e'.map_target hx
    have hyU := hSub hy
    obtain ⟨B,hB⟩ := weylDerivative_equiv q ρ y (hs y hyU) (hd y hyU) (hA y hyU) (hNon y hy)
    have hder : HasFDerivAt e' (B : OrbitPlane →L[ℝ] OrbitPlane) y := by
      rw [hB,heq']
      exact ((hr y hyU).differentiableAt (by simp)).hasFDerivAt.prodMk (hz y hyU)
    exact e'.contDiffAt_symm hx hder (hfAt y hy)
  have hNum (y : OrbitPlane) (hy : y ∈ e'.source) : 0 < weylNumerator q ρ y := by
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
    fin_cases a <;> simp [conjugacyForm,covector_apply,meridionalHodge,first,directional,planarBasis,α]
  have hq := conformal_gram_from_hodge (q y) α (hs y hyU) (hd y hyU) (hNum y hy)
  rw [hh] at hq
  exact hq



end
end TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux
