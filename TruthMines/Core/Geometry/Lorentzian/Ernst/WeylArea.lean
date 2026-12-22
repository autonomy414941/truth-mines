module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
public import TruthMines.Core.Geometry.Lorentzian.Ernst.MazurDivergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vacuum harmonicity of the Killing Gram area radius

This is part of the local Weyl reduction for stationary-axisymmetric vacuum metrics.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Matrix Set Filter
open scoped BigOperators Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section

def cof2 (a b c : ℝ) : BMat := !![c,-b;-b,a]

theorem sym2_inverse (a b c : ℝ) :
    (sym2 a b c)⁻¹ = (a*c-b^2)⁻¹ • cof2 a b c := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two]
  simp [cof2,sym2,Matrix.det_fin_two,pow_two]

private theorem trace_first_of_sym2 (a b c α β γ : ℝ) :
    ((sym2 a b c)⁻¹ * sym2 α β γ).trace = (α*c + a*γ - 2*b*β)/(a*c-b^2) := by
  rw [sym2_inverse]
  simp [Matrix.trace,Fin.sum_univ_two,sym2,cof2,div_eq_mul_inv]
  ring

private theorem trace_mix_of_sym2 (a b c α β γ A B C d e f : ℝ) (hd : a*c-b^2 ≠ 0) :
    ((sym2 a b c)⁻¹ * sym2 d e f).trace -
      ((sym2 a b c)⁻¹ * sym2 α β γ * (sym2 a b c)⁻¹ * sym2 A B C).trace =
      (d*c+a*f-2*b*e+α*C+A*γ-2*β*B)/(a*c-b^2) -
        (α*c+a*γ-2*b*β)*(A*c+a*C-2*b*B)/(a*c-b^2)^2 := by
  rw [sym2_inverse]
  simp [Matrix.trace,Fin.sum_univ_two,sym2,cof2]
  field_simp [hd]
  ring

private theorem trace_covHess (iq ig : BMat) (dq dG : S → BMat) (ddG : S → S → BMat) (a b : S) :
    (ig * covHess iq dq dG ddG a b).trace =
      (ig * ddG a b).trace - ∑ c, baseΓ iq dq c a b * (ig*dG c).trace := by
  unfold covHess
  rw [Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_sum,Matrix.trace_sum]
  simp [Matrix.trace_smul]

def scalarCovariantLaplace (iq : BMat) (dq : S → BMat) (dr : S → ℝ) (ddr : S → S → ℝ) : ℝ :=
  ∑ a, ∑ b, iq a b * (ddr a b - ∑ c, baseΓ iq dq c a b * dr c)

/-- Once the area density's squared identity is differentiated twice, the
Killing Ricci trace is minus its true covariant scalar Laplacian divided by
the density. This is the exact algebra at any nonzero area density. -/
private theorem density_jet_trace (iq : BMat) (dq : S → BMat)
    (a b c ρ : ℝ) (ρnz : ρ ≠ 0)
    (dA dB dC dr : S → ℝ) (ddA ddB ddC ddr : S → S → ℝ)
    (h0 : a*c-b^2 = -ρ^2)
    (h1 : ∀ k, dA k*c+a*dC k-2*b*dB k = -2*ρ*dr k)
    (h2 : ∀ k l, ddA k l*c+a*ddC k l-2*b*ddB k l+
      dA k*dC l+dA l*dC k-2*dB k*dB l = -2*(dr k*dr l+ρ*ddr k l)) :
    traceFormula iq (sym2 a b c)⁻¹ dq (fun m => sym2 (dA m) (dB m) (dC m))
        (fun k l => sym2 (ddA k l) (ddB k l) (ddC k l)) =
      -(scalarCovariantLaplace iq dq dr ddr)/ρ := by
  let J := (sym2 a b c)⁻¹
  let P := fun m => sym2 (dA m) (dB m) (dC m)
  let T := fun k l => sym2 (ddA k l) (ddB k l) (ddC k l)
  have hd : a*c-b^2 ≠ 0 := by rw [h0]; exact neg_ne_zero.mpr (pow_ne_zero _ ρnz)
  have ht (k) : (J * P k).trace = 2*dr k/ρ := by
    dsimp [J,P]
    rw [trace_first_of_sym2,h1 k,h0]
    field_simp [ρnz]
  have hm (k l) : (J * T k l).trace - (J*P k*J*P l).trace =
      2*(ddr k l/ρ-dr k*dr l/ρ^2) := by
    dsimp [J,P,T]
    rw [trace_mix_of_sym2 _ _ _ _ _ _ _ _ _ _ _ _ hd,h2 k l,h1 k,h1 l,h0]
    field_simp [ρnz]
    ring
  change traceFormula iq J dq P T = _
  unfold traceFormula scalarCovariantLaplace
  conv_rhs =>
    rw [div_eq_mul_inv]
    simp only [← Finset.sum_neg_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [trace_covHess]
  have he : (∑ s, baseΓ iq dq s k l * (J * P s).trace) =
      (2/ρ)*(∑ s, baseΓ iq dq s k l * dr s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ht]
    ring
  have hl :
    -((J * T k l).trace - ∑ s, baseΓ iq dq s k l * (J * P s).trace)/2 -
        (J*P k).trace * (J*P l).trace/4 + (J*P k*J*P l).trace/2 =
    -((J * T k l).trace-(J*P k*J*P l).trace)/2 +
      (∑ s, baseΓ iq dq s k l * (J * P s).trace)/2 - (J*P k).trace * (J*P l).trace/4 := by ring
  rw [hl,hm,he]
  simp_rw [ht]
  field_simp [ρnz]
  ring

def raisedFluxNumerator (a b c : ℝ) (dρ : S → ℝ) : S → ℝ :=
  ![c*dρ 0-b*dρ 1,a*dρ 1-b*dρ 0]

def determinantFirst (a b c : ℝ) (dA dB dC : S → ℝ) (k : S) : ℝ :=
  dA k*c+a*dC k-2*b*dB k

def raisedFluxNumeratorDivergence (a b c : ℝ)
    (dA dB dC dρ : S → ℝ) (ddρ : S → S → ℝ) : ℝ :=
  dC 0*dρ 0+c*ddρ 0 0-dB 0*dρ 1-b*ddρ 0 1+
    (dA 1*dρ 1+a*ddρ 1 1-dB 1*dρ 0-b*ddρ 1 0)

/-- In dimension two, the divergence of the density-weighted raised
differential divided by the density is the contraction of the covariant
Hessian. Here both sides are written out in the same metric first jets. -/
theorem laplace_divergence_jet (a b c : ℝ) (hdet : a*c-b^2 ≠ 0)
    (dA dB dC dρ : S → ℝ) (ddρ : S → S → ℝ) :
    let det := a*c-b^2
    scalarCovariantLaplace (sym2 a b c)⁻¹ (fun k => sym2 (dA k) (dB k) (dC k)) dρ ddρ =
      raisedFluxNumeratorDivergence a b c dA dB dC dρ ddρ/det -
        ((raisedFluxNumerator a b c dρ 0)*determinantFirst a b c dA dB dC 0 +
         (raisedFluxNumerator a b c dρ 1)*determinantFirst a b c dA dB dC 1)/(2*det^2) := by
  dsimp only
  rw [sym2_inverse]
  simp [scalarCovariantLaplace,baseΓ,blockSymbol,raisedFluxNumerator,raisedFluxNumeratorDivergence,
    determinantFirst,sym2,cof2,Fin.sum_univ_two]
  field_simp [hdet]
  ring



end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open Filter Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative (Plane S BMat)

noncomputable section

abbrev E : S → Plane := TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.planarBasis

abbrev first (f : Plane → ℝ) (a : S) (p : Plane) : ℝ :=
  TruthMines.Core.Geometry.Lorentzian.Ernst.directional (E a) f p

def second (f : Plane → ℝ) (a b : S) (p : Plane) : ℝ :=
  first (first f b) a p

theorem first_contDiffAt {f : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ 2 f p) (a : S) :
    ContDiffAt ℝ 1 (first f a) p := by
  let ev : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (E a)
  exact ev.contDiff.contDiffAt.comp p (hf.fderiv_right (m := 1) (by norm_num))

theorem first_eq {f g : Plane → ℝ} {p : Plane} (h : f =ᶠ[𝓝 p] g) (a : S) :
    first f a p = first g a p := congrArg (fun F : Plane →L[ℝ] ℝ => F (E a)) h.fderiv_eq

theorem first_mul {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a : S) :
    first (fun y => f y*g y) a p = first f a p*g p + f p*first g a p := by
  unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm,add_comm]

theorem first_sub {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a : S) :
    first (fun y => f y-g y) a p = first f a p-first g a p := by
  unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
  rw [fderiv_fun_sub hf hg]
  rfl

theorem first_add {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a : S) :
    first (fun y => f y+g y) a p = first f a p+first g a p := by
  unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
  rw [fderiv_fun_add hf hg]
  rfl

theorem first_const_mul {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (c : ℝ) (a : S) :
    first (fun y => c*f y) a p = c*first f a p := by
  unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  rfl

private theorem first_neg (f : Plane → ℝ) (p : Plane) (a : S) :
    first (fun y => -f y) a p = -first f a p := by
  unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
  rw [fderiv_fun_neg]
  rfl

def radius (G : Plane → BMat) (p : Plane) : ℝ := √(-(G p).det)

private def W (G : Plane → BMat) (p : Plane) : ℝ :=
  G p 0 0 * G p 1 1 - G p 0 1 * G p 0 1

private theorem determinant_eq (G : Plane → BMat) (p : Plane) (hs : G p 0 1 = G p 1 0) :
    (G p).det = W G p := by
  rw [Matrix.det_fin_two]
  simp [W,hs]

private theorem square_relation (G : Plane → BMat) (p : Plane)
    (hs : G p 0 1 = G p 1 0) (hd : (G p).det < 0) :
    W G p = -(radius G p * radius G p) := by
  rw [← determinant_eq G p hs,radius,← pow_two,Real.sq_sqrt (neg_nonneg.mpr hd.le),neg_neg]

theorem radius_contDiffAt {n : ℕ∞ω} {G : Plane → BMat} {U : Set Plane} (ho : IsOpen U) {p : Plane} (hp : p ∈ U)
    (hs : ∀ y ∈ U, G y 0 1 = G y 1 0) (hd : (G p).det < 0)
    (hc : ∀ i j : S, ContDiffAt ℝ n (fun y => G y i j) p) :
    ContDiffAt ℝ n (radius G) p := by
  have hw : ContDiffAt ℝ n (W G) p :=
    ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 0 1))
  have hneg : ContDiffAt ℝ n (fun y => -(G y).det) p := by
    refine hw.neg.congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hp] with y hy
    rw [determinant_eq G y (hs y hy)]
  exact hneg.sqrt (neg_ne_zero.mpr hd.ne)

private theorem first_relation {G : Plane → BMat} {U : Set Plane} (ho : IsOpen U)
    (hs : ∀ y ∈ U, G y 0 1 = G y 1 0) (hd : ∀ y ∈ U, (G y).det < 0)
    (hc : ∀ y ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun z => G z i j) y)
    {p : Plane} (hp : p ∈ U) (k : S) :
    first (fun y => G y 0 0) k p * G p 1 1 + G p 0 0 * first (fun y => G y 1 1) k p -
       2*G p 0 1*first (fun y => G y 0 1) k p = -2*radius G p*first (radius G) k p := by
  let a := fun y => G y 0 0
  let b := fun y => G y 0 1
  let c := fun y => G y 1 1
  let r := radius G
  have ha : DifferentiableAt ℝ a p := (hc p hp 0 0).differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ b p := (hc p hp 0 1).differentiableAt (by norm_num)
  have hh : DifferentiableAt ℝ c p := (hc p hp 1 1).differentiableAt (by norm_num)
  have hr : DifferentiableAt ℝ r p := (radius_contDiffAt ho hp hs (hd p hp) (hc p hp)).differentiableAt (by norm_num)
  have eq : (fun y => a y*c y-b y*b y) =ᶠ[𝓝 p] fun y => -(r y*r y) := by
    filter_upwards [ho.mem_nhds hp] with y hy using square_relation G y (hs y hy) (hd y hy)
  have he := first_eq eq k
  rw [first_sub (f := fun y => a y*c y) (g := fun y => b y*b y) (ha.mul hh) (hb.mul hb),
    first_neg (fun y => r y*r y),first_mul ha hh,first_mul hb hb,first_mul hr hr] at he
  change first a k p*c p + a p*first c k p - 2*b p*first b k p = -2*r p*first r k p
  linarith only [he]

theorem mixed_relation {G : Plane → BMat} {U : Set Plane} (ho : IsOpen U)
    (hs : ∀ y ∈ U, G y 0 1 = G y 1 0) (hd : ∀ y ∈ U, (G y).det < 0)
    (hc : ∀ y ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun z => G z i j) y)
    {p : Plane} (hp : p ∈ U) (k l : S) :
    second (fun y => G y 0 0) k l p * G p 1 1 + G p 0 0 * second (fun y => G y 1 1) k l p -
      2*G p 0 1*second (fun y => G y 0 1) k l p +
      first (fun y => G y 0 0) k p * first (fun y => G y 1 1) l p +
      first (fun y => G y 0 0) l p * first (fun y => G y 1 1) k p -
      2*first (fun y => G y 0 1) k p * first (fun y => G y 0 1) l p =
      -2*(first (radius G) k p*first (radius G) l p + radius G p*second (radius G) k l p) := by
  let a := fun y => G y 0 0
  let b := fun y => G y 0 1
  let c := fun y => G y 1 1
  let r := radius G
  have ha : DifferentiableAt ℝ a p := (hc p hp 0 0).differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ b p := (hc p hp 0 1).differentiableAt (by norm_num)
  have hh : DifferentiableAt ℝ c p := (hc p hp 1 1).differentiableAt (by norm_num)
  have hrC := radius_contDiffAt ho hp hs (hd p hp) (hc p hp)
  have hr : DifferentiableAt ℝ r p := hrC.differentiableAt (by norm_num)
  have ha' : DifferentiableAt ℝ (first a l) p := (first_contDiffAt (hc p hp 0 0) l).differentiableAt (by norm_num)
  have hb' : DifferentiableAt ℝ (first b l) p := (first_contDiffAt (hc p hp 0 1) l).differentiableAt (by norm_num)
  have hc' : DifferentiableAt ℝ (first c l) p := (first_contDiffAt (hc p hp 1 1) l).differentiableAt (by norm_num)
  have hr' : DifferentiableAt ℝ (first r l) p := (first_contDiffAt hrC l).differentiableAt (by norm_num)
  have eq : (fun y => first a l y*c y+a y*first c l y-(2:ℝ)*(b y*first b l y)) =ᶠ[𝓝 p]
      fun y => (-2:ℝ)*(r y*first r l y) := by
    filter_upwards [ho.mem_nhds hp] with y hy
    have hl := first_relation ho hs hd hc hy l
    change first a l y*c y+a y*first c l y-2*b y*first b l y = -2*r y*first r l y at hl
    linear_combination hl
  have hd2 := first_eq eq k
  rw [first_sub (f := fun y => first a l y*c y+a y*first c l y)
      (g := fun y => (2:ℝ)*(b y*first b l y)) ((ha'.mul hh).add (ha.mul hc')) ((hb.mul hb').const_mul 2),
    first_add (f := fun y => first a l y*c y) (g := fun y => a y*first c l y)
      (ha'.mul hh) (ha.mul hc'),
    first_mul ha' hh,first_mul ha hc',
    first_const_mul (f := fun y => b y*first b l y) (hb.mul hb'),first_mul hb hb',
    first_const_mul (f := fun y => r y*first r l y) (hr.mul hr'),first_mul hr hr'] at hd2
  change first (first a l) k p * c p + a p*first (first c l) k p -
      2*b p*first (first b l) k p + first a k p*first c l p + first a l p*first c k p -
      2*first b k p*first b l p = -2*(first r k p*first r l p + r p*first (first r l) k p)
  linear_combination hd2


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives

theorem repr_sym2 (A : BMat) (h : A 0 1 = A 1 0) :
    sym2 (A 0 0) (A 0 1) (A 1 1) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2,h]

private theorem repr_sym_pair (P : S → BMat) (h : ∀ a, P a 0 1 = P a 1 0) :
    ![sym2 (P 0 0 0) (P 0 0 1) (P 0 1 1),sym2 (P 1 0 0) (P 1 0 1) (P 1 1 1)] = P := by
  funext a
  fin_cases a
  · exact repr_sym2 (P 0) (h 0)
  · exact repr_sym2 (P 1) (h 1)

private theorem sym_inv_offdiag (A : BMat) (h : A 0 1 = A 1 0) :
    A⁻¹ 0 1 = A⁻¹ 1 0 := by
  rw [← repr_sym2 A h,sym2_inverse]
  simp [cof2]

private theorem generic_trace_reduction (iq ig : BMat) (dq dG : S → BMat) (ddG : S → S → BMat)
    (hq : iq 0 1 = iq 1 0) (hg : ig 0 1 = ig 1 0)
    (hq' : ∀ a, dq a 0 1 = dq a 1 0) (hg' : ∀ a, dG a 0 1 = dG a 1 0) :
    (ig * Matrix.of (ricCyclic iq ig dq dG ddG)).trace = traceFormula iq ig dq dG ddG := by
  have ht := cyclic_trace_reduction_sym (iq 0 0) (iq 0 1) (iq 1 1) (ig 0 0) (ig 0 1) (ig 1 1)
    (dq 0 0 0) (dq 0 0 1) (dq 0 1 1) (dq 1 0 0) (dq 1 0 1) (dq 1 1 1)
    (dG 0 0 0) (dG 0 0 1) (dG 0 1 1) (dG 1 0 0) (dG 1 0 1) (dG 1 1 1) ddG
  dsimp only at ht
  rw [repr_sym2 iq hq,repr_sym2 ig hg,repr_sym_pair dq hq',repr_sym_pair dG hg'] at ht
  exact ht

theorem firstBlock_offdiag {q : Plane → BMat} {U : Set Plane}
    (ho : IsOpen U) {p : Plane} (hp : p ∈ U) (hs : ∀ y ∈ U, q y 0 1 = q y 1 0) (a : S) :
    firstBlock q p a 0 1 = firstBlock q p a 1 0 := by
  have he : (fun y => q y 0 1) =ᶠ[𝓝 p] fun y => q y 1 0 := by
    filter_upwards [ho.mem_nhds hp] with y hy using hs y hy
  change fderiv ℝ (fun y => q y 0 1) p (planarBasis a) = _
  rw [he.fderiv_eq]
  rfl

private theorem trace_native_area_formula {q G : Plane → BMat} {U : Set Plane} (ho : IsOpen U)
    (hGsym : ∀ y ∈ U, ∀ i j : S, G y i j = G y j i)
    (hGdet : ∀ y ∈ U, (G y).det < 0)
    (hGcd : ∀ y ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun z => G z i j) y)
    {p : Plane} (hp : p ∈ U) :
    traceFormula (q p)⁻¹ (G p)⁻¹ (firstBlock q p) (firstBlock G p) (secondBlock G p) =
      -(scalarCovariantLaplace (q p)⁻¹ (firstBlock q p)
        (fun k => first (radius G) k p) (fun k l => second (radius G) k l p))/(radius G p) := by
  have hR : radius G p ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr (hGdet p hp))).ne'
  have h0 := square_relation G p (hGsym p hp 0 1) (hGdet p hp)
  change G p 0 0 * G p 1 1 - G p 0 1 * G p 0 1 = -(radius G p * radius G p) at h0
  have hd1 := first_relation ho (fun y hy => hGsym y hy 0 1) hGdet hGcd hp
  have hd2 := mixed_relation ho (fun y hy => hGsym y hy 0 1) hGdet hGcd hp
  have hT := density_jet_trace (q p)⁻¹ (firstBlock q p) (G p 0 0) (G p 0 1) (G p 1 1) (radius G p)
    hR (fun a => first (fun y => G y 0 0) a p) (fun a => first (fun y => G y 0 1) a p)
    (fun a => first (fun y => G y 1 1) a p) (fun a => first (radius G) a p)
    (fun a b => second (fun y => G y 0 0) a b p) (fun a b => second (fun y => G y 0 1) a b p)
    (fun a b => second (fun y => G y 1 1) a b p) (fun a b => second (radius G) a b p)
    (by simpa only [pow_two] using h0) hd1 hd2
  have hGcd' (y) (hy : y ∈ U) (i j : S) : DifferentiableAt ℝ (fun z => G z i j) y :=
    (hGcd y hy i j).differentiableAt (by norm_num)
  have eP : (fun m => sym2 (first (fun y => G y 0 0) m p) (first (fun y => G y 0 1) m p)
      (first (fun y => G y 1 1) m p)) = firstBlock G p := by
    funext m
    exact repr_sym2 (firstBlock G p m) (firstBlock_offdiag ho hp (fun y hy => hGsym y hy 0 1) m)
  have eS (a b : S) : secondBlock G p a b 0 1 = secondBlock G p a b 1 0 := by
    have ex : (fun z => firstBlock G z b 0 1) =ᶠ[𝓝 p] fun z => firstBlock G z b 1 0 := by
      filter_upwards [ho.mem_nhds hp] with z hz
      exact firstBlock_offdiag ho hz (fun y hy => hGsym y hy 0 1) b
    change fderiv ℝ (fun z => firstBlock G z b 0 1) p (planarBasis a) = _
    rw [ex.fderiv_eq]
    rfl
  have eT : (fun a b => sym2 (second (fun y => G y 0 0) a b p) (second (fun y => G y 0 1) a b p)
      (second (fun y => G y 1 1) a b p)) = secondBlock G p := by
    funext a b
    exact repr_sym2 (secondBlock G p a b) (eS a b)
  rw [repr_sym2 (G p) (hGsym p hp 0 1),eP,eT] at hT
  exact hT

open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open scoped Manifold ContDiff Topology

/-- Before choosing Weyl coordinates, the square root of the negative
Killing Gram determinant is harmonic for the orbit metric in a regular
locally circular vacuum chart. This is the covariant-Hessian presentation
of the scalar Laplace–Beltrami operator. -/
theorem intrinsic_vacuum_area_covariant_harmonic {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ,V) ∞ X]
    (g : PseudoRiemannianMetric 𝓘(ℝ,V) X)
    (D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : X → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (c : OpenPartialHomeomorph X V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ X)
    {p : X} (hp : p ∈ c.source) (q G : Plane → BMat) {U : Set Plane} (ho : IsOpen U) (hx : proj (c p) ∈ U)
    (hqs : ∀ y ∈ U, q y 0 1 = q y 1 0)
    (hGs : ∀ y ∈ U, ∀ i j : S, G y i j = G y j i)
    (hqd : ∀ y ∈ U, 0 < (q y).det) (hGd : ∀ y ∈ U, (G y).det < 0)
    (hqc : ∀ y ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun z => q z i j) y)
    (hGc : ∀ y ∈ U, ∀ i j : S, ContDiffAt ℝ 2 (fun z => G z i j) y)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative q G)
    (hVac : ricciTensor D (hreg) ht p = 0) :
    let y := proj (c p)
    scalarCovariantLaplace (q y)⁻¹ (firstBlock q y)
      (fun k => first (radius G) k y) (fun k l => second (radius G) k l y) = 0 := by
  intro y
  have rh : RegularBlocks q G U := ⟨ho,
    fun z hz => isUnit_iff_ne_zero.mpr (hqd z hz).ne',
    fun z hz => isUnit_iff_ne_zero.mpr (hGd z hz).ne,
    fun z hz i j => (hqc z hz i j).differentiableAt (by norm_num),
    fun z hz i j => (hGc z hz i j).differentiableAt (by norm_num)⟩
  have hda (a i j : S) : DifferentiableAt ℝ (fun z => firstBlock G z a i j) y :=
    (first_contDiffAt (hGc y hx i j) a).differentiableAt (by norm_num)
  have hzero : Matrix.of (ricCyclic (q y)⁻¹ (G y)⁻¹ (firstBlock q y) (firstBlock G y) (secondBlock G y)) = 0 := by
    ext i j
    change ricCyclic (q y)⁻¹ (G y)⁻¹ (firstBlock q y) (firstBlock G y)
      (secondBlock G y) i j = 0
    rw [← native_ricci_cyclic g D hg ht hreg c hc rh hp hx hrep hGs hda i j, hVac]
    rfl
  have htrace := generic_trace_reduction (q y)⁻¹ (G y)⁻¹ (firstBlock q y) (firstBlock G y) (secondBlock G y)
    (sym_inv_offdiag _ (hqs y hx)) (sym_inv_offdiag _ (hGs y hx 0 1))
    (firstBlock_offdiag ho hx hqs) (fun a => blockFirst_symm ho hGs hx a 0 1)
  rw [hzero,Matrix.mul_zero,Matrix.trace_zero,trace_native_area_formula ho hGs hGd hGc hx] at htrace
  have hn : radius G y ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr (hGd y hx))).ne'
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp htrace.symm).resolve_right hn)


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
