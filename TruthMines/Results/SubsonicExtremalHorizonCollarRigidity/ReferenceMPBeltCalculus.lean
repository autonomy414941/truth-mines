/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.Statement
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial numerator calculus for stationary two-coordinate belt charts

The connection and Ricci calculations are reduced to polynomial identities
by differentiating actual smooth component functions. Denominators must
be proved nonzero on the open coordinate domain. No numerical sampling is used.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

structure RefBeltJet (U : Set E) where
  f : E → ℝ
  dr : E → ℝ
  dz : E → ℝ
  smooth : ContDiffOn ℝ ∞ f U
  diff : ∀ x ∈ U, DifferentiableAt ℝ f x
  rate : ∀ x ∈ U, ∀ i : I, D i f x = e 1 i*dr x+e 2 i*dz x

namespace RefBeltJet
variable {U : Set E}

def K (c : ℝ) : RefBeltJet U where
  f _ := c
  dr _ := 0
  dz _ := 0
  smooth := contDiffOn_const
  diff _ _ := differentiableAt_const _
  rate x _ i := by simp [D,Coordinate.partialAlong_const]

instance (n : Nat) : OfNat (RefBeltJet U) n := ⟨K n⟩

def add (p q : RefBeltJet U) : RefBeltJet U where
  f x := p.f x+q.f x
  dr x := p.dr x+q.dr x
  dz x := p.dz x+q.dz x
  smooth := p.smooth.add q.smooth
  diff x hx := (p.diff x hx).add (q.diff x hx)
  rate x hx i := by
    unfold D
    rw [Coordinate.partialAlong_add e (p.diff x hx) (q.diff x hx)]
    change D i p.f x+D i q.f x=_
    rw [p.rate x hx i,q.rate x hx i]
    ring

def sub (p q : RefBeltJet U) : RefBeltJet U where
  f x := p.f x-q.f x
  dr x := p.dr x-q.dr x
  dz x := p.dz x-q.dz x
  smooth := p.smooth.sub q.smooth
  diff x hx := (p.diff x hx).sub (q.diff x hx)
  rate x hx i := by
    unfold D
    rw [Coordinate.partialAlong_sub e (p.diff x hx) (q.diff x hx)]
    change D i p.f x-D i q.f x=_
    rw [p.rate x hx i,q.rate x hx i]
    ring

def mul (p q : RefBeltJet U) : RefBeltJet U where
  f x := p.f x*q.f x
  dr x := p.dr x*q.f x+p.f x*q.dr x
  dz x := p.dz x*q.f x+p.f x*q.dz x
  smooth := p.smooth.mul q.smooth
  diff x hx := (p.diff x hx).mul (q.diff x hx)
  rate x hx i := by
    unfold D
    rw [Coordinate.partialAlong_mul e (p.diff x hx) (q.diff x hx)]
    change D i p.f x*q.f x+p.f x*D i q.f x=_
    rw [p.rate x hx i,q.rate x hx i]
    ring

instance : Add (RefBeltJet U) := ⟨add⟩
instance : Sub (RefBeltJet U) := ⟨sub⟩
instance : Mul (RefBeltJet U) := ⟨mul⟩
instance : Neg (RefBeltJet U) := ⟨fun p => sub 0 p⟩

def pow (p : RefBeltJet U) : Nat → RefBeltJet U
  | 0 => 1
  | n+1 => mul (pow p n) p

instance : Pow (RefBeltJet U) Nat := ⟨pow⟩

def R : RefBeltJet U where
  f x := x 1
  dr _ := 1
  dz _ := 0
  smooth := (contDiff_apply ℝ (fun _ : I => ℝ) (1:I)).contDiffOn
  diff x _ := differentiableAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) (1:I) x
  rate x _ i := by
    unfold D Coordinate.partialAlong
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : I => ℝ) 1 x).fderiv]
    simp [e,Pi.single_apply,eq_comm]

def Z : RefBeltJet U where
  f x := x 2
  dr _ := 0
  dz _ := 1
  smooth := (contDiff_apply ℝ (fun _ : I => ℝ) (2:I)).contDiffOn
  diff x _ := differentiableAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) (2:I) x
  rate x _ i := by
    unfold D Coordinate.partialAlong
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : I => ℝ) 2 x).fderiv]
    simp [e,Pi.single_apply,eq_comm]

def quot (p q : RefBeltJet U) (hn : ∀ x∈U, q.f x≠0) : RefBeltJet U where
  f x := p.f x/q.f x
  dr x := (p.dr x*q.f x-p.f x*q.dr x)/q.f x^2
  dz x := (p.dz x*q.f x-p.f x*q.dz x)/q.f x^2
  smooth := p.smooth.div q.smooth hn
  diff x hx := by
    have hInv := (hasDerivAt_inv (hn x hx)).comp_hasFDerivAt x (q.diff x hx).hasFDerivAt
    have h := (p.diff x hx).hasFDerivAt.fun_mul hInv
    simpa only [div_eq_mul_inv,Function.comp_def] using h.differentiableAt
  rate x hx i := by
    have hp := p.rate x hx i
    have hq := q.rate x hx i
    have hinv := (hasDerivAt_inv (hn x hx)).comp_hasFDerivAt x (q.diff x hx).hasFDerivAt
    have h := (p.diff x hx).hasFDerivAt.fun_mul hinv
    have he : (fun y=>p.f y/q.f y)=(fun y=>p.f y*(q.f y)⁻¹) := by
      funext y
      exact div_eq_mul_inv _ _
    rw [he]
    unfold D Coordinate.partialAlong at *
    have h' := h.fderiv
    simp only [Function.comp_def] at h'
    rw [h']
    simp only [_root_.smul_apply, _root_.add_apply,smul_eq_mul]
    rw [hp,hq]
    field_simp [hn x hx]
    ring

@[simp] lemma f_K (c : ℝ) (x : E) : (K (U:=U) c).f x=c := rfl
@[simp] lemma dr_K (c : ℝ) (x : E) : (K (U:=U) c).dr x=0 := rfl
@[simp] lemma dz_K (c : ℝ) (x : E) : (K (U:=U) c).dz x=0 := rfl
@[simp] lemma f_nat (n : Nat) (x : E) : (OfNat.ofNat n : RefBeltJet U).f x=n := rfl
@[simp] lemma dr_nat (n : Nat) (x : E) : (OfNat.ofNat n : RefBeltJet U).dr x=0 := rfl
@[simp] lemma dz_nat (n : Nat) (x : E) : (OfNat.ofNat n : RefBeltJet U).dz x=0 := rfl
@[simp] lemma f_add (p q : RefBeltJet U) (x : E) : (p+q).f x=p.f x+q.f x := rfl
@[simp] lemma dr_add (p q : RefBeltJet U) (x : E) : (p+q).dr x=p.dr x+q.dr x := rfl
@[simp] lemma dz_add (p q : RefBeltJet U) (x : E) : (p+q).dz x=p.dz x+q.dz x := rfl
@[simp] lemma f_sub (p q : RefBeltJet U) (x : E) : (p-q).f x=p.f x-q.f x := rfl
@[simp] lemma dr_sub (p q : RefBeltJet U) (x : E) : (p-q).dr x=p.dr x-q.dr x := rfl
@[simp] lemma dz_sub (p q : RefBeltJet U) (x : E) : (p-q).dz x=p.dz x-q.dz x := rfl
@[simp] lemma f_mul (p q : RefBeltJet U) (x : E) : (p*q).f x=p.f x*q.f x := rfl
@[simp] lemma dr_mul (p q : RefBeltJet U) (x : E) :
    (p*q).dr x=p.dr x*q.f x+p.f x*q.dr x := rfl
@[simp] lemma dz_mul (p q : RefBeltJet U) (x : E) :
    (p*q).dz x=p.dz x*q.f x+p.f x*q.dz x := rfl
@[simp] lemma f_neg (p : RefBeltJet U) (x : E) : (-p).f x= -p.f x := by
  change ((0:Nat):ℝ)-p.f x=_
  simp
@[simp] lemma dr_neg (p : RefBeltJet U) (x : E) : (-p).dr x= -p.dr x := by
  change 0-p.dr x=_
  ring
@[simp] lemma dz_neg (p : RefBeltJet U) (x : E) : (-p).dz x= -p.dz x := by
  change 0-p.dz x=_
  ring
@[simp] lemma f_pow (p : RefBeltJet U) (n : Nat) (x : E) : (p^n).f x=p.f x^n := by
  induction n with
  | zero =>
    change ((1:Nat):ℝ)=p.f x^0
    simp
  | succ n ih =>
    change (p^n).f x*p.f x=_
    rw [ih,pow_succ]
@[simp] lemma dr_pow (p : RefBeltJet U) (n : Nat) (x : E) :
    (p^n).dr x=(n:ℝ)*p.f x^(n-1)*p.dr x := by
  induction n with
  | zero =>
    change (0:ℝ)=((0:Nat):ℝ)*p.f x^(0-1:Nat)*_
    simp
  | succ n ih =>
    change (p^n).dr x*p.f x+(p^n).f x*p.dr x=_
    rw [ih,f_pow]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ]; ring
@[simp] lemma dz_pow (p : RefBeltJet U) (n : Nat) (x : E) :
    (p^n).dz x=(n:ℝ)*p.f x^(n-1)*p.dz x := by
  induction n with
  | zero =>
    change (0:ℝ)=((0:Nat):ℝ)*p.f x^(0-1:Nat)*_
    simp
  | succ n ih =>
    change (p^n).dz x*p.f x+(p^n).f x*p.dz x=_
    rw [ih,f_pow]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ]; ring
@[simp] lemma f_R (x : E) : (R (U:=U)).f x=x 1 := rfl
@[simp] lemma dr_R (x : E) : (R (U:=U)).dr x=1 := rfl
@[simp] lemma dz_R (x : E) : (R (U:=U)).dz x=0 := rfl
@[simp] lemma f_Z (x : E) : (Z (U:=U)).f x=x 2 := rfl
@[simp] lemma dr_Z (x : E) : (Z (U:=U)).dr x=0 := rfl
@[simp] lemma dz_Z (x : E) : (Z (U:=U)).dz x=1 := rfl

def derivNum (p q : RefBeltJet U) (x : E) (i : I) : ℝ :=
  e 1 i*(p.dr x*q.f x-p.f x*q.dr x)+e 2 i*(p.dz x*q.f x-p.f x*q.dz x)

theorem deriv_quot_scaled (p q : RefBeltJet U) (hq : ∀ x∈U, q.f x≠0) {x : E}
    (hx : x∈U) (i : I) :
    q.f x^2 * D i (fun y=>p.f y/q.f y) x=derivNum p q x i := by
  have he := (quot p q hq).rate x hx i
  change D i (fun y=>p.f y/q.f y) x=
    e 1 i*((p.dr x*q.f x-p.f x*q.dr x)/q.f x^2)+
      e 2 i*((p.dz x*q.f x-p.f x*q.dz x)/q.f x^2) at he
  rw [he]
  unfold derivNum
  field_simp [hq x hx]

end RefBeltJet

namespace RefBelt
open RefBeltJet
variable {U : Set E}
variable (G : I → I → RefBeltJet U) (d : RefBeltJet U)

def metric : MetricField := fun x i j => (G i j).f x/d.f x

def matrixNumerator (x : E) : Matrix I I ℝ := fun i j => (G i j).f x

theorem metric_smooth (hd : ∀ x∈U, d.f x≠0) (i j : I) :
    ContDiffOn ℝ ∞ (fun x => metric G d x i j) U :=
  (quot (G i j) d hd).smooth

theorem metric_det_ne (N : I → I → RefBeltJet U) (q : RefBeltJet U)
    (hd : ∀ x∈U, d.f x≠0) (hq : ∀ x∈U, q.f x≠0)
    (hN : ∀ x∈U, matrixNumerator G x * matrixNumerator N x =
      (d.f x*q.f x) • (1 : Matrix I I ℝ)) {x : E} (hx : x∈U) :
    (metric G d x).det≠0 := by
  have hprod : metric G d x * metric N q x=1 := by
    ext i j
    have h := congrFun (congrFun (hN x hx) i) j
    simp only [metric,Matrix.mul_apply,matrixNumerator,Matrix.smul_apply,smul_eq_mul] at h ⊢
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    rw [h]
    field_simp [hd x hx,hq x hx]
  have he := congrArg Matrix.det hprod
  rw [Matrix.det_mul,Matrix.det_one] at he
  exact fun hn => by rw [hn,zero_mul] at he; exact zero_ne_one he

variable (C : I → I → I → RefBeltJet U) (c : RefBeltJet U)

def loweredIdentity (x : E) (k i j : I) : Prop :=
  2*d.f x*(∑ l, (G k l).f x*(C l i j).f x)=
    c.f x*(derivNum (G j k) d x i+derivNum (G i k) d x j-derivNum (G i j) d x k)

def ricciNumerator (x : E) (i j : I) : ℝ :=
  ∑ l, (derivNum (C l j i) c x l-derivNum (C l l i) c x j+
    ∑ k, ((C l l k).f x*(C k j i).f x-(C l j k).f x*(C k l i).f x))

theorem christoffel_scaled (hd : ∀ x∈U,d.f x≠0)
    (hdet : ∀ x∈U,(metric G d x).det≠0)
    (hlower : ∀ x∈U,∀ k i j, loweredIdentity G d C c x k i j)
    {x : E} (hx : x∈U) (l i j : I) :
    c.f x * Coordinate.christoffel D (metric G d) x l i j=(C l i j).f x := by
  let g := metric G d x
  let p : E := fun l => c.f x * Coordinate.christoffel D (metric G d) x l i j
  let q : E := fun l => (C l i j).f x
  have hg : IsUnit g.det := isUnit_iff_ne_zero.mpr (hdet x hx)
  suffices he : g *ᵥ p = g *ᵥ q by
    have hf := congrArg g⁻¹.mulVec he
    rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ hg,one_mulVec,one_mulVec] at hf
    exact congrFun hf l
  ext k
  change (∑ l, (G k l).f x/d.f x*(c.f x*Coordinate.christoffel D (metric G d) x l i j))=
    ∑ l,(G k l).f x/d.f x*(C l i j).f x
  have hform : (∑ l, (G k l).f x/d.f x*(c.f x*Coordinate.christoffel D (metric G d) x l i j))=
    c.f x*(∑ l, metric G d x k l*Coordinate.christoffel D (metric G d) x l i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold metric
    ring
  rw [hform,Coordinate.lower_christoffel D (hdet x hx)]
  have h1 := deriv_quot_scaled (G j k) d hd hx i
  have h2 := deriv_quot_scaled (G i k) d hd hx j
  have h3 := deriv_quot_scaled (G i j) d hd hx k
  have h := hlower x hx k i j
  unfold loweredIdentity at h
  change d.f x^2*D i (fun y=>metric G d y j k) x=_ at h1
  change d.f x^2*D j (fun y=>metric G d y i k) x=_ at h2
  change d.f x^2*D k (fun y=>metric G d y i j) x=_ at h3
  have hr : (∑ l,(G k l).f x/d.f x*(C l i j).f x)=
      (∑ l,(G k l).f x*(C l i j).f x)/d.f x := by
    simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  rw [hr]
  apply mul_left_cancel₀ (show 2*d.f x^2≠0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (hd x hx)))
  calc
    _ = c.f x*(d.f x^2*D i (fun y=>metric G d y j k) x+
      d.f x^2*D j (fun y=>metric G d y i k) x-d.f x^2*D k (fun y=>metric G d y i j) x) := by ring
    _ = _ := by
      rw [h1,h2,h3,← h]
      field_simp [hd x hx]

theorem ricci_eq_zero (ho : IsOpen U) (hd : ∀ x∈U,d.f x≠0)
    (hc : ∀ x∈U,c.f x≠0)
    (hdet : ∀ x∈U,(metric G d x).det≠0)
    (hlower : ∀ x∈U,∀ k i j, loweredIdentity G d C c x k i j)
    (hzero : ∀ x∈U,∀ i j, ricciNumerator C c x i j=0)
    {x : E} (hx : x∈U) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (metric G d))) x i j=0 := by
  have hg {y : E} (hy : y∈U) (l i j : I) := christoffel_scaled G d C c hd hdet hlower hy l i j
  have hD (k l i j : I) : c.f x^2 * D k (fun y=>Coordinate.christoffel D (metric G d) y l i j) x=
      derivNum (C l i j) c x k := by
    have he : (fun y=>Coordinate.christoffel D (metric G d) y l i j)=ᶠ[𝓝 x]
        fun y=>(C l i j).f y/c.f y := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact (eq_div_iff (hc y hy)).mpr ((mul_comm _ _).trans (hg hy l i j))
    change c.f x^2 * Coordinate.partialAlong e k (fun y=>Coordinate.christoffel D (metric G d) y l i j) x=_
    rw [Coordinate.partialAlong_congr_nhds e he]
    exact deriv_quot_scaled (C l i j) c hc hx k
  have hprod (l k a b p q : I) :
      c.f x^2*(Coordinate.christoffel D (metric G d) x l a b*
        Coordinate.christoffel D (metric G d) x k p q) =
      (C l a b).f x*(C k p q).f x := by
    rw [← hg hx l a b,← hg hx k p q]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (hc x hx))
  unfold Coordinate.ricci Coordinate.riemann
  rw [mul_zero]
  simp only [Finset.mul_sum,mul_add,mul_sub,hD,hprod]
  exact hzero x hx i j

end RefBelt
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
