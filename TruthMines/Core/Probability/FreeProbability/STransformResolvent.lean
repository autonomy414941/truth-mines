/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.STransformFormal
public import Mathlib.Tactic.NoncommRing

/-! # Actual moment-series inverses and the noncommutative resolvent identity

Uses Mathlib substitution inverses for the scalar series with nonzero linear coefficient and zero constant term under normalization. The normalized resolvents yield coefficientwise centered series; their exact product identity uses only algebraic multiplication, with central scalar factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A]

def powerMoments (φ : A→ₗ[ℂ] ℂ) (a : A) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n=>φ (a^n))

def momentSeries (φ : A→ₗ[ℂ] ℂ) (a : A) : ℂ⟦X⟧ := powerMoments φ a-1

@[simp] theorem powerMoments_coeff (φ : A→ₗ[ℂ] ℂ) (a : A) (n : ℕ) :
    PowerSeries.coeff n (powerMoments φ a)=φ (a^n) := PowerSeries.coeff_mk _ _

theorem momentSeries_const (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (momentSeries φ a).constantCoeff=0 := by
  unfold momentSeries
  rw [map_sub,map_one,← PowerSeries.coeff_zero_eq_constantCoeff_apply,powerMoments_coeff,pow_zero,hφ,sub_self]

theorem momentSeries_linear (φ : A→ₗ[ℂ] ℂ) (a : A) :
    PowerSeries.coeff 1 (momentSeries φ a)=φ a := by simp [momentSeries]

def momentInverse (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) : ℂ⟦X⟧ :=
  (momentSeries φ a).substInvOfIsUnit (by rw [momentSeries_linear]; exact isUnit_iff_ne_zero.mpr ha)

theorem momentInverse_const (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    (momentInverse φ a ha).constantCoeff=0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit ..

theorem momentInverse_spec (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    (momentSeries φ a).subst (momentInverse φ a ha)=X :=
  PowerSeries.subst_substInvOfIsUnit_right _ (momentSeries_const φ hφ a) _

def formalResolvent (a : A) (t : ℂ⟦X⟧) : A⟦X⟧ :=
  geomInv (scalarSeries A t*C a)

theorem scalarSeries_const (p : ℂ⟦X⟧) :
    (scalarSeries A p).constantCoeff=algebraMap ℂ A p.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,scalarSeries_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem formalResolvent_left (a : A) (t : ℂ⟦X⟧) (ht : t.constantCoeff=0) :
    (1-scalarSeries A t*C a)*formalResolvent a t=1 :=
  geomInv_left _ (by rw [map_mul,scalarSeries_const,ht,map_zero,zero_mul])

theorem formalResolvent_right (a : A) (t : ℂ⟦X⟧) (ht : t.constantCoeff=0) :
    formalResolvent a t*(1-scalarSeries A t*C a)=1 :=
  geomInv_right _ (by rw [map_mul,scalarSeries_const,ht,map_zero,zero_mul])

theorem formalResolvent_const (a : A) (t : ℂ⟦X⟧) :
    (formalResolvent a t).constantCoeff=1 := geomInv_constant _

theorem seriesState_resolvent (φ : A→ₗ[ℂ] ℂ) (a : A) (t : ℂ⟦X⟧)
    (ht : t.constantCoeff=0) :
    seriesState φ (formalResolvent a t)=(powerMoments φ a).subst t := by
  ext n
  rw [seriesState_coeff,formalResolvent,geomInv_coeff]
  · rw [map_sum,PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ht)]
    have hsupport : Function.support (fun d : ℕ=> PowerSeries.coeff d (powerMoments φ a) •
        PowerSeries.coeff n (t^d)) ⊆ (range (n+1) : Set ℕ) := by
      intro d hd
      by_contra h
      have hd' : n<d := by simpa using h
      have hz : PowerSeries.coeff n (t^d)=0 :=
        PowerSeries.coeff_of_lt_order _ ((by exact_mod_cast hd' : (n:ℕ∞)<d).trans_le
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d ht))
      exact hd (by simp [hz])
    rw [finsum_eq_sum_of_support_subset _ hsupport]
    apply sum_congr rfl
    intro k _
    rw [(scalarSeries_commute t (C a)).mul_pow,← map_pow,← map_pow,
      PowerSeries.coeff_mul_C,scalarSeries_coeff,← Algebra.smul_def,LinearMap.map_smul,powerMoments_coeff]
    simp [smul_eq_mul,mul_comm]
  · rw [map_mul,scalarSeries_const,ht,map_zero,zero_mul]

theorem seriesState_resolvent_inverse (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    seriesState φ (formalResolvent a (momentInverse φ a ha))=1+X := by
  have ht := momentInverse_const φ hφ a ha
  rw [seriesState_resolvent φ a _ ht]
  have he : powerMoments φ a=1+momentSeries φ a := by unfold momentSeries; abel
  rw [he,PowerSeries.subst_add (PowerSeries.HasSubst.of_constantCoeff_zero' ht),momentInverse_spec φ hφ a ha]
  rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' ht),map_one]

def CoeffsIn (S : Subalgebra ℂ A) (p : A⟦X⟧) : Prop :=
  ∀ n,PowerSeries.coeff n p∈S

theorem CoeffsIn.one (S : Subalgebra ℂ A) : CoeffsIn S 1 := by
  intro n; cases n <;> simp
theorem CoeffsIn.add {S : Subalgebra ℂ A} {p q : A⟦X⟧} (hp : CoeffsIn S p)
    (hq : CoeffsIn S q) : CoeffsIn S (p+q) := by
  intro n; rw [map_add]; exact S.add_mem (hp n) (hq n)
theorem CoeffsIn.sub {S : Subalgebra ℂ A} {p q : A⟦X⟧} (hp : CoeffsIn S p)
    (hq : CoeffsIn S q) : CoeffsIn S (p-q) := by
  intro n; rw [map_sub]; exact S.sub_mem (hp n) (hq n)
theorem CoeffsIn.mul {S : Subalgebra ℂ A} {p q : A⟦X⟧} (hp : CoeffsIn S p)
    (hq : CoeffsIn S q) : CoeffsIn S (p*q) := by
  intro n; rw [PowerSeries.coeff_mul]
  exact S.sum_mem (fun k _=>S.mul_mem (hp k.1) (hq k.2))
theorem CoeffsIn.pow {S : Subalgebra ℂ A} {p : A⟦X⟧} (hp : CoeffsIn S p) (n : ℕ) :
    CoeffsIn S (p^n) := by induction n with | zero=>simpa using CoeffsIn.one S | succ n ih=>rw [pow_succ];exact ih.mul hp
theorem CoeffsIn.scalar (S : Subalgebra ℂ A) (p : ℂ⟦X⟧) : CoeffsIn S (scalarSeries A p) := by
  intro n; rw [scalarSeries_coeff]; exact S.algebraMap_mem _
theorem CoeffsIn.C {S : Subalgebra ℂ A} {a : A} (ha : a∈S) : CoeffsIn S (C a) := by
  intro n; cases n <;> simp [ha]
theorem CoeffsIn.shift {S : Subalgebra ℂ A} {p : A⟦X⟧} (hp : CoeffsIn S p) :
    CoeffsIn S (seriesShift p) := by intro n; rw [seriesShift,PowerSeries.coeff_mk]; exact hp _

theorem CoeffsIn.geom {S : Subalgebra ℂ A} {p : A⟦X⟧} (hp : CoeffsIn S p) (h0 : p.constantCoeff=0) :
    CoeffsIn S (geomInv p) := by
  intro n; rw [geomInv_coeff p h0]; exact S.sum_mem (fun k _=>hp.pow k n)

theorem CoeffsIn.resolvent {S : Subalgebra ℂ A} {a : A} (ha : a∈S)
    (t : ℂ⟦X⟧) (ht : t.constantCoeff=0) : CoeffsIn S (formalResolvent a t) := by
  apply ((CoeffsIn.scalar S t).mul (CoeffsIn.C ha)).geom
  rw [map_mul,scalarSeries_const,ht,map_zero,zero_mul]

end TruthMines.Core.Probability.FreeProbability.STransform

namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A]

def unitSeries : ℂ⟦X⟧ := geomInv (-X)

theorem unitSeries_left : (1+X)*unitSeries=1 := by
  simpa [unitSeries] using (geomInv_left (-X:ℂ⟦X⟧) (by simp))

theorem unitSeries_right : unitSeries*(1+X)=1 := by
  simpa [unitSeries] using (geomInv_right (-X:ℂ⟦X⟧) (by simp))

theorem unitSeries_const : unitSeries.constantCoeff=1 := geomInv_constant _

@[simp] theorem scalarSeries_X : scalarSeries A X=X := by simp [scalarSeries]

theorem scalarUnit_add : scalarSeries A unitSeries+X*scalarSeries A unitSeries=1 := by
  have h := congrArg (scalarSeries A) unitSeries_left
  simpa only [map_mul,map_add,map_one,scalarSeries_X,add_mul,one_mul] using h

theorem scalarInverse_factor (t : ℂ⟦X⟧) (ht : t.constantCoeff=0) :
    scalarSeries A t=X*scalarSeries A (seriesShift t) := by
  rw [← scalarSeries_X,← map_mul,X_mul_shift t ht]

def centeredResolvent (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) : A⟦X⟧ :=
  scalarSeries A unitSeries*formalResolvent a (momentInverse φ a ha)-1

def centeredShift (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) : A⟦X⟧ :=
  seriesShift (centeredResolvent φ a ha)

theorem centeredResolvent_const (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) :
    (centeredResolvent φ a ha).constantCoeff=0 := by
  simp [centeredResolvent,scalarSeries_const,unitSeries_const,formalResolvent_const]

theorem X_mul_centeredShift (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) :
    X*centeredShift φ a ha=centeredResolvent φ a ha :=
  X_mul_shift _ (centeredResolvent_const φ a ha)

theorem centeredResolvent_expect_zero (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    seriesState φ (centeredResolvent φ a ha)=0 := by
  rw [centeredResolvent,map_sub,seriesState_scalar_mul,seriesState_resolvent_inverse φ hφ a ha,
    seriesState_one φ hφ,unitSeries_right,sub_self]

theorem centeredShift_expect_zero (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    seriesState φ (centeredShift φ a ha)=0 := by
  rw [centeredShift,seriesState_shift,centeredResolvent_expect_zero φ hφ a ha]
  ext n
  simp [seriesShift,PowerSeries.coeff_mk]

theorem centeredShift_coeff_mem (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    {S : Subalgebra ℂ A} {a : A} (haS : a∈S) (ha : φ a≠0) :
    CoeffsIn S (centeredShift φ a ha) := by
  apply CoeffsIn.shift
  apply CoeffsIn.sub _ (CoeffsIn.one S)
  apply (CoeffsIn.scalar S unitSeries).mul
  exact CoeffsIn.resolvent haS _ (momentInverse_const φ hφ a ha)

theorem centeredShift_left (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    (1-scalarSeries A (momentInverse φ a ha)*C a)*centeredShift φ a ha =
      scalarSeries A (seriesShift (momentInverse φ a ha))*C a-scalarSeries A unitSeries := by
  let t := momentInverse φ a ha
  let t' := seriesShift t
  let w := scalarSeries A unitSeries
  let U := 1-scalarSeries A t*C a
  let R := formalResolvent a t
  let B := centeredShift φ a ha
  have hX : X*B=w*R-1 := X_mul_centeredShift φ a ha
  have htf : scalarSeries A t=X*scalarSeries A t' := scalarInverse_factor t (momentInverse_const φ hφ a ha)
  have hUR : U*R=1 := formalResolvent_left a t (momentInverse_const φ hφ a ha)
  have hw : w+X*w=1 := scalarUnit_add
  have hw' : w-1=-(X*w) := by rw [← hw]; abel
  change U*B=scalarSeries A t'*C a-w
  apply PowerSeries.X_mul_cancel
  calc
    X*(U*B)=U*(X*B) := by rw [← mul_assoc,PowerSeries.X_mul,mul_assoc]
    _ = U*(w*R-1) := by rw [hX]
    _ = w-U := by
      rw [mul_sub,mul_one,← mul_assoc,← (scalarSeries_commute unitSeries U).eq,mul_assoc,hUR,mul_one]
    _ = scalarSeries A t*C a+(w-1) := by dsimp [U]; abel
    _ = X*(scalarSeries A t'*C a-w) := by rw [hw',htf,mul_sub,mul_assoc,sub_eq_add_neg]

theorem centeredShift_right (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    centeredShift φ a ha*(1-scalarSeries A (momentInverse φ a ha)*C a) =
      scalarSeries A (seriesShift (momentInverse φ a ha))*C a-scalarSeries A unitSeries := by
  let t := momentInverse φ a ha
  let t' := seriesShift t
  let w := scalarSeries A unitSeries
  let U := 1-scalarSeries A t*C a
  let R := formalResolvent a t
  let B := centeredShift φ a ha
  have hX : X*B=w*R-1 := X_mul_centeredShift φ a ha
  have htf : scalarSeries A t=X*scalarSeries A t' := scalarInverse_factor t (momentInverse_const φ hφ a ha)
  have hRU : R*U=1 := formalResolvent_right a t (momentInverse_const φ hφ a ha)
  have hw : w+X*w=1 := scalarUnit_add
  have hw' : w-1=-(X*w) := by rw [← hw]; abel
  change B*U=scalarSeries A t'*C a-w
  apply PowerSeries.X_mul_cancel
  calc
    X*(B*U)=(X*B)*U := by rw [mul_assoc]
    _ = (w*R-1)*U := by rw [hX]
    _ = w-U := by rw [sub_mul,one_mul,mul_assoc,hRU,mul_one]
    _ = scalarSeries A t*C a+(w-1) := by dsimp [U]; abel
    _ = X*(scalarSeries A t'*C a-w) := by rw [hw',htf,mul_sub,mul_assoc,sub_eq_add_neg]

end TruthMines.Core.Probability.FreeProbability.STransform

namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A]

def productInverseCandidate (φ : A→ₗ[ℂ] ℂ) (a b : A) (ha : φ a≠0) (hb : φ b≠0) : ℂ⟦X⟧ :=
  X*(1+X)*seriesShift (momentInverse φ a ha)*seriesShift (momentInverse φ b hb)

theorem candidate_const (φ : A→ₗ[ℂ] ℂ) (a b : A) (ha : φ a≠0) (hb : φ b≠0) :
    (productInverseCandidate φ a b ha hb).constantCoeff=0 := by simp [productInverseCandidate]

def middleTerm (φ : A→ₗ[ℂ] ℂ) (a b : A) (ha : φ a≠0) (hb : φ b≠0) : A⟦X⟧ :=
  scalarSeries A (X*(1+X))*centeredShift φ a ha*centeredShift φ b hb

theorem middleTerm_const (φ : A→ₗ[ℂ] ℂ) (a b : A) (ha : φ a≠0) (hb : φ b≠0) :
    (middleTerm φ a b ha hb).constantCoeff=0 := by simp [middleTerm,scalarSeries_const]

private theorem resolvent_algebra (T S : A⟦X⟧) :
    (1-X*T)*(1-X*S)-
      (X*(1+X))*(T-scalarSeries A unitSeries)*(S-scalarSeries A unitSeries)=
      scalarSeries A unitSeries*(1-X*(1+X)*(T*S)) := by
  let w := scalarSeries A unitSeries
  let L : A⟦X⟧ := 1+X
  let d : A⟦X⟧ := X*L
  have hwL : w*L=1 := by
    have h := congrArg (scalarSeries A) unitSeries_right
    simpa only [map_mul,map_add,map_one,scalarSeries_X] using h
  have hLw : L*w=1 := by
    have h := congrArg (scalarSeries A) unitSeries_left
    simpa only [map_mul,map_add,map_one,scalarSeries_X] using h
  have hwX : w*X=X*w := (PowerSeries.commute_X w).eq
  have hTw : T*w=w*T := (scalarSeries_commute unitSeries T).eq.symm
  have hSw : S*w=w*S := (scalarSeries_commute unitSeries S).eq.symm
  have hX1 : (X*T)*(X*S)=X^2*(T*S) := by
    rw [← mul_assoc, mul_assoc X T X,(PowerSeries.commute_X T).eq,← mul_assoc X X T,mul_assoc,pow_two]
  have hdw : d*w=X := by dsimp [d]; rw [mul_assoc,hLw,mul_one]
  have hwd : w*d=X := by dsimp [d]; rw [← mul_assoc,hwX,mul_assoc,hwL,mul_one]
  have hdTw : d*T*w=X*T := by rw [mul_assoc,hTw,← mul_assoc,hdw]
  have hdwS : d*w*S=X*S := by rw [hdw]
  have hdww : d*w*w=X*w := by rw [hdw]
  have hconst : 1-X*w=w := by
    have hh : w+X*w=1 := scalarUnit_add
    rw [← hh]; abel
  have hds : d=X+X^2 := by dsimp [d,L]; rw [mul_add,mul_one,pow_two]
  change (1-X*T)*(1-X*S)-d*(T-w)*(S-w)=w*(1-d*(T*S))
  calc
    _ = (1-X*T-X*S+(X*T)*(X*S))-(d*T*S-d*T*w-d*w*S+d*w*w) := by noncomm_ring
    _ = _ := by
      rw [hX1,hdTw,hdwS,hdww,mul_sub,mul_one,← mul_assoc w d (T*S),hwd,hds]
      have hExpand : (X+X^2)*T*S=X*(T*S)+X^2*(T*S) := by noncomm_ring
      rw [hExpand]
      calc
        _ = (1-X*w)-X*(T*S) := by abel
        _ = _ := by rw [hconst]

theorem product_resolvent_identity (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (a b : A) (ha : φ a≠0) (hb : φ b≠0) :
    (1-scalarSeries A (momentInverse φ a ha)*C a) *
      (1-middleTerm φ a b ha hb) *
      (1-scalarSeries A (momentInverse φ b hb)*C b) =
      scalarSeries A unitSeries*(1-scalarSeries A (productInverseCandidate φ a b ha hb)*C (a*b)) := by
  let t := scalarSeries A (momentInverse φ a ha)
  let s := scalarSeries A (momentInverse φ b hb)
  let T := scalarSeries A (seriesShift (momentInverse φ a ha))*C a
  let S := scalarSeries A (seriesShift (momentInverse φ b hb))*C b
  let U := 1-t*C a
  let V := 1-s*C b
  let A1 := centeredShift φ a ha
  let B1 := centeredShift φ b hb
  let d := scalarSeries A (X*(1+X))
  let w := scalarSeries A unitSeries
  have hU : U*A1=T-w := centeredShift_left φ hφ a ha
  have hV : B1*V=S-w := centeredShift_right φ hφ b hb
  have ht : scalarSeries A (momentInverse φ a ha)=X*scalarSeries A (seriesShift (momentInverse φ a ha)) :=
    scalarInverse_factor _ (momentInverse_const φ hφ a ha)
  have hs : scalarSeries A (momentInverse φ b hb)=X*scalarSeries A (seriesShift (momentInverse φ b hb)) :=
    scalarInverse_factor _ (momentInverse_const φ hφ b hb)
  have hU' : U=1-X*T := by dsimp [U,t,T]; rw [ht,mul_assoc]
  have hV' : V=1-X*S := by dsimp [V,s,S]; rw [hs,mul_assoc]
  have hd : d=X*(1+X) := by dsimp [d]; rw [map_mul,map_add,map_one,scalarSeries_X]
  have hC : U*d=d*U := (scalarSeries_commute (X*(1+X)) U).eq.symm
  have hTS : scalarSeries A (productInverseCandidate φ a b ha hb)*C (a*b)=d*(T*S) := by
    unfold productInverseCandidate
    simp only [map_mul]
    rw [show scalarSeries A X*scalarSeries A (1+X)=d from (map_mul (scalarSeries A) X (1+X)).symm]
    change d * scalarSeries A (seriesShift (momentInverse φ a ha)) *
      scalarSeries A (seriesShift (momentInverse φ b hb))*(C a*C b)=d*(T*S)
    dsimp [T,S]
    have hm := (scalarSeries_commute (seriesShift (momentInverse φ b hb)) (C a)).eq
    calc
      _ = d*scalarSeries A (seriesShift (momentInverse φ a ha))*
        (scalarSeries A (seriesShift (momentInverse φ b hb))*C a)*C b := by noncomm_ring
      _ = _ := by rw [hm]; noncomm_ring
  change U*(1-d*A1*B1)*V=w*(1-scalarSeries A (productInverseCandidate φ a b ha hb)*C (a*b))
  rw [hTS]
  calc
    _ = U*V-(U*d)*(A1*(B1*V)) := by noncomm_ring
    _ = U*V-d*(U*A1)*(B1*V) := by rw [hC]; noncomm_ring
    _ = _ := by rw [hU,hV,hU',hV',hd]; exact resolvent_algebra T S

end TruthMines.Core.Probability.FreeProbability.STransform

namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem scalarSeries_unit_left :
    scalarSeries A (1+X)*scalarSeries A unitSeries=1 := by rw [← map_mul,unitSeries_left,map_one]
theorem scalarSeries_unit_right :
    scalarSeries A unitSeries*scalarSeries A (1+X)=1 := by rw [← map_mul,unitSeries_right,map_one]

theorem resolvent_eq_scaled_centered (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) :
    formalResolvent a (momentInverse φ a ha)=
      scalarSeries A (1+X)*(1+centeredResolvent φ a ha) := by
  rw [centeredResolvent,show (1:A⟦X⟧)+(scalarSeries A unitSeries*formalResolvent a (momentInverse φ a ha)-1)=scalarSeries A unitSeries*formalResolvent a (momentInverse φ a ha) by abel,← mul_assoc,scalarSeries_unit_left,one_mul]

theorem product_resolvent_inverse (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (a b : A) (ha : φ a≠0) (hb : φ b≠0) :
    formalResolvent (a*b) (productInverseCandidate φ a b ha hb)=
      scalarSeries A (1+X)*(1+centeredResolvent φ b hb)*
        geomInv (middleTerm φ a b ha hb)*(1+centeredResolvent φ a ha) := by
  let t := momentInverse φ a ha
  let s := momentInverse φ b hb
  let z := productInverseCandidate φ a b ha hb
  let m := middleTerm φ a b ha hb
  let U := 1-scalarSeries A t*C a
  let V := 1-scalarSeries A s*C b
  let D := 1-m
  let W := 1-scalarSeries A z*C (a*b)
  let L := scalarSeries A (1+X)
  let w := scalarSeries A unitSeries
  let R := formalResolvent (a*b) z
  let Ra := formalResolvent a t
  let Rb := formalResolvent b s
  let Rd := geomInv m
  let B0 := centeredResolvent φ b hb
  let A0 := centeredResolvent φ a ha
  have hI : U*D*V=w*W := product_resolvent_identity φ hφ a b ha hb
  have hLw : L*w=1 := scalarSeries_unit_left
  have hW : W=L*(U*D*V) := by rw [hI,← mul_assoc,hLw,one_mul]
  have haI : U*Ra=1 := formalResolvent_left a t (momentInverse_const φ hφ a ha)
  have hbI : V*Rb=1 := formalResolvent_left b s (momentInverse_const φ hφ b hb)
  have hdI : D*Rd=1 := geomInv_left m (middleTerm_const φ a b ha hb)
  have hzI : R*W=1 := formalResolvent_right (a*b) z (candidate_const φ a b ha hb)
  have hprod : (U*D*V)*(Rb*Rd*Ra)=1 := by
    calc
      _ = (U*D)*(V*Rb)*(Rd*Ra) := by noncomm_ring
      _ = U*(D*Rd)*Ra := by rw [hbI,mul_one]; noncomm_ring
      _ = _ := by rw [hdI,mul_one,haI]
  have hZ : W*((Rb*Rd*Ra)*w)=1 := by
    nth_rw 1 [hW]
    calc
      _ = L*((U*D*V)*(Rb*Rd*Ra))*w := by noncomm_ring
      _ = _ := by rw [hprod,mul_one,hLw]
  have hr : R=Rb*Rd*Ra*w := by
    calc
      R = R*(W*((Rb*Rd*Ra)*w)) := by rw [hZ,mul_one]
      _ = (R*W)*((Rb*Rd*Ra)*w) := by noncomm_ring
      _ = _ := by rw [hzI,one_mul]
  have hRa : Ra=L*(1+A0) := resolvent_eq_scaled_centered φ a ha
  have hRb : Rb=L*(1+B0) := resolvent_eq_scaled_centered φ b hb
  change R=L*(1+B0)*Rd*(1+A0)
  rw [hr,hRa,hRb,show L*(1+A0)=(1+A0)*L from (scalarSeries_commute (1+X) (1+A0)).eq]
  calc
    _ = (L*(1+B0)*Rd*(1+A0))*(L*w) := by noncomm_ring
    _ = _ := by rw [hLw,mul_one]

end TruthMines.Core.Probability.FreeProbability.STransform
