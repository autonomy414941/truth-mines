module

import all TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.HasseBound
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FiniteFieldPoints
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import Mathlib.RingTheory.Polynomial.Dickson
public import TruthMines.Core.Algebra.Polynomial.ConjugateQuadraticRoots
import TruthMines.Core.FieldTheory.RationalFunction.Substitution
import TruthMines.Core.FieldTheory.RationalFunction.NormalizedPair
import TruthMines.Core.FieldTheory.RationalFunction.CoefficientMap
import Mathlib.Tactic.Abel

/-! # Elliptic Frobenius characteristic roots and point counts

Silverman, The Arithmetic of Elliptic Curves, second edition, V.2.3.1(a).
The generic-function-field degree gives the Frobenius characteristic
identity in its positive semidefinite degree pairing. Exact coefficient
extension then identifies all finite-extension point counts. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.FieldTheory.RationalFunction
open scoped Classical TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {k : Type*} [Field k] {W : WeierstrassCurve k} [W.IsElliptic]

private local instance baseChangeElliptic (L : Type*) [Field L] [Algebra k L] :
    (W.baseChange L).IsElliptic := by
  change (W.map (algebraMap k L)).IsElliptic
  infer_instance

private abbrev FPoint (W : WeierstrassCurve k) :=
  (W.toAffine.baseChange (WeierstrassFuncField W)).Point

private def heightPolar (P Q : FPoint W) : ℤ :=
  (projHeight (P+Q) : ℤ) - projHeight P - projHeight Q

private theorem heightPolar_comm (P Q : FPoint W) :
    heightPolar P Q = heightPolar Q P := by
  unfold heightPolar
  rw [add_comm P Q]
  ring

private theorem heightPolar_neg_left {P Q : FPoint W}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) :
    heightPolar (-P) Q = -heightPolar P Q := by
  have h := projHeight_parallelogram hQ hP
  rw [show Q+P=P+Q by abel,show Q-P=(-P)+Q by abel] at h
  have hz : (projHeight (P+Q) : ℤ) + (projHeight ((-P)+Q) : ℤ) =
      2*(projHeight Q : ℤ)+2*(projHeight P : ℤ) := by exact_mod_cast h
  unfold heightPolar
  rw [projHeight_neg]
  linarith

private theorem heightPolar_parallelogram_left {P Q R : FPoint W}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) (hR : IsAntiInvPoint R) :
    heightPolar (P+Q) R + heightPolar (P-Q) R = 2*heightPolar P R := by
  have h1 := projHeight_parallelogram (isAntiInvPoint_add hP hR) hQ
  rw [show (P+R)+Q = (P+Q)+R by abel, show (P+R)-Q=(P-Q)+R by abel] at h1
  have h1z : (projHeight ((P+Q)+R) : ℤ)+(projHeight ((P-Q)+R) : ℤ) =
      2*(projHeight (P+R) : ℤ)+2*(projHeight Q : ℤ) := by exact_mod_cast h1
  have h2 := projHeight_parallelogram hP hQ
  have h2z : (projHeight (P+Q) : ℤ)+(projHeight (P-Q) : ℤ) =
      2*(projHeight P : ℤ)+2*(projHeight Q : ℤ) := by exact_mod_cast h2
  unfold heightPolar
  linarith

private theorem heightPolar_add_left {P Q R : FPoint W}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) (hR : IsAntiInvPoint R) :
    heightPolar (P+Q) R = heightPolar P R + heightPolar Q R := by
  have h1 := heightPolar_parallelogram_left hP hQ hR
  have h2 := heightPolar_parallelogram_left hQ hP hR
  rw [show Q+P=P+Q by abel,show Q-P=-(P-Q) by abel,
    heightPolar_neg_left (isAntiInvPoint_sub hP hQ) hR] at h2
  linarith

private theorem projHeight_zsmul_int {P : FPoint W} (hP : IsAntiInvPoint P) (n : ℤ) :
    (projHeight (n • P) : ℤ) = n^2*(projHeight P : ℤ) := by
  have h := projHeight_quadratic hP (isAntiInvPoint_zero (W₀:=W)) n 0
  simpa using h

private theorem heightPolar_zsmul_left {P Q : FPoint W}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) (n : ℤ) :
    heightPolar (n • P) Q = n*heightPolar P Q := by
  have h := projHeight_quadratic hP hQ n 1
  simp only [one_zsmul,one_pow,mul_one,one_mul] at h
  unfold heightPolar
  rw [projHeight_zsmul_int hP n,h]
  ring

/-- Degree-zero points lie in the radical of the polarization. This
does not identify them with the zero point. -/
private theorem heightPolar_eq_zero_of_height_zero {P Q : FPoint W}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) (hz : projHeight P=0) :
    heightPolar P Q = 0 := by
  by_contra hn
  let b := heightPolar P Q
  let d : ℤ := projHeight Q
  have hd : 0≤d := Nat.cast_nonneg _
  have hb : b≠0 := hn
  have hs : 1≤b^2 := by
    rcases lt_or_gt_of_ne hb with hlt|hgt
    · have h' : b≤-1 := by omega
      nlinarith
    · have h' : 1≤b := by omega
      nlinarith
  have hmul := mul_le_mul_of_nonneg_right hs (show 0≤d+1 by positivity)
  let n := -b*(d+1)
  have hq := projHeight_quadratic hP hQ n 1
  simp only [one_zsmul,one_pow,mul_one,one_mul,hz,Nat.cast_zero,mul_zero,zero_add,sub_zero] at hq
  have hnonneg : 0≤(projHeight (n • P+Q) : ℤ) := Nat.cast_nonneg _
  have hform : (projHeight (n • P+Q) : ℤ) = n*b+d := by
    dsimp [b,d,heightPolar]
    simpa [hz] using hq
  rw [hform] at hnonneg
  dsimp [n] at hnonneg
  nlinarith

private theorem rationalDegree_pow (r : RatFunc k) (n : ℕ) :
    max (r^n).num.natDegree (r^n).denom.natDegree =
      n * max r.num.natDegree r.denom.natDegree := by
  have h : r^n = algebraMap _ _ (r.num^n) / algebraMap _ _ (r.denom^n) := by
    rw [map_pow,map_pow,← div_pow,RatFunc.num_div_denom]
  obtain ⟨ha,hb⟩ := ratFunc_eq_of_normalized_pair (r^n) (r.num^n) (r.denom^n)
    (r.monic_denom.pow _) (r.isCoprime_num_denom.pow) h
  rw [ha,hb,Polynomial.natDegree_pow,Polynomial.natDegree_pow,
    ← mul_max]

private theorem positiveHeight_nonconstant {x y : WeierstrassFuncField W}
    {h : (W.toAffine.baseChange (WeierstrassFuncField W)).Nonsingular x y}
    (hp : 0 < projHeight (Point.some x y h)) :
    ¬ ∃ c, x.u = RatFunc.C c := by
  rintro ⟨c,hc⟩
  simp [projHeight,hc] at hp

private def pairSubstitute (x y : WeierstrassFuncField W)
    (hxv : x.v=0) (hnc : ¬ ∃ c, x.u = RatFunc.C c)
    (hy : (W.toAffine.baseChange (WeierstrassFuncField W)).Equation x y) :
    WeierstrassFuncField W →ₐ[k] WeierstrassFuncField W := by
  let φ := rationalSubstitution x.u hnc
  let ρ : RatFunc k →+* WeierstrassFuncField W :=
    (WeierstrassFuncField.ofRatFunc (W₀:=W)).comp φ.toRingHom
  have hx : x = WeierstrassFuncField.ofRatFunc x.u := by
    apply WeierstrassFuncField.ext <;> simp [WeierstrassFuncField.ofRatFunc,hxv]
  have hX : ρ RatFunc.X = x := by
    change WeierstrassFuncField.ofRatFunc (rationalSubstitution x.u hnc RatFunc.X) = x
    rw [rationalSubstitution_X,← hx]
  have hC (c : k) : ρ (RatFunc.C c) = algebraMap k (WeierstrassFuncField W) c := by
    change WeierstrassFuncField.ofRatFunc (φ (algebraMap k (RatFunc k) c)) =
      algebraMap k (WeierstrassFuncField W) c
    rw [φ.commutes]
    rfl
  have hA : ρ (weierstrassRatA W) = algebraMap k _ W.a₁ * x + algebraMap k _ W.a₃ := by
    simp only [weierstrassRatA,weierstrassPolyA,map_add,map_mul,RatFunc.algebraMap_C,
      RatFunc.algebraMap_X,hX,hC]
  have hB : ρ (weierstrassRatB W) = x^3 + algebraMap k _ W.a₂*x^2+
      algebraMap k _ W.a₄*x+algebraMap k _ W.a₆ := by
    simp only [weierstrassRatB,weierstrassPolyB,map_add,map_mul,map_pow,RatFunc.algebraMap_C,
      RatFunc.algebraMap_X,hX,hC]
  have hyq : y^2 + ρ (weierstrassRatA W)*y = ρ (weierstrassRatB W) := by
    have h := ((W.toAffine.baseChange (WeierstrassFuncField W)).equation_iff x y).mp hy
    rw [hA,hB]
    change y^2 + algebraMap k _ W.a₁*x*y+algebraMap k _ W.a₃*y =
      x^3+algebraMap k _ W.a₂*x^2+algebraMap k _ W.a₄*x+algebraMap k _ W.a₆ at h
    linear_combination h
  exact
    { toFun := fun z => ρ z.u + ρ z.v*y
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intro a b; simp; ring
      map_mul' := by
        intro a b
        simp only [WeierstrassFuncField.mul_u,WeierstrassFuncField.mul_v,
          map_add,map_mul,map_sub]
        linear_combination -(ρ a.v*ρ b.v)*hyq
      commutes' := by intro c; simp only [WeierstrassFuncField.algebraMap_F_apply,
        map_zero,zero_mul,add_zero]; exact hC c }

private theorem pairSubstitute_zero_v (x y : WeierstrassFuncField W)
    (hxv : x.v=0) (hnc : ¬ ∃ c, x.u = RatFunc.C c)
    (hy : (W.toAffine.baseChange (WeierstrassFuncField W)).Equation x y)
    (z : WeierstrassFuncField W) (hz : z.v=0) :
    (pairSubstitute x y hxv hnc hy z).u = rationalSubstitution x.u hnc z.u := by
  simp [pairSubstitute,hz,WeierstrassFuncField.ofRatFunc]

private theorem functionPointEquation {x y : WeierstrassFuncField W}
    (h : (W.toAffine.baseChange (WeierstrassFuncField W)).Nonsingular x y) :
    (W.toAffine.baseChange (WeierstrassFuncField W)).Equation x y := h.1

private theorem point_some_eq_of_coords {F : Type*} [Field F]
    {C : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : C.Nonsingular x y} {h' : C.Nonsingular x' y'}
    (hx : x=x') (hy : y=y') : Point.some x y h=Point.some x' y' h' := by
  subst x'
  subst y'
  rfl

private theorem pairSubstitute_map_generic (x y : WeierstrassFuncField W)
    (hxv : x.v=0) (hnc : ¬ ∃ c, x.u = RatFunc.C c)
    (h : (W.toAffine.baseChange (WeierstrassFuncField W)).Nonsingular x y) :
    Point.map (W' := W.toAffine) (pairSubstitute x y hxv hnc (functionPointEquation h)) (genericPoint W) =
      Point.some x y h := by
  let f := pairSubstitute x y hxv hnc (functionPointEquation h)
  have hx : f ⟨RatFunc.X,0⟩=x := by
    apply WeierstrassFuncField.ext <;> simp [f,pairSubstitute,WeierstrassFuncField.ofRatFunc,hxv]
  have hy : f ⟨0,1⟩=y := by simp [f,pairSubstitute]
  change (Point.some (f ⟨RatFunc.X,0⟩) (f ⟨0,1⟩) _ : FPoint W) = Point.some x y h
  exact point_some_eq_of_coords hx hy

private theorem pairSubstitute_height (x y : WeierstrassFuncField W)
    (hxv : x.v=0) (hnc : ¬ ∃ c, x.u = RatFunc.C c)
    (h : (W.toAffine.baseChange (WeierstrassFuncField W)).Nonsingular x y)
    (P : FPoint W) (hP : IsAntiInvPoint P) :
    projHeight (Point.map (W' := W.toAffine) (pairSubstitute x y hxv hnc (functionPointEquation h)) P) =
      projHeight P * projHeight (Point.some x y h) := by
  rcases P with _ | ⟨u,v,huv⟩
  · change projHeight (0 : FPoint W) = projHeight (0 : FPoint W) * _
    simp
  · rw [Point.map_some]
    change max ((pairSubstitute x y hxv hnc (functionPointEquation h)) u).u.num.natDegree
      ((pairSubstitute x y hxv hnc (functionPointEquation h)) u).u.denom.natDegree = _
    rw [pairSubstitute_zero_v x y hxv hnc (functionPointEquation h) u (x_v_eq_zero_of_isAntiInvPoint hP)]
    exact rationalSubstitution_degree x.u u.u hnc

private theorem genericFrobenius_height [Finite k] (P : FPoint W) (hP : IsAntiInvPoint P) :
    projHeight (genericFrobenius W P) = Nat.card k * projHeight P := by
  letI := Fintype.ofFinite k
  rcases P with _ | ⟨x,y,h⟩
  · change projHeight (0 : FPoint W)=Nat.card k*projHeight (0 : FPoint W)
    simp
  · have hxv := x_v_eq_zero_of_isAntiInvPoint hP
    have hx : x = WeierstrassFuncField.ofRatFunc x.u := by
      apply WeierstrassFuncField.ext <;> simp [WeierstrassFuncField.ofRatFunc,hxv]
    change max (x^Fintype.card k).u.num.natDegree (x^Fintype.card k).u.denom.natDegree =
      Nat.card k * max x.u.num.natDegree x.u.denom.natDegree
    have hp : (x^Fintype.card k).u = x.u^Fintype.card k := by
      conv_lhs => rw [hx,← map_pow]
      rfl
    rw [hp,rationalDegree_pow,Nat.card_eq_fintype_card]


/-! The quadratic characteristic identity in the degree pairing. -/

private theorem isAntiInvPoint_genericFrobenius [Finite k]
    {P : FPoint W} (hP : IsAntiInvPoint P) :
    IsAntiInvPoint (genericFrobenius W P) := by
  letI := Fintype.ofFinite k
  let f := FiniteField.frobeniusAlgHom k (WeierstrassFuncField W)
  let σ := WeierstrassFuncField.hyperInvolution (W₀ := W)
  have hcomm : σ.toAlgHom.comp f = f.comp σ.toAlgHom := by
    ext z : 1
    change σ (z^Fintype.card k) = (σ z)^Fintype.card k
    exact map_pow σ z _
  change Point.map (W' := W.toAffine) σ.toAlgHom
    (Point.map (W' := W.toAffine) f P) = -Point.map (W' := W.toAffine) f P
  rw [Point.map_map,hcomm,← Point.map_map]
  change Point.map (W' := W.toAffine) σ.toAlgHom P = -P at hP
  rw [hP,map_neg]

private theorem heightPolar_frobenius [Finite k] {P Q : FPoint W}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) :
    heightPolar (genericFrobenius W P) (genericFrobenius W Q) =
      (Nat.card k : ℤ) * heightPolar P Q := by
  unfold heightPolar
  rw [← map_add,genericFrobenius_height (P+Q) (isAntiInvPoint_add hP hQ),
    genericFrobenius_height P hP,genericFrobenius_height Q hQ]
  push_cast
  ring

private theorem pairSubstitute_commutes_frobenius [Finite k]
    (f : WeierstrassFuncField W →ₐ[k] WeierstrassFuncField W) (P : FPoint W) :
    Point.map (W' := W.toAffine) f (genericFrobenius W P) =
      genericFrobenius W (Point.map (W' := W.toAffine) f P) := by
  letI := Fintype.ofFinite k
  let Φ := FiniteField.frobeniusAlgHom k (WeierstrassFuncField W)
  change Point.map (W' := W.toAffine) f (Point.map (W' := W.toAffine) Φ P) =
    Point.map (W' := W.toAffine) Φ (Point.map (W' := W.toAffine) f P)
  have hcomm : f.comp Φ=Φ.comp f := by
    ext z : 1
    change f (z^Fintype.card k) = (f z)^Fintype.card k
    exact map_pow f z _
  rw [Point.map_map,Point.map_map,hcomm]

private theorem height_Lang_square [Finite k] :
    let P := genericPoint W
    let Φ := genericFrobenius W
    projHeight (Φ (Φ P) - (2:ℤ) • Φ P + P) = (projHeight (Φ P-P))^2 := by
  dsimp only
  let P := genericPoint W
  let Φ := genericFrobenius W
  let S := Φ P-P
  obtain ⟨hP,hF,hPdeg,hFdeg,hLang⟩ := genericFrobHeightData W
  have hS : IsAntiInvPoint S := isAntiInvPoint_sub hF hP
  have hSdeg : projHeight S = Nat.card W.toAffine.Point := by
    change projHeight (Φ P-P) = _
    rw [show Φ P-P=-(P-Φ P) by abel,projHeight_neg]
    exact hLang
  have hpos : 0 < projHeight S := by
    rw [hSdeg]
    letI := Fintype.ofFinite k
    exact Nat.card_pos
  change projHeight (Φ (Φ P)-(2:ℤ) • Φ P+P)=(projHeight S)^2
  cases hSval : S with
  | zero => rw [hSval] at hpos; change 0<0 at hpos; omega
  | some x y h =>
    have hAnti : IsAntiInvPoint (Point.some x y h) := by simpa [hSval] using hS
    have hHeight : 0<projHeight (Point.some x y h) := by simpa [hSval] using hpos
    let hxv := x_v_eq_zero_of_isAntiInvPoint hAnti
    let hnc := positiveHeight_nonconstant hHeight
    let f := pairSubstitute x y hxv hnc (functionPointEquation h)
    let A := Point.map (W' := W.toAffine) f
    have hA : A P = S :=
      (pairSubstitute_map_generic x y hxv hnc h).trans hSval.symm
    have hAF : A (Φ P) = Φ S := by
      change Point.map (W' := W.toAffine) f (genericFrobenius W P) = Φ S
      rw [pairSubstitute_commutes_frobenius]
      change Φ (A P) = Φ S
      rw [hA]
    have hAA : A S = Φ (Φ P) - (2:ℤ) • Φ P+P := by
      calc A S = A (Φ P)-A P := map_sub A _ _
        _ = Φ S-S := by rw [hAF,hA]
        _ = _ := by dsimp [S]; rw [map_sub]; abel
    have hh := pairSubstitute_height x y hxv hnc h S
      hS
    change projHeight (A S) = projHeight S*projHeight (Point.some x y h) at hh
    rw [hAA,← hSval] at hh
    simpa [pow_two,hSval] using hh

private theorem heightPolar_genericFrobenius [Finite k] :
    heightPolar (genericPoint W) (genericFrobenius W (genericPoint W)) =
      (Nat.card k : ℤ)+1-Nat.card W.toAffine.Point := by
  let P := genericPoint W
  let F := genericFrobenius W P
  let q : ℤ := Nat.card k
  let t : ℤ := q+1-Nat.card W.toAffine.Point
  obtain ⟨hP,hF,hPdeg,hFdeg,hLang⟩ := genericFrobHeightData W
  have hPz : (projHeight P:ℤ)=1 := by exact_mod_cast hPdeg
  have hFz : (projHeight F:ℤ)=q := by
    change (projHeight (genericFrobenius W (genericPoint W)):ℤ)=(Nat.card k:ℤ)
    rw [hFdeg]
  change heightPolar P F=t
  have hh := projHeight_parallelogram hP hF
  have hsum : (projHeight (P+F):ℤ)+(projHeight (P-F):ℤ)=
      2*(projHeight P:ℤ)+2*(projHeight F:ℤ) := by exact_mod_cast hh
  have hm : (projHeight (P-F):ℤ) = Nat.card W.toAffine.Point := by exact_mod_cast hLang
  unfold heightPolar
  rw [hPz,hFz,hm] at hsum
  dsimp [t]
  linarith

private theorem frobenius_characteristic_height [Finite k] :
    let P := genericPoint W
    let Φ := genericFrobenius W
    let q : ℤ := Nat.card k
    let t : ℤ := q+1-Nat.card W.toAffine.Point
    projHeight (Φ (Φ P)-t • Φ P+q • P)=0 := by
  dsimp only
  let P := genericPoint W
  let Φ := genericFrobenius W
  let q : ℤ := Nat.card k
  let t : ℤ := q+1-Nat.card W.toAffine.Point
  let F := Φ P
  let G := Φ F
  obtain ⟨hP,hF,hPdeg,hFdeg,hLang⟩ := genericFrobHeightData W
  have hG : IsAntiInvPoint G := isAntiInvPoint_genericFrobenius hF
  have hPz : (projHeight P:ℤ)=1 := by exact_mod_cast hPdeg
  have hFz : (projHeight F:ℤ)=q := by
    change (projHeight (genericFrobenius W (genericPoint W)):ℤ)=(Nat.card k:ℤ)
    rw [hFdeg]
  have hGz : (projHeight G:ℤ)=q^2 := by
    change (projHeight (Φ F):ℤ)=q^2
    rw [genericFrobenius_height F hF,hFdeg]
    push_cast
    dsimp [q]
    ring
  have hPF : heightPolar P F=t := heightPolar_genericFrobenius (W:=W)
  have hFG : heightPolar F G=q*t := by
    change heightPolar (genericFrobenius W P) (genericFrobenius W F)=_
    rw [heightPolar_frobenius hP hF,hPF]
  have hSdeg : (projHeight (F-P):ℤ)=q+1-t := by
    rw [show F-P=-(P-F) by abel,projHeight_neg]
    dsimp [t]
    rw [sub_sub_cancel]
    exact_mod_cast hLang
  have hsq := height_Lang_square (W:=W)
  dsimp only at hsq
  change projHeight (G-(2:ℤ) • F+P)=(projHeight (F-P))^2 at hsq
  have hsqz : (projHeight (G-(2:ℤ) • F+P):ℤ)=(q+1-t)^2 := by
    rw [hsq]
    push_cast
    rw [hSdeg]
  have hformula (a b c : ℤ) :
      (projHeight (a • G+b • F+c • P):ℤ) =
        a^2*q^2+b^2*q+c^2+a*b*(q*t)+a*c*heightPolar G P+b*c*t := by
    have hA := isAntiInvPoint_zsmul hG a
    have hB := isAntiInvPoint_zsmul hF b
    have hC := isAntiInvPoint_zsmul hP c
    have hh₁ := projHeight_quadratic hG hF a b
    change (projHeight (a • G+b • F):ℤ)=
      a^2*projHeight G+a*b*heightPolar G F+b^2*projHeight F at hh₁
    have hh₂ := projHeight_quadratic (isAntiInvPoint_add hA hB) hP 1 c
    simp only [one_zsmul,one_pow,one_mul] at hh₂
    change (projHeight (a • G+b • F+c • P):ℤ) =
      projHeight (a • G+b • F)+c*heightPolar (a • G+b • F) P+c^2*projHeight P at hh₂
    rw [hh₂,hh₁,heightPolar_add_left hA hB hP,
      heightPolar_zsmul_left hG hP,heightPolar_zsmul_left hF hP,hGz,hFz,hPz]
    change _ = _
    have hGF : heightPolar G F = q*t := (heightPolar_comm G F).trans hFG
    have hFP : heightPolar F P = t := (heightPolar_comm F P).trans hPF
    change (a^2*q^2+a*b*heightPolar G F+b^2*q)+
      c*(a*heightPolar G P+b*heightPolar F P)+c^2*1=_
    rw [hGF,hFP]
    ring
  have hGP : heightPolar G P=t^2-2*q := by
    have hh := hformula 1 (-2) 1
    rw [show (1:ℤ) • G+(-2:ℤ) • F+(1:ℤ) • P=G-(2:ℤ) • F+P by abel] at hh
    rw [hsqz] at hh
    nlinarith
  have hh := hformula 1 (-t) q
  rw [hGP] at hh
  have hz : (projHeight (G-t • F+q • P):ℤ)=0 := by
    rw [show G-t • F+q • P=(1:ℤ) • G+(-t) • F+q • P by simp [sub_eq_add_neg],hh]
    ring
  change projHeight (G-t • F+q • P)=0
  exact Nat.cast_eq_zero.mp hz


/-! Coefficient extension preserves all normalized coordinate degrees. -/

private abbrev coefficientRatMap (L : Type*) [Field L] [Algebra k L] :
    RatFunc k →+* RatFunc L :=
  coefficientMap (algebraMap k L)

private theorem coefficientRatMap_apply (L : Type*) [Field L] [Algebra k L]
    (x : RatFunc k) :
    coefficientRatMap L x =
      algebraMap _ _ (x.num.map (algebraMap k L)) /
        algebraMap _ _ (x.denom.map (algebraMap k L)) := by
  exact RatFunc.map_apply (Polynomial.mapRingHom (algebraMap k L)) (mapNonzero (algebraMap k L)) x

private theorem coefficientRatMap_X (L : Type*) [Field L] [Algebra k L] :
    coefficientRatMap L (RatFunc.X : RatFunc k)=RatFunc.X := by
  change coefficientMap (algebraMap k L) (algebraMap k[X] (RatFunc k) X) =
    algebraMap L[X] (RatFunc L) X
  rw [coefficientMap_polynomial,Polynomial.map_X]

private theorem coefficientRatMap_degree (L : Type*) [Field L] [Algebra k L]
    (x : RatFunc k) :
    max (coefficientRatMap L x).num.natDegree (coefficientRatMap L x).denom.natDegree =
      max x.num.natDegree x.denom.natDegree := by
  let f := Polynomial.mapRingHom (algebraMap k L)
  have hcop : IsCoprime (x.num.map (algebraMap k L)) (x.denom.map (algebraMap k L)) :=
    x.isCoprime_num_denom.map f
  obtain ⟨hp,hq⟩ := ratFunc_eq_of_normalized_pair (coefficientRatMap L x)
    (x.num.map (algebraMap k L)) (x.denom.map (algebraMap k L))
    (x.monic_denom.map _) hcop (coefficientRatMap_apply L x)
  rw [hp,hq,Polynomial.natDegree_map,Polynomial.natDegree_map]

private def coefficientFuncMap (L : Type*) [Field L] [Algebra k L] :
    WeierstrassFuncField W →+* WeierstrassFuncField (W.baseChange L) := by
  let φ := coefficientRatMap (k:=k) L
  have hC (c : k) : φ (RatFunc.C c) = RatFunc.C (algebraMap k L c) := by
    change coefficientMap (algebraMap k L) (algebraMap k (RatFunc k) c) =
      algebraMap L (RatFunc L) (algebraMap k L c)
    exact coefficientMap_const (algebraMap k L) c
  have hX : φ RatFunc.X = RatFunc.X := coefficientRatMap_X L
  have hA : φ (weierstrassRatA W)=weierstrassRatA (W.baseChange L) := by
    simp [weierstrassRatA,weierstrassPolyA,map_add,map_mul,hC,hX,WeierstrassCurve.baseChange]
  have hB : φ (weierstrassRatB W)=weierstrassRatB (W.baseChange L) := by
    simp [weierstrassRatB,weierstrassPolyB,map_add,map_mul,map_pow,hC,hX,
      WeierstrassCurve.baseChange]
  exact
    { toFun := fun z => ⟨φ z.u,φ z.v⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp
      map_add' := by intro a b; ext <;> simp
      map_mul' := by intro a b; ext <;> simp [hA,hB,map_mul,map_add,map_sub] }

private def coefficientPointMap (L : Type*) [Field L] [Algebra k L] :
    FPoint W →+ FPoint (W.baseChange L) := by
  let T := WeierstrassFuncField (W.baseChange L)
  letI : Algebra k T := ((algebraMap L T).comp (algebraMap k L)).toAlgebra
  letI : IsScalarTower k L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : WeierstrassFuncField W →ₐ[k] T :=
    { coefficientFuncMap (W:=W) L with
      commutes' := by
        intro c
        apply WeierstrassFuncField.ext
        · change coefficientMap (algebraMap k L) (algebraMap k (RatFunc k) c) =
            algebraMap L (RatFunc L) (algebraMap k L c)
          exact coefficientMap_const (algebraMap k L) c
        · change coefficientMap (algebraMap k L) 0 = 0
          exact map_zero _ }
  exact Point.map (W' := W.toAffine) φ

private theorem coefficientPointMap_height (L : Type*) [Field L] [Algebra k L]
    (P : FPoint W) :
    projHeight (coefficientPointMap L P)=projHeight P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change max (coefficientRatMap L x.u).num.natDegree (coefficientRatMap L x.u).denom.natDegree = _
    exact coefficientRatMap_degree L x.u

private theorem coefficientPointMap_generic (L : Type*) [Field L] [Algebra k L] :
    coefficientPointMap L (genericPoint W) = genericPoint (W.baseChange L) := by
  let T := WeierstrassFuncField (W.baseChange L)
  change (Point.some (⟨coefficientRatMap L RatFunc.X,coefficientRatMap L 0⟩ : T)
    (⟨coefficientRatMap L 0,coefficientRatMap L 1⟩ : T) _ : FPoint (W.baseChange L)) =
    Point.some (⟨RatFunc.X,0⟩ : T) (⟨0,1⟩ : T) _
  simp only [map_zero,map_one,coefficientRatMap_X]

private def iterFrobenius [Finite k] (n : ℕ) : FPoint W →+ FPoint W :=
  Nat.rec (AddMonoidHom.id _) (fun _ f => (genericFrobenius W).comp f) n

private theorem iterFrobenius_succ [Finite k] (n : ℕ) (P : FPoint W) :
    iterFrobenius (n+1) P = genericFrobenius W (iterFrobenius n P) := rfl

private theorem iterFrobenius_some [Finite k] (n : ℕ)
    (x y : WeierstrassFuncField W)
    (h : (W.toAffine.baseChange (WeierstrassFuncField W)).Nonsingular x y) :
    ∃ h', iterFrobenius n (Point.some x y h) =
      Point.some (x^(Nat.card k)^n) (y^(Nat.card k)^n) h' := by
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  induction n with
  | zero => simpa using ⟨h,rfl⟩
  | succ n ih =>
    obtain ⟨hn,ha⟩ := ih
    rw [iterFrobenius_succ,ha]
    let f := FiniteField.frobeniusAlgHom k (WeierstrassFuncField W)
    have hnew : (W.toAffine.baseChange (WeierstrassFuncField W)).Nonsingular
        ((x^Fintype.card k^n)^Fintype.card k) ((y^Fintype.card k^n)^Fintype.card k) :=
      (W.toAffine.baseChange_nonsingular f.injective ..).mpr hn
    have hnew' : (W.toAffine.baseChange (WeierstrassFuncField W)).Nonsingular
        (x^Fintype.card k^(n+1)) (y^Fintype.card k^(n+1)) := by
      simpa only [← pow_mul,← pow_succ] using hnew
    refine ⟨hnew',?_⟩
    change Point.some ((x^Fintype.card k^n)^Fintype.card k)
      ((y^Fintype.card k^n)^Fintype.card k) _ = _
    simp only [← pow_mul,← pow_succ]

private theorem coefficientPointMap_iterFrobenius_generic
    [Finite k] (L : Type*) [Field L] [Finite L] [Algebra k L]
    (n : ℕ) (hcard : Nat.card L=(Nat.card k)^n) :
    coefficientPointMap L (iterFrobenius n (genericPoint W)) =
      genericFrobenius (W.baseChange L) (genericPoint (W.baseChange L)) := by
  letI := Fintype.ofFinite L
  let x : WeierstrassFuncField W := ⟨RatFunc.X,0⟩
  let y : WeierstrassFuncField W := ⟨0,1⟩
  obtain ⟨h,hh⟩ := iterFrobenius_some n x y
    (((W.map (algebraMap k (WeierstrassFuncField W))).toAffine.equation_iff_nonsingular).mp
      (genericEquation W))
  change iterFrobenius n (genericPoint W) = _ at hh
  rw [hh]
  let T := WeierstrassFuncField (W.baseChange L)
  let f := coefficientFuncMap (W:=W) L
  change Point.some (f (x^(Nat.card k)^n)) (f (y^(Nat.card k)^n)) _ =
    _
  have hfx : f x = (⟨RatFunc.X,0⟩ : T) := by
    ext <;> simp [f,x,coefficientFuncMap,coefficientRatMap_X]
  have hfy : f y = (⟨0,1⟩ : T) := by
    ext <;> simp [f,y,coefficientFuncMap]
  have hn := (Nat.card_eq_fintype_card (α:=L)).symm.trans hcard
  have hx : f (x^(Nat.card k)^n)=(⟨RatFunc.X,0⟩ : T)^Fintype.card L := by
    rw [map_pow,hfx,hn]
  have hy : f (y^(Nat.card k)^n)=(⟨0,1⟩ : T)^Fintype.card L := by
    rw [map_pow,hfy,hn]
  change (Point.some (f (x^(Nat.card k)^n)) (f (y^(Nat.card k)^n)) _ :
    FPoint (W.baseChange L)) =
      Point.some ((⟨RatFunc.X,0⟩ : T)^Fintype.card L)
        ((⟨0,1⟩ : T)^Fintype.card L) _
  exact point_some_eq_of_coords hx hy


/-! Trace recurrence and actual point counts over all finite extensions. -/

private theorem iterFrobenius_anti [Finite k] (n : ℕ) {P : FPoint W} (hP : IsAntiInvPoint P) :
    IsAntiInvPoint (iterFrobenius n P) := by
  induction n with
  | zero => exact hP
  | succ n ih => rw [iterFrobenius_succ]; exact isAntiInvPoint_genericFrobenius ih

private theorem iterFrobenius_height [Finite k] (n : ℕ) (P : FPoint W)
    (hP : IsAntiInvPoint P) :
    projHeight (iterFrobenius n P)=(Nat.card k)^n*projHeight P := by
  induction n with
  | zero => simp [iterFrobenius]
  | succ n ih =>
    rw [iterFrobenius_succ,genericFrobenius_height _ (iterFrobenius_anti n hP),ih,pow_succ']
    ring

private theorem iterFrobenius_comm [Finite k] (n : ℕ) (P : FPoint W) :
    iterFrobenius n (genericFrobenius W P)=genericFrobenius W (iterFrobenius n P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterFrobenius_succ,iterFrobenius_succ,ih]

/-- The power sums of the two roots of X²−tX+q, integrally defined
without making a choice of an algebraic closure or roots. -/
def frobeniusTracePower (q t : ℤ) (n : ℕ) : ℤ :=
  (Polynomial.dickson 1 q n).eval t

@[simp] theorem frobeniusTracePower_zero (q t : ℤ) : frobeniusTracePower q t 0=2 := by
  norm_num [frobeniusTracePower]

@[simp] theorem frobeniusTracePower_one (q t : ℤ) : frobeniusTracePower q t 1=t := by
  simp [frobeniusTracePower]

@[simp] theorem frobeniusTracePower_add_two (q t : ℤ) (n : ℕ) :
    frobeniusTracePower q t (n+2)=t*frobeniusTracePower q t (n+1)-q*frobeniusTracePower q t n := by
  simp [frobeniusTracePower,Polynomial.dickson_add_two]

private theorem heightPolar_iterFrobenius_generic [Finite k] (n : ℕ) :
    let P := genericPoint W
    let q : ℤ := Nat.card k
    let t : ℤ := q+1-Nat.card W.toAffine.Point
    heightPolar (iterFrobenius n P) P=frobeniusTracePower q t n := by
  dsimp only
  let P := genericPoint W
  let Φ := genericFrobenius W
  let q : ℤ := Nat.card k
  let t : ℤ := q+1-Nat.card W.toAffine.Point
  obtain ⟨hP,hF,hPdeg,_,_⟩ := genericFrobHeightData W
  have hPz : (projHeight P:ℤ)=1 := by exact_mod_cast hPdeg
  have hFP : heightPolar (Φ P) P=t := by
    rw [heightPolar_comm]
    exact heightPolar_genericFrobenius (W:=W)
  let D := Φ (Φ P)-t • Φ P+q • P
  have hzero : projHeight D=0 := frobenius_characteristic_height (W:=W)
  have hD : IsAntiInvPoint D := isAntiInvPoint_add
    (isAntiInvPoint_sub (isAntiInvPoint_genericFrobenius hF) (isAntiInvPoint_zsmul hF t))
    (isAntiInvPoint_zsmul hP q)
  let a : ℕ → ℤ := fun j => heightPolar (iterFrobenius j P) P
  have hrec (j : ℕ) : a (j+2)=t*a (j+1)-q*a j := by
    have hz := heightPolar_eq_zero_of_height_zero (iterFrobenius_anti j hD) hP
      (by rw [iterFrobenius_height j D hD,hzero,mul_zero])
    have hiter : iterFrobenius j D=iterFrobenius (j+2) P -
        t • iterFrobenius (j+1) P + q • iterFrobenius j P := by
      dsimp [D,Φ]
      simp only [map_add,map_sub,map_zsmul,iterFrobenius_comm,iterFrobenius_succ]
    rw [hiter,sub_eq_add_neg,heightPolar_add_left
      (isAntiInvPoint_add (iterFrobenius_anti (j+2) hP)
        (isAntiInvPoint_neg (isAntiInvPoint_zsmul (iterFrobenius_anti (j+1) hP) t)))
      (isAntiInvPoint_zsmul (iterFrobenius_anti j hP) q) hP,
      heightPolar_add_left (iterFrobenius_anti (j+2) hP)
        (isAntiInvPoint_neg (isAntiInvPoint_zsmul (iterFrobenius_anti (j+1) hP) t)) hP,
      heightPolar_neg_left (isAntiInvPoint_zsmul (iterFrobenius_anti (j+1) hP) t) hP,
      heightPolar_zsmul_left (iterFrobenius_anti (j+1) hP) hP,
      heightPolar_zsmul_left (iterFrobenius_anti j hP) hP] at hz
    dsimp [a]
    linarith
  have hbase : a 0=2 := by
    change heightPolar P P=2
    unfold heightPolar
    rw [← two_zsmul P,projHeight_zsmul_int hP,hPz]
    norm_num
  change a n = frobeniusTracePower q t n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simpa using hbase
    · calc a 1 = t := by
            change heightPolar (Φ P) P=t
            exact hFP
          _ = frobeniusTracePower q t 1 := (frobeniusTracePower_one q t).symm
    · rw [hrec,frobeniusTracePower_add_two,ih (n+1) (by omega),ih n (by omega)]

/-- Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
V.2.3.1(a), point-count formula: the count over every finite extension is governed
by the integral characteristic-root power sums of the original curve. -/
theorem finiteField_pointCount_eq_frobeniusTracePower
    [Finite k] (W : WeierstrassCurve k) [W.IsElliptic]
    (L : Type*) [Field L] [Finite L] [Algebra k L] :
    (Nat.card (W.baseChange L).toAffine.Point : ℤ) =
      (Nat.card L : ℤ)+1-frobeniusTracePower (Nat.card k)
        ((Nat.card k : ℤ)+1-Nat.card W.toAffine.Point) (Module.finrank k L) := by
  let n := Module.finrank k L
  let P := genericPoint W
  let F := iterFrobenius n P
  letI : Fintype k := Fintype.ofFinite k
  letI : Fintype L := Fintype.ofFinite L
  have hcard : Nat.card L=(Nat.card k)^n := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank (K := k) (V := L)
  obtain ⟨hP,_,hPdeg,_,_⟩ := genericFrobHeightData W
  have hF : IsAntiInvPoint F := iterFrobenius_anti n hP
  have hFdeg : projHeight F=Nat.card L := by
    rw [iterFrobenius_height n P hP,hPdeg,mul_one,hcard]
  have htransport : coefficientPointMap L (P-F) =
      genericPoint (W.baseChange L)-genericFrobenius (W.baseChange L)
        (genericPoint (W.baseChange L)) := by
    rw [map_sub,coefficientPointMap_generic,coefficientPointMap_iterFrobenius_generic L n hcard]
  obtain ⟨_,_,_,_,hLang⟩ := genericFrobHeightData (W.baseChange L)
  have hminus : projHeight (P-F)=Nat.card (W.baseChange L).toAffine.Point := by
    rw [← coefficientPointMap_height L (P-F),htransport]
    exact hLang
  have ht := heightPolar_iterFrobenius_generic (W:=W) n
  dsimp only at ht
  change heightPolar F P=_ at ht
  have hh := projHeight_parallelogram hP hF
  have hsum : (projHeight (P+F):ℤ)+(projHeight (P-F):ℤ)=
        2*(projHeight P:ℤ)+2*(projHeight F:ℤ) := by exact_mod_cast hh
  rw [heightPolar_comm] at ht
  unfold heightPolar at ht
  have hPz : (projHeight P:ℤ)=1 := by exact_mod_cast hPdeg
  have hFz : (projHeight F:ℤ)=Nat.card L := by exact_mod_cast hFdeg
  have hm : (projHeight (P-F):ℤ)=Nat.card (W.baseChange L).toAffine.Point := by exact_mod_cast hminus
  rw [hPz,hFz,hm] at hsum
  rw [hPz,hFz] at ht
  linarith


/-- The recurrence is the power-sum sequence of any two roots with
the specified sum and product. This includes repeated roots and
applies, in particular, to the genuine complex local Euler roots. -/
theorem frobeniusTracePower_eq_pow_add {R : Type*} [CommRing R]
    (q t : ℤ) (α β : R) (hs : α+β=t) (hp : α*β=q) (n : ℕ) :
    (frobeniusTracePower q t n : R)=α^n+β^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · norm_num
    · simpa using hs.symm
    · rw [frobeniusTracePower_add_two]
      push_cast
      rw [ih (n+1) (by omega),ih n (by omega),← hs,← hp]
      simp only [pow_succ]
      ring

/-- The characteristic-root version of the point-count formula,
with the actual base and extension finite fields. -/
theorem finiteField_pointCount_eq_rootSum
    [Finite k] (W : WeierstrassCurve k) [W.IsElliptic]
    (L : Type*) [Field L] [Finite L] [Algebra k L]
    {R : Type*} [CommRing R] (α β : R)
    (hs : α+β=((Nat.card k : ℤ)+1-Nat.card W.toAffine.Point : ℤ))
    (hp : α*β=(Nat.card k : ℤ)) :
    (Nat.card (W.baseChange L).toAffine.Point : R) =
      (Nat.card L : R)+1-α^(Module.finrank k L)-β^(Module.finrank k L) := by
  have h := congrArg (Int.castRingHom R) (finiteField_pointCount_eq_frobeniusTracePower W L)
  simp only [Int.coe_castRingHom] at h
  push_cast at h
  rw [frobeniusTracePower_eq_pow_add _ _ α β hs hp] at h
  linear_combination h


/-- Silverman V.2.3.1(a), including the complex conjugacy and exact
moduli of the characteristic roots and the point counts over every
finite extension. Repeated roots are allowed. -/
theorem finiteField_frobenius_roots [Finite k] (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ α β : ℂ,
      α+β=((Nat.card k : ℤ)+1-Nat.card W.toAffine.Point : ℤ) ∧
      α*β=(Nat.card k : ℂ) ∧
      β=starRingEnd ℂ α ∧
      ‖α‖=Real.sqrt (Nat.card k : ℝ) ∧
      ‖β‖=Real.sqrt (Nat.card k : ℝ) ∧
      ∀ (L : Type*) [Field L] [Finite L] [Algebra k L],
        (Nat.card (W.baseChange L).toAffine.Point : ℂ) =
          (Nat.card L : ℂ)+1-α^(Module.finrank k L)-β^(Module.finrank k L) := by
  let q : ℤ := Nat.card k
  let t : ℤ := q+1-Nat.card W.toAffine.Point
  have hInt : t^2≤4*q := hasse_bound_finiteField W
  have hh : (t : ℝ)^2≤4*(q : ℝ) := by exact_mod_cast hInt
  obtain ⟨α,β,hs,hp,hc,ha,hb⟩ :=
    TruthMines.Core.Algebra.Polynomial.exists_conjugate_quadratic_roots
      (t : ℝ) (q : ℝ) hh
  have hs' : α+β=(t:ℂ) := by exact_mod_cast hs
  have hp' : α*β=(q:ℂ) := by exact_mod_cast hp
  refine ⟨α,β,hs',?_,hc,?_,?_,?_⟩
  · simpa [q] using hp'
  · simpa [q] using ha
  · simpa [q] using hb
  · intro L _ _ _
    exact finiteField_pointCount_eq_rootSum W L α β hs' hp'

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
