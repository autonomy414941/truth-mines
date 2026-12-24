module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.GeometricTrace
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Geometric multiplication is surjective

Over an algebraically closed characteristic-zero field, use a Laurent witness,
Chevalley specialization of its finite affine trace, and the resulting cofinite image.
This is the pointwise multiplication assertion of Silverman, III.4.2.
-/

section
open Polynomial PrimeSpectrum

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

private theorem basicOpen_subset_range_of_injective
    {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    (f : R →+* A) (hf : Function.Injective f) (hfp : f.FinitePresentation) :
    ∃ r : R, r ≠ 0 ∧ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆
      Set.range (PrimeSpectrum.comap f) := by
  let oR : PrimeSpectrum R := ⟨⊥,Ideal.isPrime_bot⟩
  let oA : PrimeSpectrum A := ⟨⊥,Ideal.isPrime_bot⟩
  have hoe : PrimeSpectrum.comap f oA = oR := by
    ext r
    change f r ∈ (⊥ : Ideal A) ↔ r ∈ (⊥ : Ideal R)
    simp only [Ideal.mem_bot]
    exact ⟨fun h => hf (h.trans (map_zero f).symm), fun h => h.symm ▸ map_zero f⟩
  have ho : oR ∈ Set.range (PrimeSpectrum.comap f) := ⟨oA,hoe⟩
  obtain ⟨V,hV⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2
    (PrimeSpectrum.isConstructible_range_comap hfp)
  rw [← hV] at ho
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at ho
  obtain ⟨C,hC,ho⟩ := ho
  change oR ∈ zeroLocus (Set.range C.g) ∧ oR ∉ zeroLocus {C.f} at ho
  have heng (i : Fin C.n) : C.g i = 0 := Ideal.mem_bot.1 (ho.1 ⟨i,rfl⟩)
  refine ⟨C.f, ?_, ?_⟩
  · intro hc
    apply ho.2
    rintro r ⟨rfl⟩
    exact Ideal.mem_bot.2 hc
  · intro x hx
    rw [← hV]
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]
    refine ⟨C,hC,?_,?_⟩
    · rintro y ⟨i,rfl⟩
      rw [heng i]
      exact x.asIdeal.zero_mem
    · simpa only [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.mem_compl_iff] using hx

public theorem finite_exceptional_specializations
    {F A : Type*} [Field F] [IsAlgClosed F] [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A]
    (f : F[X] →ₐ[F] A) (hf : Function.Injective f) :
    ∃ p : F[X], p ≠ 0 ∧ ∀ x : F, p.eval x ≠ 0 →
      ∃ q : A →ₐ[F] F, q (f X) = x := by
  have hcomp : f.toRingHom.comp Polynomial.C = algebraMap F A :=
    RingHom.ext fun x => f.commutes x
  have hp : f.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_comp_finiteType (Polynomial.C : F →+* F[X])
    · rw [hcomp, RingHom.finitePresentation_algebraMap]
      exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
    · change (algebraMap F F[X]).FiniteType
      exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨p,hn,hs⟩ := basicOpen_subset_range_of_injective f.toRingHom hf hp
  refine ⟨p,hn,fun x hx => ?_⟩
  let M := RingHom.ker (Polynomial.evalRingHom x)
  have hm : M.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun a : F => ⟨C a,eval_C⟩)
  let a : PrimeSpectrum F[X] := ⟨M,hm.isPrime⟩
  have ha : a ∈ (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum F[X])) := by
    change p ∉ M
    exact hx
  obtain ⟨b,hb⟩ := hs ha
  obtain ⟨N,hN,hbN⟩ := b.asIdeal.exists_le_maximal b.isPrime.ne_top
  have he : M = N.comap f.toRingHom := by
    apply hm.eq_of_le (Ideal.comap_ne_top f.toRingHom hN.ne_top)
    have hb' : b.asIdeal.comap f.toRingHom = M := congrArg PrimeSpectrum.asIdeal hb
    rw [← hb']
    exact Ideal.comap_mono hbN
  have : N.IsMaximal := hN
  let _ : Field (A ⧸ N) := Ideal.Quotient.field N
  have := finite_of_finite_type_of_isJacobsonRing F (A ⧸ N)
  let e : F ≃ₐ[F] A ⧸ N := AlgEquiv.ofBijective (Algebra.ofId F (A ⧸ N))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F N), ?_⟩
  apply e.injective
  change e (e.symm (Ideal.Quotient.mk N (f X))) = e x
  rw [e.apply_symm_apply]
  change Ideal.Quotient.mk N (f X) = algebraMap F (A ⧸ N) x
  have hxm : X - C x ∈ M := by
    change (X - C x).eval x = 0
    simp
  have hxn : f (X - C x) ∈ N := by
    change X - C x ∈ N.comap f.toRingHom
    rw [← he]
    exact hxm
  have hz := (Ideal.Quotient.eq_zero_iff_mem).2 hxn
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz.trans (congrArg (Ideal.Quotient.mk N) (f.commutes x))


end TruthMines.Core.NumberTheory.EllipticArithmetic
end

section
namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

private theorem subgroup_of_finite_compl {M : Type*} [AddGroup M] [Infinite M]
    (H : AddSubgroup M) (h : ((H : Set M)ᶜ).Finite) : H = ⊤ := by
  apply top_unique
  intro a _
  have hinj : Function.Injective (fun z : M => a - z) := by
    intro x y hxy
    exact (Equiv.subLeft a).injective hxy
  have hf : ((fun z : M => a-z) ⁻¹' (H : Set M)ᶜ).Finite :=
    Set.Finite.preimage hinj.injOn h
  obtain ⟨z,hz⟩ := (h.union hf).exists_notMem
  have h₁ : z ∈ H := by
    by_contra hn
    exact hz (Or.inl hn)
  have h₂ : a-z ∈ H := by
    by_contra hn
    exact hz (Or.inr hn)
  simpa only [sub_add_cancel] using H.add_mem h₂ h₁

section

variable {F : Type*} [Field F] [IsAlgClosed F] [Infinite F] [DecidableEq F]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]

omit [Infinite F] [DecidableEq F] in
public theorem point_of_given_x (x : F) : ∃ y : F, W.Nonsingular x y := by
  let p : F[X] := X^2 + C (W.a₁*x+W.a₃)*X - C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
  have hc : p.coeff 2 = 1 := by
    simp only [p, coeff_sub, coeff_add, coeff_X_pow_self, coeff_mul_X, coeff_C,
      Nat.reduceEqDiff, ite_false, add_zero, sub_zero]
  have hd : p.degree ≠ 0 := by
    intro h
    have hlt : p.degree < 2 := by rw [h]; norm_num
    rw [Polynomial.coeff_eq_zero_of_degree_lt hlt] at hc
    exact zero_ne_one hc
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p hd
  refine ⟨y, W.equation_iff_nonsingular.1 ((W.equation_iff' x y).2 ?_)⟩
  change p.eval y = 0 at hy
  simp only [p, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  linear_combination hy

omit [DecidableEq F] in
private theorem infinite_points : Infinite W.Point := by
  let xCoord : W.Point → F := fun P => P.xRep 0
  refine Infinite.of_surjective xCoord ?_
  intro x
  obtain ⟨y,hy⟩ := point_of_given_x W x
  exact ⟨Point.some x y hy,rfl⟩

omit [IsAlgClosed F] [Infinite F] [DecidableEq F] [W.IsElliptic] in
public theorem finite_xRep_fiber (r : Fin 2 → F) :
    (Point.xRep (W' := W) ⁻¹' {r}).Finite := by
  by_cases h : ∃ P : W.Point, P.xRep = r
  · obtain ⟨P,hP⟩ := h
    refine ((Set.finite_singleton (-P)).insert P).subset ?_
    intro Q hQ
    have he : Q.xRep = P.xRep := (Set.mem_singleton_iff.mp hQ).trans hP.symm
    exact Set.mem_insert_iff.mpr (Point.eq_or_eq_neg_of_xRep_eq_xRep he)
  · exact Set.finite_empty.subset (fun Q hQ => (h ⟨Q,Set.mem_singleton_iff.mp hQ⟩).elim)

/-- Any group endomorphism of `W(F)` over an infinite algebraically closed field whose image
hits all but finitely many affine abscissae is surjective: its image is an additive subgroup
stable under negation, so both points over every non-exceptional abscissa lie in the image. -/
public theorem hom_surjective_of_cofinite_x_image (fn : W.Point →+ W.Point)
    {S : Set F} (hS : S.Finite)
    (h : ∀ x ∉ S, ∃ P : W.Point, (fn P).xRep = ![x, 1]) :
    Function.Surjective fn := by
  have : Infinite W.Point := infinite_points W
  let H := fn.range
  let T : Set (Fin 2 → F) := (fun x => ![x,1]) '' S
  have hT : T.Finite := hS.image _
  have hf : (Point.xRep (W' := W) ⁻¹' T).Finite :=
    hT.preimage' fun z _ => finite_xRep_fiber W z
  have hc : ((H : Set W.Point)ᶜ).Finite := hf.subset (by
    intro P hP
    cases P with
    | zero => exact (hP H.zero_mem).elim
    | some x y hy =>
        by_cases hx : x ∈ S
        · exact ⟨x,hx,rfl⟩
        · obtain ⟨Q,hQ⟩ := h x hx
          have hq : fn Q ∈ H := ⟨Q,rfl⟩
          have he : (Point.some x y hy).xRep = (fn Q).xRep := hQ.symm
          rcases Point.eq_or_eq_neg_of_xRep_eq_xRep he with he | he
          · exact (hP (he.symm ▸ hq)).elim
          · exact (hP (he.symm ▸ H.neg_mem hq)).elim)
  have ht := subgroup_of_finite_compl H hc
  intro P
  have hp : P ∈ H := ht.symm ▸ AddSubgroup.mem_top P
  exact (show ∃ Q, fn Q = P from hp)

/-- It suffices to show that multiplication hits all but finitely many affine
abscissae: the image is a subgroup stable under negation, so both points over
each of those abscissae are already in the image. -/
private theorem nsmul_surjective_of_cofinite_x_image (n : ℕ) {S : Set F} (hS : S.Finite)
    (h : ∀ x ∉ S, ∃ P : W.Point, (n • P).xRep = ![x, 1]) :
    Function.Surjective (fun P : W.Point => n • P) :=
  hom_surjective_of_cofinite_x_image W
    { toFun := fun P => n • P
      map_zero' := nsmul_zero n
      map_add' := fun P Q => nsmul_add P Q n } hS h

end


end TruthMines.Core.NumberTheory.EllipticArithmetic
end

section
open WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {R F : Type*} [CommRing R] [Field F] [DecidableEq F]

public structure ChartCoordinates (W : WeierstrassCurve.Affine R) where
  x : R
  y : R
  equation : W.Equation x y

@[expose] public def tangentDen (W : WeierstrassCurve.Affine R) (x y : R) : R :=
  y - W.negY x y

@[expose] public def tangentNum (W : WeierstrassCurve.Affine R) (x y : R) : R :=
  3*x^2+2*W.a₂*x+W.a₄-W.a₁*y

@[expose] public def ChartCoordinates.specialize {W : WeierstrassCurve.Affine R} (f : R →+* F)
    [(W.map f).IsElliptic] (P : ChartCoordinates W) : (W.map f).Point :=
  Point.mk <| P.equation.map f

public structure ChartSum {W : WeierstrassCurve.Affine R} (P Q T : ChartCoordinates W) where
  slope : R
  inverse : R
  chart :
    (P.x = Q.x ∧ P.y = Q.y ∧ tangentDen W P.x P.y * inverse = 1 ∧
      slope * tangentDen W P.x P.y = tangentNum W P.x P.y) ∨
    ((P.x-Q.x)*inverse = 1 ∧ slope*(P.x-Q.x) = P.y-Q.y)
  x_eq : T.x = W.addX P.x Q.x slope
  y_eq : T.y = W.addY P.x Q.x P.y slope

omit [DecidableEq F] in
private theorem map_tangentDen (f : R →+* F) (W : WeierstrassCurve.Affine R) (x y : R) :
    f (tangentDen W x y) = tangentDen (W.map f) (f x) (f y) := by
  simp only [tangentDen, map_sub, map_negY]

omit [DecidableEq F] in
private theorem map_tangentNum (f : R →+* F) (W : WeierstrassCurve.Affine R) (x y : R) :
    f (tangentNum W x y) = tangentNum (W.map f) (f x) (f y) := by
  simp only [tangentNum, map_add, map_sub, map_mul, map_pow, map_ofNat,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄]

omit [DecidableEq F] in
private theorem survives (f : R →+* F) {a b : R} (h : a*b = 1) : f a ≠ 0 := by
  intro hz
  have he := congrArg f h
  rw [map_mul, hz, zero_mul, map_one] at he
  exact zero_ne_one he

public theorem ChartSum.specialize {W : WeierstrassCurve.Affine R} (f : R →+* F)
    [(W.map f).IsElliptic] {P Q T : ChartCoordinates W} (h : ChartSum P Q T) :
    P.specialize f + Q.specialize f = T.specialize f := by
  let U := W.map f
  have hX : U.addX (f P.x) (f Q.x) (f h.slope) = f T.x := by
    rw [map_addX, h.x_eq]
  have hY : U.addY (f P.x) (f Q.x) (f P.y) (f h.slope) = f T.y := by
    rw [map_addY, h.y_eq]
  change Point.some _ _ _ + Point.some _ _ _ = Point.some _ _ _
  obtain ⟨hx,hy,hunit,hs⟩ | ⟨hunit,hs⟩ := h.chart
  · have hne : f P.y ≠ U.negY (f Q.x) (f Q.y) := by
      have h' := survives f hunit
      rw [map_tangentDen, tangentDen, sub_ne_zero] at h'
      simpa only [← hx, ← hy] using h'
    have he : f h.slope = U.slope (f P.x) (f Q.x) (f P.y) (f Q.y) := by
      rw [slope_of_Y_ne (congrArg f hx) hne, ← tangentNum, ← tangentDen]
      have h' := survives f hunit
      rw [map_tangentDen] at h'
      apply (eq_div_iff h').2
      simpa only [map_mul, map_tangentNum, map_tangentDen] using congrArg f hs
    rw [Point.add_of_Y_ne hne, Point.some.injEq, ← he]
    exact ⟨hX,hY⟩
  · have hne : f P.x ≠ f Q.x := by simpa only [map_sub,sub_ne_zero] using survives f hunit
    have he : f h.slope = U.slope (f P.x) (f Q.x) (f P.y) (f Q.y) := by
      rw [slope_of_X_ne hne]
      apply (eq_div_iff (sub_ne_zero.mpr hne)).2
      simpa only [map_sub,map_mul] using congrArg f hs
    rw [Point.add_of_X_ne hne, Point.some.injEq, ← he]
    exact ⟨hX,hY⟩


end

end TruthMines.Core.NumberTheory.EllipticArithmetic
end

section
open Polynomial WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable [DecidableEq F] [DecidableEq K] [IsAlgClosed F]

private def chartTransport {U V : WeierstrassCurve.Affine F} (e : U=V) :
    U.Point ≃+ V.Point := by
  cases e
  exact AddEquiv.refl _

omit [IsAlgClosed F] in
private theorem chartTransport_some {U V : WeierstrassCurve.Affine F} (e : U=V)
    {x y : F} (h : U.Nonsingular x y) :
    chartTransport e (Point.some x y h) = Point.some x y (e ▸ h) := by
  cases e
  rfl

private theorem cofinite_x_image_of_laurent_trace
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℕ)
    (x y : ℕ → K) (h : ∀ m, (W.map (algebraMap F K)).Nonsingular (x m) (y m))
    (htrace : ∀ m, Point.some (x m) (y m) (h m) =
      (m+1) • Point.some (x 0) (y 0) (h 0))
    (htan : y 0 ≠ (W.map (algebraMap F K)).negY (x 0) (y 0))
    (hsec : ∀ m, m ≠ 0 → x m ≠ x 0)
    (htrans : Transcendental F (x n)) :
    ∃ S : Set F, S.Finite ∧ ∀ a ∉ S, ∃ P : W.Point, ((n+1) • P).xRep = ![a,1] := by
  classical
  let U := W.map (algebraMap F K)
  let d (m : ℕ) : K := if m=0 then tangentDen U (x m) (y m) else x m-x 0
  let s (m : ℕ) := U.slope (x m) (x 0) (y m) (y 0)
  have hd (m : ℕ) : d m ≠ 0 := by
    by_cases hm : m=0
    · subst m
      simpa only [d, ite_eq_left rfl, tangentDen, sub_ne_zero] using htan
    · simpa only [d, ite_eq_right hm, sub_ne_zero] using hsec m hm
  have hv (m : ℕ) : ¬(x m = x 0 ∧ y m = U.negY (x 0) (y 0)) := by
    by_cases hm : m=0
    · subst m
      exact fun hxy => htan hxy.2
    · exact fun hxy => hsec m hm hxy.1
  have hstep (m : ℕ) :
      x (m+1) = U.addX (x m) (x 0) (s m) ∧
      y (m+1) = U.addY (x m) (x 0) (y m) (s m) := by
    have h' : Point.some (x (m+1)) (y (m+1)) (h (m+1)) =
        Point.some (x m) (y m) (h m) + Point.some (x 0) (y 0) (h 0) := by
      rw [htrace (m+1),htrace m,succ_nsmul]
    rw [Point.add_some (hv m),Point.some.injEq] at h'
    exact h'
  let I : Set ℕ := Set.Iic n
  let b (m : ℕ) := (d m)⁻¹
  let G : Set K := ((x '' I ∪ y '' I) ∪ s '' I) ∪ b '' I
  let A := Algebra.adjoin F G
  have hI : I.Finite := Set.finite_Iic _
  let : Algebra.FiniteType F A := Algebra.FiniteType.adjoin_of_finite
    (((hI.image x).union (hI.image y)).union (hI.image s) |>.union (hI.image b))
  let ι : A →+* K := A.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  let xA (m : ℕ) (hm : m ≤ n) : A :=
    ⟨x m,Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨m,hm,rfl⟩)))⟩
  let yA (m : ℕ) (hm : m ≤ n) : A :=
    ⟨y m,Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨m,hm,rfl⟩)))⟩
  let sA (m : ℕ) (hm : m ≤ n) : A :=
    ⟨s m,Algebra.subset_adjoin (Or.inl (Or.inr ⟨m,hm,rfl⟩))⟩
  let bA (m : ℕ) (hm : m ≤ n) : A :=
    ⟨b m,Algebra.subset_adjoin (Or.inr ⟨m,hm,rfl⟩)⟩
  let V := W.map (algebraMap F A)
  have hV : V.map ι = U := rfl
  let C (m : ℕ) (hm : m ≤ n) : ChartCoordinates V :=
    ⟨xA m hm,yA m hm,(V.map_equation hι _ _).1 (hV.symm ▸ (h m).1)⟩
  have hz : (0:ℕ) ≤ n := Nat.zero_le n
  have Cert (m : ℕ) (hm : m+1 ≤ n) :
      ChartSum (C m (Nat.le_of_succ_le hm)) (C 0 hz) (C (m+1) hm) := by
    let hm' : m ≤ n := Nat.le_of_succ_le hm
    refine ⟨sA m hm',bA m hm',?_,?_,?_⟩
    · by_cases hj : m=0
      · subst m
        apply Or.inl
        refine ⟨rfl,rfl,?_,?_⟩
        · apply hι
          rw [map_mul,map_one,map_tangentDen,hV]
          change tangentDen U (x 0) (y 0) * b 0 = 1
          have hb : d 0 = tangentDen U (x 0) (y 0) := ite_eq_left rfl
          rw [← hb]
          exact mul_inv_cancel₀ (hd 0)
        · apply hι
          rw [map_mul,map_tangentDen,map_tangentNum,hV]
          change s 0 * tangentDen U (x 0) (y 0) = tangentNum U (x 0) (y 0)
          have hb : d 0 = tangentDen U (x 0) (y 0) := ite_eq_left rfl
          change U.slope (x 0) (x 0) (y 0) (y 0) * _ = _
          rw [slope_of_Y_ne rfl htan]
          change tangentNum U (x 0) (y 0) / tangentDen U (x 0) (y 0) * _ = _
          exact div_mul_cancel₀ _ (hb ▸ hd 0)
      · apply Or.inr
        constructor
        · apply hι
          rw [map_mul,map_sub,map_one]
          change (x m-x 0)*b m = 1
          have hb : d m = x m-x 0 := ite_eq_right hj
          rw [← hb]
          exact mul_inv_cancel₀ (hd m)
        · apply hι
          rw [map_mul,map_sub,map_sub]
          change s m * (x m-x 0) = y m-y 0
          change U.slope (x m) (x 0) (y m) (y 0) * _ = _
          rw [slope_of_X_ne (hsec m hj)]
          exact div_mul_cancel₀ _ (sub_ne_zero.mpr (hsec m hj))
    · apply hι
      rw [← map_addX,hV]
      exact (hstep m).1
    · apply hι
      rw [← map_addY,hV]
      exact (hstep m).2
  let f : F[X] →ₐ[F] A := aeval (xA n le_rfl)
  have hf : Function.Injective f :=
    transcendental_iff_injective.1 (Subalgebra.transcendental_iff_transcendental_val.2 htrans)
  obtain ⟨p,hp,hp'⟩ := finite_exceptional_specializations f hf
  refine ⟨p.roots.toFinset,(p.roots.toFinset).finite_toSet,?_⟩
  intro a ha
  have hpa : p.eval a ≠ 0 := by
    intro hr
    exact ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).2 hr))
  obtain ⟨q,hqa⟩ := hp' a hpa
  have hq : V.map q.toRingHom = W := by
    change W.map (q.toRingHom.comp (algebraMap F A)) = W
    have hq' : q.toRingHom.comp (algebraMap F A) = RingHom.id F := by
      apply RingHom.ext
      intro z
      change q (algebraMap F A z) = z
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using q.commutes z
    exact (congrArg W.map hq').trans rfl
  let e := chartTransport hq
  let pt (m : ℕ) (hm : m ≤ n) : (V.map q.toRingHom).Point := (C m hm).specialize q.toRingHom
  have hpt (m : ℕ) (hm : m≤n) : pt m hm = (m+1) • pt 0 hz := by
    induction m with
    | zero => rw [zero_add,one_nsmul]
    | succ m IH =>
      rw [succ_nsmul,← IH (Nat.le_of_succ_le hm)]
      exact ((Cert m hm).specialize q.toRingHom).symm
  refine ⟨e (pt 0 hz),?_⟩
  rw [← map_nsmul,← hpt n le_rfl]
  change (chartTransport hq (Point.some (q (xA n le_rfl)) _ _)).xRep = _
  rw [chartTransport_some]
  change ![q (xA n le_rfl),1] = ![a,1]
  simpa only [f,aeval_X] using congrArg (fun z : F => (![z,1] : Fin 2 → F)) hqa


end
end TruthMines.Core.NumberTheory.EllipticArithmetic
end

section
open scoped PowerSeries LaurentSeries

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed F]

public theorem transcendental_of_nonscalar {x : K} (h : ∀ a : F, x ≠ algebraMap F K a) :
    Transcendental F x := by
  intro ha
  let A := Algebra.adjoin F ({x} : Set K)
  let : Algebra.IsIntegral F A :=
    Algebra.IsIntegral.adjoin (by simpa only [Set.mem_singleton_iff, forall_eq] using
      isAlgebraic_iff_isIntegral.1 ha)
  let z : A := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  obtain ⟨a,hea⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := A)).2 z
  exact h a (congrArg Subtype.val hea).symm

variable [CharZero F] [DecidableEq F]

@[expose] public section

/-- Multiplication by every positive integer on the points of an elliptic
Weierstrass curve over an algebraically closed characteristic-zero field is
surjective.  This is the geometric multiplication theorem used in Kummer theory. -/
theorem nsmul_surjective_algebraicallyClosed (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) : Function.Surjective (fun P : W.Point => n • P) := by
  classical
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    obtain ⟨x,y,h,htrace,htan,hsec,hnon⟩ := exists_laurent_multiplication_trace W
    have ht := transcendental_of_nonscalar (hnon n)
    obtain ⟨S,hS,hS'⟩ := cofinite_x_image_of_laurent_trace W n x y h htrace htan hsec ht
    exact nsmul_surjective_of_cofinite_x_image W (n+1) hS hS'

end


end
end TruthMines.Core.NumberTheory.EllipticArithmetic
end
