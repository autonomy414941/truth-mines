import Mathlib.Algebra.Module.Torsion.Field
import CasselsUnramifiedPrereq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.LocallyConstant.Basic
import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite
import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Primary

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open TruthMines.Core.NumberTheory.EllipticArithmetic
open IntermediateField Polynomial
open scoped Classical WeierstrassCurve.Affine LaurentSeries PowerSeries

noncomputable section
namespace TorsionAlgebraicScratch

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem alg_y (W : WeierstrassCurve.Affine F) (a : F) (b : K)
    (h : (W⁄K).Equation (algebraMap F K a) b) : IsAlgebraic F b := by
  let p : F[X] := X^2 + C (W.a₁ * a + W.a₃) * X -
    C (a^3 + W.a₂ * a^2 + W.a₄ * a + W.a₆)
  have hp : p.coeff 2 = 1 := by
    dsimp only [p]
    rw [coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
    norm_num
  refine ⟨p,fun h₀ => one_ne_zero (hp.symm.trans (by rw [h₀,coeff_zero])),?_⟩
  have he := ((W⁄K).equation_iff _ _).1 h
  simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  change b^2 + ((algebraMap F K W.a₁) * (algebraMap F K a) + (algebraMap F K W.a₃)) * b -
      ((algebraMap F K a)^3 + (algebraMap F K W.a₂) * (algebraMap F K a)^2 +
        (algebraMap F K W.a₄) * (algebraMap F K a) + algebraMap F K W.a₆) = 0
  change b^2 + (algebraMap F K W.a₁) * (algebraMap F K a) * b + (algebraMap F K W.a₃) * b =
      (algebraMap F K a)^3 + (algebraMap F K W.a₂) * (algebraMap F K a)^2 +
        (algebraMap F K W.a₄) * (algebraMap F K a) + algebraMap F K W.a₆ at he
  linear_combination he

theorem scalar_of_algebraic [IsAlgClosed F] {z : K} (hz : IsAlgebraic F z) :
    ∃ a : F, algebraMap F K a = z := by
  have hA : algebraicClosure F K = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F K)
  have hz' : z ∈ algebraicClosure F K := mem_algebraicClosure_iff.2 hz
  exact IntermediateField.mem_bot.1 (hA ▸ hz')

set_option maxHeartbeats 400000 in
theorem not_torsion_of_two_generic_abscissae {L : Type} [Field L] [Algebra F L] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    {x y : L} (hn : (W⁄L).Nonsingular x y) (htx : Transcendental F x)
    {t b : K} (h : (W⁄K).Nonsingular t b) (ht : Transcendental F t) (n : ℕ)
    (htrace : (n+1) • (Point.some x y hn) ≠ 0) :
    (n+1) • (Point.some t b h) ≠ 0 := by
  classical
  let S := F⟮x⟯
  let a : S := AdjoinSimple.gen F x
  let e : S ≃ₐ[F] F⟮t⟯ :=
    (RatFunc.algEquivOfTranscendental x htx).symm.trans
      (RatFunc.algEquivOfTranscendental t ht)
  let u : S →ₐ[F] K := (F⟮t⟯).val.comp e.toAlgHom
  have hua : u a = t := by
    change (↑(((RatFunc.algEquivOfTranscendental x htx).symm.trans
      (RatFunc.algEquivOfTranscendental t ht)) (AdjoinSimple.gen F x)) : K) = t
    rw [AlgEquiv.trans_apply,RatFunc.algEquivOfTranscendental_symm_gen]
    exact RatFunc.algEquivOfTranscendental_X t ht
  let : Algebra S K := u.toAlgebra
  let : IsScalarTower F S K := IsScalarTower.of_algebraMap_eq
    (fun z => (u.commutes z).symm)
  let A := algebraicClosure S L
  let a₀ : A := algebraMap S A a
  have hy : IsAlgebraic S y := by
    apply alg_y (W.map (algebraMap F S)) a y
    change (W.map ((algebraMap S L).comp (algebraMap F S))).Equation x y
    rw [← IsScalarTower.algebraMap_eq F S L]
    exact hn.1
  let b₀ : A := ⟨y, mem_algebraicClosure_iff.2 hy⟩
  let uL : A →ₐ[F] L := A.val.restrictScalars F
  let : Algebra.IsAlgebraic S A := algebraicClosure.isAlgebraic S L
  let : Module.IsTorsionFree S A := DivisionSemiring.to_moduleIsTorsionFree
  let v : A →ₐ[S] K := IsAlgClosed.lift
  let uK : A →ₐ[F] K := v.restrictScalars F
  have huK (a' : S) : uK (algebraMap S A a') = u a' := v.commutes a'
  have hx₀ : uL a₀ = x := rfl
  have hy₀ : uL b₀ = y := rfl
  have hnA : (W⁄A).Nonsingular a₀ b₀ := by
    apply (W.baseChange_nonsingular uL.injective a₀ b₀).1
    rwa [hx₀,hy₀]
  let P : (W⁄A).Point := Point.some a₀ b₀ hnA
  have hPmap : Point.map (W' := W) uL P = Point.some x y hn := by
    dsimp only [P]
    rw [Point.map_some,Point.some.injEq]
    exact ⟨hx₀,hy₀⟩
  have hP : (n+1) • P ≠ 0 := by
    intro hzero
    have hz := congrArg (Point.map (W' := W) uL) hzero
    rw [map_nsmul,hPmap,_root_.map_zero] at hz
    exact htrace hz
  let Q : (W⁄K).Point := Point.map (W' := W) uK P
  have hQ : (n+1) • Q ≠ 0 := by
    intro hq
    apply hP
    apply Point.map_injective (W' := W) uK
    simpa only [map_nsmul,_root_.map_zero,Q] using hq
  have hQx : Q.xRep = (Point.some t b h).xRep := by
    change ![uK (algebraMap S A a),1] = ![t,1]
    rw [huK,hua]
  intro hz
  obtain he | he := Point.eq_or_eq_neg_of_xRep_eq_xRep hQx
  · exact hQ (he ▸ hz)
  · apply hQ
    rw [he,smul_neg,hz,_root_.neg_zero]

theorem not_torsion_of_transcendental_x [CharZero F] [IsAlgClosed F] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    {t b : K} (h : (W⁄K).Nonsingular t b) (ht : Transcendental F t) (n : ℕ) :
    (n+1) • (Point.some t b h) ≠ 0 := by
  classical
  obtain ⟨x,y,hn,htrace,_,_,hnon⟩ := exists_laurent_multiplication_trace W
  have htx : Transcendental F (x 0) := fun ha => by
    obtain ⟨a,ha'⟩ := scalar_of_algebraic ha
    exact hnon 0 a ha'.symm
  apply not_torsion_of_two_generic_abscissae W (hn 0) htx h ht n
  intro he
  have hh := (htrace n).trans he
  cases hh



theorem descends_torsion_point [CharZero F] [IsAlgClosed F] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (n : ℕ) (P : (W⁄K).Point) (hP : (n+1) • P = 0) :
    ∃ Q : (W⁄F).Point, (n+1) • Q = 0 ∧
      Point.map (W' := W) (Algebra.ofId F K) Q = P := by
  classical
  cases P with
  | zero => exact ⟨0,nsmul_zero _,_root_.map_zero _⟩
  | some x y h =>
    have hx : IsAlgebraic F x := by
      by_contra hx
      exact not_torsion_of_transcendental_x W h hx n hP
    obtain ⟨a,ha⟩ := scalar_of_algebraic hx
    have hy := alg_y W a y (by rw [ha]; exact h.1)
    obtain ⟨b,hb⟩ := scalar_of_algebraic hy
    let u := Algebra.ofId F K
    have hQ : (W⁄F).Nonsingular a b := by
      apply (W.baseChange_nonsingular u.injective a b).1
      change (W⁄K).Nonsingular (algebraMap F K a) (algebraMap F K b)
      rwa [ha,hb]
    let Q : (W⁄F).Point := Point.some a b hQ
    have hU : Point.map (W' := W) u Q = Point.some x y h := by
      dsimp only [Q]
      rw [Point.map_some,Point.some.injEq]
      exact ⟨ha,hb⟩
    refine ⟨Q,?_ ,hU⟩
    apply Point.map_injective (W' := W) u
    rw [map_nsmul,hU,_root_.map_zero]
    exact hP



omit [Field K] [Algebra F K] in
def transportCurve (U V : WeierstrassCurve.Affine F) (h : U = V) :
    U.Point ≃+ V.Point := by
  cases h
  exact AddEquiv.refl _

omit [Field K] [Algebra F K] in
theorem transportCurve_some {U V : WeierstrassCurve.Affine F} (h : U = V)
    {x y : F} (hn : U.Nonsingular x y) :
    transportCurve U V h (Point.some x y hn) = Point.some x y (h ▸ hn) := by
  cases h
  rfl

theorem descends_torsion_of_tower {E : Type} [Field E] [Algebra F E] [Algebra E K]
    [IsScalarTower F E K] [CharZero E] [IsAlgClosed E] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (n : ℕ) (P : (W⁄K).Point) (hP : (n+1) • P = 0) :
    ∃ Q : (W⁄E).Point, (n+1) • Q = 0 ∧
      Point.map (W' := W) (Algebra.ofId E K) Q = P := by
  classical
  have hE : ((W⁄E)⁄E) = (W⁄E) := by
    exact WeierstrassCurve.map_baseChange W (Algebra.ofId E E)
  have hK : ((W⁄E)⁄K) = (W⁄K) := by
    exact WeierstrassCurve.map_baseChange W (Algebra.ofId E K)
  let eE := transportCurve _ _ hE
  let eK := transportCurve _ _ hK
  let P₀ := eK.symm P
  have hy₀ : (n+1) • P₀ = 0 := by rw [← map_nsmul,hP,_root_.map_zero]
  have hh (Q : ((W⁄E)⁄E).Point) :
      eK (Point.map (W' := W⁄E) (Algebra.ofId E K) Q) =
        Point.map (W' := W) (Algebra.ofId E K) (eE Q) := by
    cases Q with
    | zero =>
      change eK (Point.map (W' := W⁄E) (Algebra.ofId E K) 0) =
        Point.map (W' := W) (Algebra.ofId E K) (eE 0)
      simp only [_root_.map_zero]
    | some x y h =>
      simp only [eK,eE,Point.map_some,transportCurve_some]
  obtain ⟨Q,hQ,hQmap⟩ := descends_torsion_point (W⁄E) n P₀ hy₀
  refine ⟨eE Q,?_,?_⟩
  · rw [← map_nsmul,hQ,_root_.map_zero]
  · rw [← hh,hQmap]
    exact eK.apply_symm_apply P

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Transcendence TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

attribute [local instance] qbAlg

theorem actual_placeTorsionCoeff_bijective (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (n : ℕ) :
    Function.Bijective (placeTorsionCoeff F v W (n+1)).hom := by
  let u := placeQbarMap F v
  let : Algebra qbar (AlgebraicClosure v.Completion) := u.toAlgebra
  let : IsScalarTower F qbar (AlgebraicClosure v.Completion) :=
    IsScalarTower.of_algebraMap_eq (fun x => (u.commutes x).symm)
  constructor
  · intro P Q h
    apply Subtype.ext
    apply Point.map_injective (W' := W.toAffine) u
    exact congrArg Subtype.val h
  · intro P
    obtain ⟨Q,hQ,hQp⟩ := descends_torsion_of_tower (E := qbar) (K := AlgebraicClosure v.Completion)
      W.toAffine n P.val P.prop
    have hQ' : Q ∈ multiplicationKernel (WModule W) (n+1) := by
      let eqn (D : DecidableEq qbar) : Prop :=
        letI : DecidableEq qbar := D
        (n+1) • Q = 0
      have hEq : Classical.decEq qbar = (inferInstance : DecidableEq qbar) := Subsingleton.elim _ _
      have hClassical : eqn (Classical.decEq qbar) := hQ
      exact (congrArg eqn hEq).mp hClassical
    exact ⟨⟨Q,hQ'⟩,Subtype.ext hQp⟩


end TorsionAlgebraicScratch


namespace CasselsCartierTransportScratch

open CategoryTheory Rep TorsionAlgebraicScratch
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

attribute [local instance] qbAlg
attribute [local instance] qbAlg_alg

section PureTransport

variable {R A B U V : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] [AddCommGroup V]
  [Module R A] [Module R B] [Module R U] [Module R V]

def dualTransportLin (q : A ≃ₗ[R] B) (j : U →ₗ[R] V) :
    (A →ₗ[R] U) →ₗ[R] (B →ₗ[R] V) where
  toFun f := j.comp (f.comp q.symm.toLinearMap)
  map_add' f g := by ext b; simp only [LinearMap.comp_apply,LinearMap.add_apply,map_add]
  map_smul' c f := by
    ext b
    change j (c • f (q.symm b)) = c • j (f (q.symm b))
    exact map_smul j c _

theorem dualTransportLin_bijective (q : A ≃ₗ[R] B) (j : U →ₗ[R] V)
    (hj : Function.Injective j) (m : ℕ) (hB : ∀ b : B, m • b = 0)
    (hV : ∀ v : V, m • v = 0 → ∃ u : U, j u = v) :
    Function.Bijective (dualTransportLin q j) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro a
    apply hj
    have hh := congrArg (fun k : B →ₗ[R] V => k (q a)) h
    simpa only [dualTransportLin,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using hh
  · intro f
    have h (a : A) : ∃ u : U, j u = f (q a) := hV _ (by rw [← map_nsmul,hB,_root_.map_zero])
    let r (a : A) := Classical.choose (h a)
    have hr (a : A) : j (r a) = f (q a) := Classical.choose_spec (h a)
    let t : A →ₗ[R] U :=
      { toFun := r
        map_add' := by
          intro a b
          apply hj
          rw [map_add,hr,hr,hr,map_add,map_add]
        map_smul' := by
          intro c a
          apply hj
          change j (r (c • a)) = j (c • r a)
          rw [hr,map_smul q,map_smul f,map_smul j,hr] }
    refine ⟨t,?_⟩
    apply LinearMap.ext
    intro b
    change j (r (q.symm b)) = f b
    rw [hr,q.apply_symm_apply]

end PureTransport

section Equivariant

variable {G : Type} [Group G] {R : Type*} [CommRing R]

abbrev cartier (A U : Rep R G) := (Rep.ihom A).obj U

def compareCartier {A B U V : Rep R G} (q : A ⟶ B)
    (hq : Function.Bijective q.hom) (j : U ⟶ V) : cartier A U ⟶ cartier B V := by
  let e := LinearEquiv.ofBijective q.hom.toLinearMap hq
  have hs (g : G) (b : B) : e.symm (B.ρ g b) = A.ρ g (e.symm b) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change B.ρ g b = q.hom (A.ρ g (e.symm b))
    rw [Rep.hom_comm_apply]
    change B.ρ g b = B.ρ g (e (e.symm b))
    rw [e.apply_symm_apply]
  refine Rep.ofHom ⟨dualTransportLin e j.hom.toLinearMap, fun g => ?_⟩
  apply LinearMap.ext
  intro z
  let f : A →ₗ[R] U := z
  apply LinearMap.ext
  intro b
  change j.hom ((Representation.linHom A.ρ U.ρ g f) (e.symm b)) =
    (Representation.linHom B.ρ V.ρ g (dualTransportLin e j.hom.toLinearMap f)) b
  rw [Representation.linHom_apply,Representation.linHom_apply]
  change j.hom (U.ρ g (f (A.ρ g⁻¹ (e.symm b)))) =
    V.ρ g (j.hom (f (e.symm (B.ρ g⁻¹ b))))
  rw [Rep.hom_comm_apply,hs]

theorem compareCartier_evaluate {A B U V : Rep R G} (q : A ⟶ B)
    (hq : Function.Bijective q.hom) (j : U ⟶ V) (a : A) (x : cartier A U) :
    (show B →ₗ[R] V from (compareCartier q hq j).hom x) (q.hom a) =
      j.hom ((show A →ₗ[R] U from x) a) := by
  let e := LinearEquiv.ofBijective q.hom.toLinearMap hq
  change j.hom ((show A →ₗ[R] U from x) (e.symm (e a))) = _
  rw [e.symm_apply_apply]

theorem compareCartier_bijective {A B U V : Rep R G} (q : A ⟶ B)
    (hq : Function.Bijective q.hom) (j : U ⟶ V) (hj : Function.Injective j.hom)
    (m : ℕ) (hB : ∀ b : B, m • b = 0)
    (hV : ∀ v : V, m • v = 0 → ∃ u : U, j.hom u = v) :
    Function.Bijective (compareCartier q hq j).hom :=
  dualTransportLin_bijective (LinearEquiv.ofBijective q.hom.toLinearMap hq)
    j.hom.toLinearMap hj m hB hV

end Equivariant

section Coefficients

variable {L M : Type} [Field L] [Field M]

def additiveUnitsMap (i : L →+* M) : Additive Lˣ →ₗ[ℤ] Additive Mˣ :=
  (Units.map i.toMonoidHom).toAdditive.toIntLinearMap

theorem additiveUnitsMap_injective (i : L →+* M) :
    Function.Injective (additiveUnitsMap i) := by
  intro a b h
  apply Units.ext
  apply i.injective
  exact congrArg (fun c : Additive Mˣ => c.toMul.val) h

theorem additiveUnitsMap_contains_torsion [IsAlgClosed L] (i : L →+* M) (m : ℕ)
    (u : Additive Mˣ) (hu : (m+1) • u = 0) :
    ∃ a : Additive Lˣ, additiveUnitsMap i a = u := by
  let : Algebra L M := i.toAlgebra
  let z : M := u.toMul.val
  have hz : z ^ (m+1) = 1 := by
    have h := congrArg (fun c : Additive Mˣ => c.toMul.val) hu
    change ((m+1) • u).toMul.val = (1 : M) at h
    rw [toMul_nsmul,Units.val_pow_eq_pow_val] at h
    exact h
  have ha : IsAlgebraic L z := by
    let P : Polynomial L := Polynomial.X ^ (m+1) - 1
    refine ⟨P,?_,?_⟩
    · intro h0
      have h := congrArg (fun p : Polynomial L => p.coeff (m+1)) h0
      simp only [P,Polynomial.coeff_sub,Polynomial.coeff_X_pow,
        Polynomial.coeff_one, Nat.succ_ne_zero,ite_false,sub_zero,Polynomial.coeff_zero] at h
      exact one_ne_zero h
    · simpa only [P,map_sub,map_pow,Polynomial.aeval_X,map_one,sub_eq_zero] using hz
  obtain ⟨a,ha⟩ := scalar_of_algebraic ha
  have hne : a ≠ 0 := by
    intro h
    rw [h, _root_.map_zero] at ha
    exact u.toMul.ne_zero ha.symm
  refine ⟨Additive.ofMul (Units.mk0 a hne),?_⟩
  apply Units.ext
  exact ha

variable (F : IntermediateField ℚ ℂ) [NumberField F]

abbrev coreUnits : Rep ℤ (GK F) :=
  Rep.res (GKEquiv F).toMonoidHom (Rep.ofAlgebraAutOnUnits F qbar)

abbrev placeUnits (v : Place F) : Rep ℤ (Field.absoluteGaloisGroup v.Completion) :=
  Rep.ofAlgebraAutOnUnits v.Completion (AlgebraicClosure v.Completion)

def placeUnitsCoeff (v : Place F) :
    Rep.res (gkPlaceRestriction F v).toMonoidHom (coreUnits F) ⟶ placeUnits F v := by
  refine Rep.ofHom ⟨additiveUnitsMap (placeQbarMap F v).toRingHom, fun g => ?_⟩
  apply LinearMap.ext
  intro a
  apply Units.ext
  exact DFunLike.congr_fun (placeQbarMap_commutes F v g) ((show Additive qbarˣ from a).toMul.val)

def placeDualCoeff (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ) :
    cartier (Rep.res (gkPlaceRestriction F v).toMonoidHom (WTorsion W (m+1)))
        (Rep.res (gkPlaceRestriction F v).toMonoidHom (coreUnits F)) ⟶
      cartier (localPointTorsion F v W (m+1)) (placeUnits F v) :=
  compareCartier (placeTorsionCoeff F v W (m+1)) (actual_placeTorsionCoeff_bijective F v W m)
    (placeUnitsCoeff F v)

theorem placeDualCoeff_bijective (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ) :
    Function.Bijective (placeDualCoeff F v W m).hom := by
  exact compareCartier_bijective (placeTorsionCoeff F v W (m+1))
    (actual_placeTorsionCoeff_bijective F v W m) (placeUnitsCoeff F v)
    (additiveUnitsMap_injective (placeQbarMap F v).toRingHom) (m+1)
    (fun b => Subtype.ext b.prop)
    (additiveUnitsMap_contains_torsion (placeQbarMap F v).toRingHom m)


end Coefficients

end CasselsCartierTransportScratch



open CategoryTheory ContRepresentation TopRep ContinuousMap
open scoped BigOperators

noncomputable section




open CategoryTheory groupCohomology Filter
open scoped Topology

noncomputable section

namespace CasselsLocalResidualScratch

variable {G : Type} [Group G] {A B C : Rep ℤ G}

def d₁ (a : G → A) (g h : G) : A := A.ρ g (a h) - a (g*h) + a g

def d₂ (e : G → G → C) (g h k : G) : C :=
  C.ρ g (e h k) - e (g*h) k + e g (h*k) - e g h

def cup₁₁ (β : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : G → A) (b : G → B) (g h : G) : C :=
  β (a g) (B.ρ g (b h))

def cup₂₁ (β : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : G → G → A) (b : G → B) (g h k : G) : C :=
  β (a g h) (B.ρ (g*h) (b k))

theorem d_cup₁₁_right_cocycle (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = C.ρ g (β x y))
    (a : G → A) (b : G → B) (hb : ∀ g h, b (g*h) = b g + B.ρ g (b h)) (g h k : G) :
    d₂ (cup₁₁ β a b) g h k = cup₂₁ β (d₁ a) b g h k := by
  simp only [d₂,cup₁₁,cup₂₁,d₁]
  rw [← hβ g (a h) (B.ρ h (b k)), hb h k]
  simp only [map_mul,Module.End.mul_apply,map_sub,map_add,LinearMap.add_apply,LinearMap.sub_apply]
  abel

def residual (β : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : G → A) (b : G → B) (e : G → G → C) (g h : G) : C :=
  cup₁₁ β a b g h - e g h

theorem residual_d₂_zero (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = C.ρ g (β x y))
    (a : G → A) (b : G → B) (hb : ∀ g h, b (g*h) = b g + B.ρ g (b h))
    (e : G → G → C) (hprim : ∀ g h k, d₂ e g h k = cup₂₁ β (d₁ a) b g h k)
    (g h k : G) : d₂ (residual β a b e) g h k = 0 := by
  calc
    d₂ (residual β a b e) g h k =
      d₂ (cup₁₁ β a b) g h k - d₂ e g h k := by
        simp only [d₂,residual,map_sub]
        abel
    _ = 0 := by rw [d_cup₁₁_right_cocycle β hβ a b hb,hprim,sub_self]

/-- The local residual class is an actual degree-two group cocycle. -/
def residualCocycle (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = C.ρ g (β x y))
    (a : G → A) (b : G → B) (hb : ∀ g h, b (g*h) = b g + B.ρ g (b h))
    (e : G → G → C) (hprim : ∀ g h k, d₂ e g h k = cup₂₁ β (d₁ a) b g h k) :
    groupCohomology.cocycles₂ C := by
  let r := residual β a b e
  refine ⟨fun p => r p.1 p.2,(mem_cocycles₂_iff _).2 ?_⟩
  intro g h k
  have hZ : C.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0 :=
    residual_d₂_zero β hβ a b hb e hprim g h k
  calc
    r (g*h) k + r g h =
      C.ρ g (r h k) + r g (h*k) -
        (C.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h) := by abel
    _ = C.ρ g (r h k) + r g (h*k) := by rw [hZ,sub_zero]

/-- Changing a global lift, with its induced primitive correction, leaves the local residual unchanged. -/
theorem residual_change_lift (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a t : G → A) (b : G → B) (e : G → G → C) :
    residual β (fun g => a g + t g) b (fun g h => e g h + cup₁₁ β t b g h) = residual β a b e := by
  funext g h
  simp only [residual,cup₁₁,map_add,LinearMap.add_apply]
  abel

/-- Changing only the local lift changes the residual by its local cup correction. -/
theorem residual_change_local_lift (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a t : G → A) (b : G → B) (e : G → G → C) (g h : G) :
    residual β (fun g => a g - t g) b e g h - residual β a b e g h = -cup₁₁ β t b g h := by
  simp only [residual,cup₁₁,map_sub,LinearMap.sub_apply]
  abel

def d₀ (c : B) (g : G) : B := B.ρ g c - c

def cup₁₀ (β : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : G → A) (c : B) (g : G) : C :=
  β (a g) (B.ρ g c)

def cup₂₀ (β : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : G → G → A) (c : B) (g h : G) : C :=
  β (a g h) (B.ρ (g*h) c)

theorem right_coboundary (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = C.ρ g (β x y))
    (a : G → A) (c : B) (g h : G) :
    cup₁₁ β a (d₀ c) g h - cup₂₀ β (d₁ a) c g h = -d₁ (cup₁₀ β a c) g h := by
  simp only [cup₁₁,cup₂₀,cup₁₀,d₀,d₁]
  rw [← hβ g (a h) (B.ρ h c)]
  simp only [map_mul,Module.End.mul_apply,map_sub,map_add,LinearMap.add_apply,LinearMap.sub_apply]
  abel

/-- Adjusting the right cocycle and primitive changes the residual by a boundary. -/
theorem residual_change_right_cocycle (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = C.ρ g (β x y))
    (a : G → A) (b : G → B) (c : B) (e : G → G → C) (g h : G) :
    residual β a (fun g => b g + d₀ c g) (fun g h => e g h + cup₂₀ β (d₁ a) c g h) g h -
      residual β a b e g h = -d₁ (cup₁₀ β a c) g h := by
  rw [← right_coboundary β hβ a c g h]
  simp only [residual,cup₁₁,map_add]
  abel

/-- An additive change of the primitive subtracts its restriction from the residual. -/
theorem residual_change_primitive (β : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : G → A) (b : G → B)
    (e t : G → G → C) (g h : G) :
    residual β a b (fun g h => e g h + t g h) g h - residual β a b e g h = -t g h := by
  simp only [residual]
  abel

variable [TopologicalSpace G]

theorem cup₁₁_locallyConstant (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (horbit : ∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b))
    (a : G → A) (ha : IsLocallyConstant a) (b : G → B) (hb : IsLocallyConstant b) :
    IsLocallyConstant (fun p : G × G => cup₁₁ β a b p.1 p.2) := by
  rw [IsLocallyConstant.iff_eventually_eq] at ha hb ⊢
  intro p
  have hfst : Tendsto (Prod.fst : G × G → G) (𝓝 p) (𝓝 p.1) := continuous_fst.continuousAt
  have hsnd : Tendsto (Prod.snd : G × G → G) (𝓝 p) (𝓝 p.2) := continuous_snd.continuousAt
  have h₁ := hfst.eventually (ha p.1)
  have h₂ := hsnd.eventually (hb p.2)
  have h₃₀ := horbit (b p.2)
  rw [IsLocallyConstant.iff_eventually_eq] at h₃₀
  have h₃ := hfst.eventually (h₃₀ p.1)
  filter_upwards [h₁,h₂,h₃] with q hq₁ hq₂ hq₃
  change β (a q.1) (B.ρ q.1 (b q.2)) = β (a p.1) (B.ρ p.1 (b p.2))
  rw [hq₁,hq₂,hq₃]

/-- The correction preserves local constancy when the arithmetic coefficients are discrete. -/
theorem residual_locallyConstant (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (horbit : ∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b))
    (a : G → A) (ha : IsLocallyConstant a) (b : G → B) (hb : IsLocallyConstant b)
    (e : G → G → C) (he : IsLocallyConstant (fun p : G × G => e p.1 p.2)) :
    IsLocallyConstant (fun p : G × G => residual β a b e p.1 p.2) :=
  (cup₁₁_locallyConstant β horbit a ha b hb).sub he


end CasselsLocalResidualScratch


open CategoryTheory Filter
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Topology WeierstrassCurve.Affine

noncomputable section

namespace CasselsCoefficientScratch

variable (K : Type) [Field K]

private abbrev asAut (s : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s

/-- The genuine geometric multiplicative group as a discrete additive Galois module. -/
abbrev unitRep : Rep ℤ (Field.absoluteGaloisGroup K) :=
  Rep.ofAlgebraAutOnUnits K (AlgebraicClosure K)

theorem unitRep_locallyConstant (u : unitRep K) :
    IsLocallyConstant (fun s : Field.absoluteGaloisGroup K => (unitRep K).ρ s u) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  let a : (AlgebraicClosure K)ˣ := Additive.toMul u
  have h := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic a.val) (asAut K s)
  filter_upwards [h] with t ht
  apply Units.ext
  exact ht

variable {G : Type} [Group G]

/-- Cartier evaluation coefficients use Mathlib's representation internal Hom. -/
abbrev unitDual {R : Type} [CommRing R] (A U : Rep R G) : Rep R G := (Rep.ihom A).obj U

def evalPair {R : Type} [CommRing R] (A U : Rep R G) : A →ₗ[R] unitDual A U →ₗ[R] U := by
  change A →ₗ[R] (A →ₗ[R] U) →ₗ[R] U
  exact (LinearMap.id : (A →ₗ[R] U) →ₗ[R] (A →ₗ[R] U)).flip

theorem evalPair_equivariant {R : Type} [CommRing R] (A U : Rep R G) (g : G) (a : A)
    (b : unitDual A U) :
    evalPair A U (A.ρ g a) ((unitDual A U).ρ g b) = U.ρ g (evalPair A U a b) := by
  let b' : A →ₗ[R] U := b
  change (Representation.linHom A.ρ U.ρ g b') (A.ρ g a) = U.ρ g (b' a)
  rw [Representation.linHom_apply]
  change U.ρ g (b' (A.ρ g⁻¹ (A.ρ g a))) = _
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

variable (F : IntermediateField ℚ ℂ) [NumberField F]

abbrev placeCartierDual (v : Place F) (W : WeierstrassCurve F) (m : ℕ) :=
  unitDual (localPointTorsion F v W m) (unitRep v.Completion)


end CasselsCoefficientScratch

namespace CasselsPlaceNativeScratch

open CasselsCoefficientScratch CasselsNativeResidualScratch CasselsLocalResidualScratch
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CategoryTheory Filter
open scoped Topology WeierstrassCurve.Affine

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A B C : Rep ℤ G}

theorem evalOrbit_locallyConstant (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = C.ρ g (β x y))
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hC : ∀ c : C, IsLocallyConstant (fun g : G => C.ρ g c)) (x : A) (y : B) :
    IsLocallyConstant (fun g : G => β x (B.ρ g y)) := by
  have he (g : G) : β x (B.ρ g y) = C.ρ g (β (A.ρ g⁻¹ x) y) := by
    have h : A.ρ g (A.ρ g⁻¹ x) = x := by
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    simpa only [h] using hβ g (A.ρ g⁻¹ x) y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hx := hA x
  have hc := hC (β (A.ρ g⁻¹ x) y)
  rw [IsLocallyConstant.iff_eventually_eq] at hx hc
  have hi : Tendsto (Inv.inv : G → G) (𝓝 g) (𝓝 g⁻¹) := continuous_inv.continuousAt
  filter_upwards [hi.eventually (hx g⁻¹),hc g] with h hh hc'
  rw [he h,he g,hh]
  exact hc'

theorem cup_locallyConstant_from_left_and_target (β : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = C.ρ g (β x y))
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hC : ∀ c : C, IsLocallyConstant (fun g : G => C.ρ g c))
    (a : G → A) (ha : IsLocallyConstant a) (b : G → B) (hb : IsLocallyConstant b) :
    IsLocallyConstant (fun p : G × G => cup₁₁ β a b p.1 p.2) := by
  rw [IsLocallyConstant.iff_eventually_eq] at ha hb ⊢
  intro p
  have hfst : Tendsto (Prod.fst : G × G → G) (𝓝 p) (𝓝 p.1) := continuous_fst.continuousAt
  have hsnd : Tendsto (Prod.snd : G × G → G) (𝓝 p) (𝓝 p.2) := continuous_snd.continuousAt
  have hc := evalOrbit_locallyConstant β hβ hA hC (a p.1) (b p.2)
  rw [IsLocallyConstant.iff_eventually_eq] at hc
  filter_upwards [hfst.eventually (ha p.1),hsnd.eventually (hb p.2),hfst.eventually (hc p.1)]
    with q hq₁ hq₂ hq₃
  change β (a q.1) (B.ρ q.1 (b q.2)) = β (a p.1) (B.ρ p.1 (b p.2))
  rw [hq₁,hq₂]
  exact hq₃

variable (F : IntermediateField ℚ ℂ) [NumberField F]

/-- The local class of the adjoint residual for actual completion-point torsion and closure units. -/
def placeNativeResidualClass (v : Place F) (W : WeierstrassCurve F) (m : ℕ)
    (a : Field.absoluteGaloisGroup v.Completion → localPointTorsion F v W m)
    (ha : IsLocallyConstant a)
    (b : Field.absoluteGaloisGroup v.Completion → placeCartierDual F v W m)
    (hb : IsLocallyConstant b)
    (hb₁ : ∀ g h, b (g*h) = b g + (placeCartierDual F v W m).ρ g (b h))
    (e : Field.absoluteGaloisGroup v.Completion → Field.absoluteGaloisGroup v.Completion →
      unitRep v.Completion)
    (he : IsLocallyConstant (fun p : Field.absoluteGaloisGroup v.Completion ×
      Field.absoluteGaloisGroup v.Completion => e p.1 p.2))
    (hprim : ∀ g h k, d₂ e g h k =
      cup₂₁ (evalPair (localPointTorsion F v W m) (unitRep v.Completion)) (d₁ a) b g h k) :
    continuousCohomology 2 (discreteTopRep (unitRep v.Completion)) := by
  let V := localPointTorsion F v W m
  let U := unitRep v.Completion
  let β := evalPair V U
  let : IsGalois v.Completion (AlgebraicClosure v.Completion) := ⟨⟩
  letI : CompactSpace (Field.absoluteGaloisGroup v.Completion) := inferInstanceAs
    (CompactSpace (AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion))
  have hβ := evalPair_equivariant V U
  have hV := repTorsion_locallyConstant (absPointRep F v.Completion W) m
    (absPointRep_locallyConstant F v.Completion W)
  have hU := unitRep_locallyConstant v.Completion
  have hloc := (cup_locallyConstant_from_left_and_target β hβ hV hU a ha b hb).sub he
  exact nativeTwoClass (discreteTopRep U) (residual β a b e) hloc hU
    (residual_d₂_zero β hβ a b hb₁ e hprim)


end CasselsPlaceNativeScratch

namespace CasselsActualLocalizationScratch

open CasselsCartierTransportScratch
open CasselsCoefficientScratch (evalPair)
open CasselsLocalResidualScratch CasselsPlaceNativeScratch
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CategoryTheory TopRep Filter
open scoped Topology WeierstrassCurve.Affine

attribute [local instance] qbAlg
attribute [local instance] qbAlg_alg

variable (F : IntermediateField ℚ ℂ) [NumberField F]

abbrev coreCartier (W : WeierstrassCurve F) (m : ℕ) :=
  cartier (WTorsion W (m+1)) (coreUnits F)

abbrev localCartier (v : Place F) (W : WeierstrassCurve F) (m : ℕ) :=
  cartier (localPointTorsion F v W (m+1)) (placeUnits F v)


/-- The standard internal Hom commutes with restriction, with identity on linear maps. -/
def restrictCartier {G H : Type} [Group G] [Group H] {R : Type*} [CommRing R]
    (f : H →* G) (A U : Rep R G) :
    Rep.res f (cartier A U) ⟶ cartier (Rep.res f A) (Rep.res f U) := by
  refine Rep.ofHom ⟨(LinearMap.id : (A →ₗ[R] U) →ₗ[R] (A →ₗ[R] U)), fun g => ?_⟩
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro a
  let z' : A →ₗ[R] U := z
  change (Representation.linHom A.ρ U.ρ (f g) z') a =
    (Representation.linHom (Rep.res f A).ρ (Rep.res f U).ρ g z') a
  rw [Representation.linHom_apply,Representation.linHom_apply]
  change U.ρ (f g) (z' (A.ρ ((f g)⁻¹) a)) = U.ρ (f g) (z' (A.ρ (f g⁻¹) a))
  rw [map_inv f]

def placeCoreDualCoeff (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ) :
    Rep.res (gkPlaceRestriction F v).toMonoidHom (coreCartier F W m) ⟶
      localCartier F v W m :=
  restrictCartier (gkPlaceRestriction F v).toMonoidHom (WTorsion W (m+1)) (coreUnits F) ≫
    placeDualCoeff F v W m

def placeUnitH2 (v : Place F) :
    continuousCohomology 2 (discreteTopRep (coreUnits F)) ⟶
      continuousCohomology 2 (discreteTopRep (placeUnits F v)) :=
  _root_.ContinuousCohomology.map (gkPlaceRestriction F v) (discreteTopHom (placeUnitsCoeff F v)) 2

theorem coreUnit_locallyConstant (a : coreUnits F) :
    IsLocallyConstant (fun g : GK F => (coreUnits F).ρ g a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let x := (show Additive qbarˣ from a).toMul.val
  have h := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) ((coreKrullEquiv F) g)
  filter_upwards [(coreKrullEquiv F).continuous.continuousAt.eventually h] with g' he
  apply Units.ext
  change GKEquiv F g' x = GKEquiv F g x
  rw [GKEquiv_apply,GKEquiv_apply,← coreKrullEquiv_apply,← coreKrullEquiv_apply]
  exact he

def placeTorsionTwo (v : Place F) (W : WeierstrassCurve F) (m : ℕ)
    (a : GK F → GK F → WTorsion W (m+1)) :
    Field.absoluteGaloisGroup v.Completion → Field.absoluteGaloisGroup v.Completion →
      localPointTorsion F v W (m+1) :=
  fun g h => (placeTorsionCoeff F v W (m+1)).hom (a (gkPlaceRestriction F v g) (gkPlaceRestriction F v h))

def placeDualOne (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ)
    (b : GK F → coreCartier F W m) :
    Field.absoluteGaloisGroup v.Completion → localCartier F v W m :=
  fun g => (placeCoreDualCoeff F v W m).hom (b (gkPlaceRestriction F v g))

def placeUnitTwo (v : Place F) (e : GK F → GK F → coreUnits F) :
    Field.absoluteGaloisGroup v.Completion → Field.absoluteGaloisGroup v.Completion → placeUnits F v :=
  fun g h => (placeUnitsCoeff F v).hom (e (gkPlaceRestriction F v g) (gkPlaceRestriction F v h))

theorem placeUnitTwo_commutes_d₂ (v : Place F)
    (e : GK F → GK F → coreUnits F) (g h k : Field.absoluteGaloisGroup v.Completion) :
    d₂ (placeUnitTwo F v e) g h k =
      (placeUnitsCoeff F v).hom (d₂ (C := coreUnits F) e (gkPlaceRestriction F v g)
        (gkPlaceRestriction F v h) (gkPlaceRestriction F v k)) := by
  simp only [d₂,placeUnitTwo,map_mul,map_add,map_sub]
  let r := gkPlaceRestriction F v
  have hh : (placeUnits F v).ρ g ((placeUnitsCoeff F v).hom (e (r h) (r k))) =
      (placeUnitsCoeff F v).hom ((coreUnits F).ρ (r g) (e (r h) (r k))) :=
    (Rep.hom_comm_apply (placeUnitsCoeff F v) g _).symm
  rw [hh]

theorem placeDualOne_cocycle (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ)
    (b : GK F → coreCartier F W m)
    (hb : ∀ g h, b (g*h) = b g + (coreCartier F W m).ρ g (b h))
    (g h : Field.absoluteGaloisGroup v.Completion) :
    placeDualOne F v W m b (g*h) =
      placeDualOne F v W m b g + (localCartier F v W m).ρ g (placeDualOne F v W m b h) := by
  simp only [placeDualOne,map_mul,hb,map_add]
  exact congrArg (fun c => (placeCoreDualCoeff F v W m).hom (b (gkPlaceRestriction F v g)) + c)
    (Rep.hom_comm_apply (placeCoreDualCoeff F v W m) g (b (gkPlaceRestriction F v h)))

theorem placeCup₂₁ (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ)
    (a : GK F → GK F → WTorsion W (m+1)) (b : GK F → coreCartier F W m)
    (g h k : Field.absoluteGaloisGroup v.Completion) :
    cup₂₁ (evalPair (localPointTorsion F v W (m+1)) (placeUnits F v))
      (placeTorsionTwo F v W m a) (placeDualOne F v W m b) g h k =
    (placeUnitsCoeff F v).hom
      (cup₂₁ (A := WTorsion W (m+1)) (B := coreCartier F W m) (C := coreUnits F)
        (evalPair (WTorsion W (m+1)) (coreUnits F)) a b
        (gkPlaceRestriction F v g) (gkPlaceRestriction F v h) (gkPlaceRestriction F v k)) := by
  let ρ := gkPlaceRestriction F v
  let p := placeTorsionCoeff F v W (m+1)
  let j := placeUnitsCoeff F v
  let q := placeCoreDualCoeff F v W m
  let A := Rep.res ρ.toMonoidHom (WTorsion W (m+1))
  let U := Rep.res ρ.toMonoidHom (coreUnits F)
  let r := a (ρ g) (ρ h)
  change
    (show localPointTorsion F v W (m+1) →ₗ[ℤ] placeUnits F v from
      (localCartier F v W m).ρ (g*h) (q.hom (b (ρ k)))) (p.hom r) =
    j.hom ((show A →ₗ[ℤ] U from
      (coreCartier F W m).ρ (ρ g * ρ h) (b (ρ k))) r)
  rw [← Rep.hom_comm_apply q,← map_mul]
  exact compareCartier_evaluate p (TorsionAlgebraicScratch.actual_placeTorsionCoeff_bijective F v W m) j r _

/-- The actual local Brauer class in the cochain formula, from a compatible localized lift. -/
def localizedActualResidualClass (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ)
    (a : GK F → GK F → WTorsion W (m+1)) (b : GK F → coreCartier F W m)
    (hb₀ : IsLocallyConstant b)
    (hb₁ : ∀ g h, b (g*h) = b g + (coreCartier F W m).ρ g (b h))
    (e : GK F → GK F → coreUnits F)
    (he₀ : IsLocallyConstant (fun p : GK F × GK F => e p.1 p.2))
    (he₁ : ∀ g h k, d₂ e g h k = cup₂₁ (A := WTorsion W (m+1)) (B := coreCartier F W m) (C := coreUnits F)
        (evalPair (WTorsion W (m+1)) (coreUnits F)) a b g h k)
    (l : Field.absoluteGaloisGroup v.Completion → localPointTorsion F v W (m+1))
    (hl₀ : IsLocallyConstant l)
    (hl₁ : ∀ g h, d₁ l g h = placeTorsionTwo F v W m a g h) :
    continuousCohomology 2 (discreteTopRep (placeUnits F v)) := by
  let ρ := gkPlaceRestriction F v
  have hbl : IsLocallyConstant (placeDualOne F v W m b) :=
    (hb₀.comp_continuous ρ.continuous).comp (placeCoreDualCoeff F v W m).hom
  have hel : IsLocallyConstant (fun p : Field.absoluteGaloisGroup v.Completion ×
      Field.absoluteGaloisGroup v.Completion => placeUnitTwo F v e p.1 p.2) := by
    have hρ : Continuous (fun p : Field.absoluteGaloisGroup v.Completion ×
        Field.absoluteGaloisGroup v.Completion => (ρ p.1,ρ p.2)) :=
      (ρ.continuous.comp continuous_fst).prodMk (ρ.continuous.comp continuous_snd)
    exact (he₀.comp_continuous hρ).comp (placeUnitsCoeff F v).hom
  refine placeNativeResidualClass F v W (m+1) l hl₀ (placeDualOne F v W m b) hbl
    (placeDualOne_cocycle F v W m b hb₁) (placeUnitTwo F v e) hel ?_
  intro g h k
  change d₂ (placeUnitTwo F v e) g h k =
    cup₂₁ (evalPair (localPointTorsion F v W (m+1)) (placeUnits F v))
      (d₁ l) (placeDualOne F v W m b) g h k
  rw [placeUnitTwo_commutes_d₂,he₁,← placeCup₂₁]
  simp only [cup₂₁,hl₁]


end CasselsActualLocalizationScratch


namespace CasselsGlobalObstructionScratch

open CasselsCoefficientScratch
open CasselsLocalResidualScratch
open CasselsPlaceNativeScratch
open Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B U : Rep ℤ G}

theorem cartierOrbit_locallyConstant [Finite A]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hU : ∀ u : U, IsLocallyConstant (fun g : G => U.ρ g u)) (b : unitDual A U) :
    IsLocallyConstant (fun g : G => (unitDual A U).ρ g b) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let z : A →ₗ[ℤ] U := b
  have h (a : A) : IsLocallyConstant (fun t : G => U.ρ t (z (A.ρ (t⁻¹) a))) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have ha := (IsLocallyConstant.iff_eventually_eq _).1 (hA a)
    have hu := (IsLocallyConstant.iff_eventually_eq _).1 (hU (z (A.ρ (t⁻¹) a)))
    have hi : Tendsto (Inv.inv : G → G) (𝓝 t) (𝓝 t⁻¹) := continuous_inv.continuousAt
    filter_upwards [hi.eventually (ha (t⁻¹)),hu t] with v hv hv'
    rw [hv]
    exact hv'
  have hf : ∀ᶠ t in 𝓝 g, ∀ a : A, U.ρ t (z (A.ρ (t⁻¹) a)) =
      U.ρ g (z (A.ρ (g⁻¹) a)) :=
    Filter.eventually_all.2 (fun a => (IsLocallyConstant.iff_eventually_eq _).1 (h a) g)
  refine hf.mono (fun t hh => ?_)
  change Representation.linHom A.ρ U.ρ t z = Representation.linHom A.ρ U.ρ g z
  apply LinearMap.ext
  intro a
  simpa only [Representation.linHom_apply,LinearMap.comp_apply] using hh a

omit [TopologicalSpace G] [IsTopologicalGroup G] in
def d₃ (e : G → G → G → U) (g h k l : G) : U :=
  U.ρ g (e h k l) - e (g*h) k l + e g (h*k) l - e g h (k*l) + e g h k

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem d₃_cup₂₁_right_cocycle
    (β : A →ₗ[ℤ] B →ₗ[ℤ] U)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = U.ρ g (β x y))
    (a : G → G → A) (b : G → B)
    (hb : ∀ g h, b (g*h) = b g + B.ρ g (b h)) (g h k l : G) :
    d₃ (cup₂₁ β a b) g h k l = β (d₂ a g h k) (B.ρ (g*(h*k)) (b l)) := by
  simp only [d₃,cup₂₁,d₂]
  rw [← hβ g (a h k) (B.ρ (h*k) (b l)),hb k l]
  simp only [mul_assoc,map_mul,Module.End.mul_apply,map_sub,map_add,
    LinearMap.add_apply,LinearMap.sub_apply]
  abel

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem globalObstruction_threeCycle
    (β : A →ₗ[ℤ] B →ₗ[ℤ] U)
    (hβ : ∀ (g : G) (x : A) (y : B), β (A.ρ g x) (B.ρ g y) = U.ρ g (β x y))
    (a : G → G → A) (b : G → B)
    (ha : ∀ g h k, d₂ a g h k = 0) (hb : ∀ g h, b (g*h) = b g + B.ρ g (b h)) :
    ∀ g h k l, d₃ (cup₂₁ β a b) g h k l = 0 := by
  intro g h k l
  rw [d₃_cup₂₁_right_cocycle β hβ a b hb,ha,_root_.map_zero,LinearMap.zero_apply]


end CasselsGlobalObstructionScratch


namespace CasselsExactLocalDifferenceScratch

open CategoryTheory groupCohomology Rep Filter
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open CasselsLocalResidualScratch CasselsActualLocalizationScratch
open scoped Topology WeierstrassCurve.Affine
attribute [local instance] qbAlg
attribute [local instance] qbAlg_alg

variable (F : IntermediateField ℚ ℂ) [NumberField F]

variable {G : Type} [Group G]

set_option backward.isDefEq.respectTransparency false in
def mulTorsionDown (A : Rep ℤ G) (m n : ℕ) : repTorsion A (m*n) ⟶ repTorsion A n := by
  letI : Module ℤ (↥(multiplicationKernel A (m*n))) := (multiplicationKernel A (m*n)).module
  letI : Module ℤ (↥(multiplicationKernel A n)) := (multiplicationKernel A n).module
  refine Rep.ofHom ⟨
    { toFun := fun x => ⟨m • x.val,?_⟩
      map_add' := fun x y => Subtype.ext (show m • (x.val + y.val) = m • x.val + m • y.val from
        nsmul_add _ _ _)
      map_smul' := fun c x => by
        apply Subtype.ext
        simp only [RingHom.id_apply, Submodule.coe_smul]
        exact smul_comm _ _ _ }, ?_⟩
  · change n • (m • (x.val : A)) = 0
    rw [← mul_smul,Nat.mul_comm n m]
    exact x.prop
  · intro g
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change m • (A.ρ g x.val) = A.ρ g (m • x.val)
    rw [map_nsmul]

theorem multiplicationDown_commutes_place (v : Place F) (W : WeierstrassCurve F)
    (m n : ℕ) (x : WTorsion W (m*n)) :
    (mulTorsionDown (absPointRep F v.Completion W) m n).hom
        ((placeTorsionCoeff F v W (m*n)).hom x) =
      (placeTorsionCoeff F v W n).hom ((mulTorsionDown (pointRep W) m n).hom x) := by
  apply Subtype.ext
  let p := placePointCoeff F v W
  change m • (p.hom x.val) = p.hom (m • x.val)
  exact (map_nsmul p.hom m x.val).symm

theorem exists_actualLocalDifference (v : Place F) (W : WeierstrassCurve F) (m n : ℕ)
    (f : GK F → WTorsion W ((m+1)*n)) (hf : IsLocallyConstant f)
    (a : GK F → GK F → WTorsion W (m+1))
    (ha : ∀ g h, (a g h).val = (d₁ (A := WTorsion W ((m+1)*n)) f g h).val)
    (y : cocycles₁ (localPointTorsion F v W ((m+1)*n)))
    (hy : IsLocallyConstant (y : Field.absoluteGaloisGroup v.Completion →
      localPointTorsion F v W ((m+1)*n)))
    (hproj : ∀ g,
      (mulTorsionDown (absPointRep F v.Completion W) (m+1) n).hom (y g) =
        (placeTorsionCoeff F v W n).hom
          ((mulTorsionDown (pointRep W) (m+1) n).hom (f (gkPlaceRestriction F v g)))) :
    ∃ l : Field.absoluteGaloisGroup v.Completion → localPointTorsion F v W (m+1),
      IsLocallyConstant l ∧
      (∀ g, (l g).val =
        ((placeTorsionCoeff F v W ((m+1)*n)).hom (f (gkPlaceRestriction F v g))).val - (y g).val) ∧
      ∀ g h, d₁ (A := localPointTorsion F v W (m+1)) l g h =
        placeTorsionTwo F v W m a g h := by
  let t := gkPlaceRestriction F v
  let A := absPointRep F v.Completion W
  let B := localPointTorsion F v W ((m+1)*n)
  let p := placePointCoeff F v W
  let F' (g : Field.absoluteGaloisGroup v.Completion) : B :=
    (placeTorsionCoeff F v W ((m+1)*n)).hom (f (t g))
  have hF' (g) : (F' g).val = p.hom (f (t g)).val := rfl
  have hF'c : IsLocallyConstant F' :=
    (hf.comp_continuous t.continuous).comp (placeTorsionCoeff F v W ((m+1)*n)).hom
  let q := mulTorsionDown A (m+1) n
  have hker (g) : q.hom (F' g - y g) = 0 := by
    rw [map_sub,sub_eq_zero,hproj]
    exact multiplicationDown_commutes_place F v W (m+1) n (f (t g))
  let l (g : Field.absoluteGaloisGroup v.Completion) : localPointTorsion F v W (m+1) :=
    ⟨(F' g - y g).val, congrArg Subtype.val (hker g)⟩
  have hl : IsLocallyConstant l := by
    rw [IsLocallyConstant.iff_eventually_eq] at hF'c hy ⊢
    intro g
    filter_upwards [hF'c g,hy g] with h hh hhy
    apply Subtype.ext
    change (F' h - y h).val = (F' g - y g).val
    rw [hh,hhy]
  refine ⟨l,hl,fun _ => rfl,?_⟩
  intro g h
  apply Subtype.ext
  have hdY : A.ρ g (y h).val - (y (g*h)).val + (y g).val = 0 :=
    congrArg Subtype.val ((mem_cocycles₁_def (y : _ → B)).1 y.prop g h)
  have hR : p.hom ((pointRep W).ρ (t g) (f (t h)).val) =
      A.ρ g (p.hom (f (t h)).val) :=
    Rep.hom_comm_apply p g (f (t h)).val
  change A.ρ g ((F' h).val - (y h).val) -
      ((F' (g*h)).val - (y (g*h)).val) + ((F' g).val - (y g).val) =
    p.hom (a (t g) (t h)).val
  calc
    _ = (A.ρ g (F' h).val - (F' (g*h)).val + (F' g).val) -
        (A.ρ g (y h).val - (y (g*h)).val + (y g).val) := by
      simp only [map_sub]
      abel
    _ = p.hom (a (t g) (t h)).val := by
      rw [hdY,sub_zero,hF',hF',hF',← hR,map_mul,← map_sub,← map_add,ha]
      rfl


end CasselsExactLocalDifferenceScratch
