module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscSubgroup
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic.Ring

/-!
# The smooth reduction subgroup and specialization homomorphism law

The genuine native group law specializes correctly on the smooth locus.
The proof uses the residue-unit secant and tangent cases, and translates
within a residue fiber to handle coincident and opposite specializations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section SmoothGroup
open WeierstrassCurve Set IsLocalRing
open scoped Classical Padic
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers norm_coe_le_one)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsDiscreteValuationRing (integers K)]

local notation "O" => integers K
local notation "k" => ResidueField O
local notation "ρ" => residue O

omit [CompleteSpace K] [IsDiscreteValuationRing O] in
private theorem choose_integral_division (a b : O) (hb : ρ b ≠ 0) :
    ∃ c : O, (c : K) = (a : K) / (b : K) ∧ ρ c = ρ a / ρ b := by
  have hnorm := (valuationInteger_norm_eq_one_iff_residue_ne_zero b).mpr hb
  have hbn : (b : K) ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact zero_lt_one)
  have hle : ‖(a : K) / (b : K)‖ ≤ 1 := by
    rw [norm_div, hnorm, div_one]
    exact norm_coe_le_one a
  let c : O := ⟨(a : K) / (b : K), mem_integers.mpr hle⟩
  have hc : c * b = a := Subtype.ext ((div_mul_cancel₀ _ hbn))
  exact ⟨c,rfl,(eq_div_iff hb).mpr (by rw [← map_mul, hc])⟩

omit [CompleteSpace K] in
private theorem nativeSmoothSpecializes_affine_sum_of_slope (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (X Y U V L : O)
    (hP : W.toAffine.Nonsingular (X : K) (Y : K))
    (hQ : W.toAffine.Nonsingular (U : K) (V : K))
    (hR : (W.reduction O).toAffine.Nonsingular (ρ X) (ρ Y))
    (hS : (W.reduction O).toAffine.Nonsingular (ρ U) (ρ V))
    (hxy : ¬((X : K) = (U : K) ∧ (Y : K) = W.toAffine.negY (U : K) (V : K)))
    (hrs : ¬(ρ X = ρ U ∧ ρ Y = (W.reduction O).toAffine.negY (ρ U) (ρ V)))
    (hslope : (L : K) = W.toAffine.slope (X : K) (U : K) (Y : K) (V : K))
    (hrSlope : ρ L = (W.reduction O).toAffine.slope (ρ X) (ρ U) (ρ Y) (ρ V)) :
    nativeSmoothSpecializes W (Affine.Point.some (X : K) (Y : K) hP + Affine.Point.some (U : K) (V : K) hQ)
      (Affine.Point.some (ρ X) (ρ Y) hR + Affine.Point.some (ρ U) (ρ V) hS) := by
  let M := W.integralModel O
  let f := algebraMap O K
  have hM : M.map f = W := baseChange_integralModel_eq O W
  let A := M.toAffine.addX X U L
  let B := M.toAffine.addY X U Y L
  rw [Affine.Point.add_some hxy, Affine.Point.add_some hrs]
  refine ⟨A,B,?_,?_,?_,?_⟩
  · rw [← hslope]
    calc
      (A : K) = (M.map f).toAffine.addX (X : K) (U : K) (L : K) :=
        (Affine.map_addX (W' := M.toAffine) f X U L).symm
      _ = _ := by rw [hM]
  · rw [← hslope]
    calc
      (B : K) = (M.map f).toAffine.addY (X : K) (U : K) (Y : K) (L : K) :=
        (Affine.map_addY (W' := M.toAffine) f X Y U L).symm
      _ = _ := by rw [hM]
  · rw [← hrSlope]
    exact (Affine.map_addX (W' := M.toAffine) ρ X U L).symm
  · rw [← hrSlope]
    exact (Affine.map_addY (W' := M.toAffine) ρ X Y U L).symm

omit [CompleteSpace K] in
private theorem nativeSmoothSpecializes_affine_sum_distinctX (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {X Y U V : O}
    (hP : W.toAffine.Nonsingular (X : K) (Y : K))
    (hQ : W.toAffine.Nonsingular (U : K) (V : K))
    (hR : (W.reduction O).toAffine.Nonsingular (ρ X) (ρ Y))
    (hS : (W.reduction O).toAffine.Nonsingular (ρ U) (ρ V))
    (hrx : ρ X ≠ ρ U) :
    nativeSmoothSpecializes W (Affine.Point.some (X : K) (Y : K) hP + Affine.Point.some (U : K) (V : K) hQ)
      (Affine.Point.some (ρ X) (ρ Y) hR + Affine.Point.some (ρ U) (ρ V) hS) := by
  have hx : (X : K) ≠ (U : K) := fun h => hrx (congrArg ρ (Subtype.ext h))
  have hz : ρ (X - U) ≠ 0 := by rwa [map_sub, sub_ne_zero]
  obtain ⟨L,hL,hrL⟩ := choose_integral_division (Y - V) (X - U) hz
  refine nativeSmoothSpecializes_affine_sum_of_slope W X Y U V L hP hQ hR hS
    (fun h => hx h.1) (fun h => hrx h.1) ?_ ?_
  · rw [Affine.slope_of_X_ne hx]
    exact hL
  · rw [Affine.slope_of_X_ne hrx]
    simpa only [map_sub] using hrL

omit [CompleteSpace K] in
private theorem nativeSmoothSpecializes_affine_double_of_not_selfInverse (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {X Y : O}
    (hP : W.toAffine.Nonsingular (X : K) (Y : K))
    (hR : (W.reduction O).toAffine.Nonsingular (ρ X) (ρ Y))
    (hrY : ρ Y ≠ (W.reduction O).toAffine.negY (ρ X) (ρ Y)) :
    nativeSmoothSpecializes W (Affine.Point.some (X : K) (Y : K) hP + Affine.Point.some (X : K) (Y : K) hP)
      (Affine.Point.some (ρ X) (ρ Y) hR + Affine.Point.some (ρ X) (ρ Y) hR) := by
  let M := W.integralModel O
  let f := algebraMap O K
  have hM : M.map f = W := baseChange_integralModel_eq O W
  let a := -affineGradientX M X Y
  let b := Y - M.toAffine.negY X Y
  have hb : ρ b ≠ 0 := by
    have h : ρ (M.toAffine.negY X Y) = (W.reduction O).toAffine.negY (ρ X) (ρ Y) :=
      (Affine.map_negY (W' := M.toAffine) ρ X Y).symm
    simpa only [b, map_sub, h, sub_ne_zero] using hrY
  obtain ⟨L,hL,hrL⟩ := choose_integral_division a b hb
  have hny : f (M.toAffine.negY X Y) = W.toAffine.negY (X : K) (Y : K) := by
    have h := (Affine.map_negY (W' := M.toAffine) f X Y).symm
    change f (M.toAffine.negY X Y) = (M.map f).toAffine.negY (X : K) (Y : K) at h
    rwa [hM] at h
  have hY : (Y : K) ≠ W.toAffine.negY (X : K) (Y : K) := by
    intro h
    have h' : Y = M.toAffine.negY X Y := Subtype.ext (h.trans hny.symm)
    exact hb (by simp only [b, ← h', sub_self, map_zero])
  refine nativeSmoothSpecializes_affine_sum_of_slope W X Y X Y L hP hP hR hR
    (fun h => hY h.2) (fun h => hrY h.2) ?_ ?_
  · rw [Affine.slope_of_Y_ne rfl hY]
    change f L = _
    change f L = f a / f b at hL
    rw [hL]
    have hFA : f a = -affineGradientX W (X : K) (Y : K) := by
      change f (-affineGradientX M X Y) = _
      rw [map_neg, affineGradientX_map f M X Y, hM]
      rfl
    have hFB : f b = (Y : K) - W.toAffine.negY (X : K) (Y : K) := by
      change f (Y - M.toAffine.negY X Y) = _
      rw [map_sub, hny]
      rfl
    rw [hFA, hFB]
    change -(W.a₁ * (Y : K) - (3 * (X : K)^2 + 2 * W.a₂ * (X : K) + W.a₄)) / _ =
      (3 * (X : K)^2 + 2 * W.a₂ * (X : K) + W.a₄ - W.a₁ * (Y : K)) / _
    ring
  · rw [Affine.slope_of_Y_ne rfl hrY, hrL]
    have hRA : ρ a = -affineGradientX (W.reduction O) (ρ X) (ρ Y) := by
      change ρ (-affineGradientX M X Y) = _
      rw [map_neg, affineGradientX_map ρ M X Y]
      rfl
    have hRB : ρ b = ρ Y - (W.reduction O).toAffine.negY (ρ X) (ρ Y) := by
      change ρ (Y - M.toAffine.negY X Y) = _
      rw [map_sub, ← Affine.map_negY]
      rfl
    rw [hRA, hRB]
    let R := W.reduction O
    change -(R.a₁ * ρ Y - (3 * (ρ X)^2 + 2 * R.a₂ * ρ X + R.a₄)) / _ =
      (3 * (ρ X)^2 + 2 * R.a₂ * ρ X + R.a₄ - R.a₁ * ρ Y) / _
    ring

end SmoothGroup


section SmoothReductionHom
open WeierstrassCurve Set IsLocalRing
open scoped Classical Padic
open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsDiscreteValuationRing (integers K)]

local notation "O" => integers K
local notation "k" => ResidueField O
local notation "ρ" => residue O

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [CompleteSpace F] [IsAlgClosed F] [CharZero F]
variable (f : K →+* F) (hfn : ∀ x, ‖f x‖ = ‖x‖)

omit [CompleteSpace K] in
private theorem nativeAffineResidueDisk_iff_specializes (W : WeierstrassCurve K)
    [W.IsMinimal O] (X Y : O) (h : (W.reduction O).toAffine.Nonsingular (ρ X) (ρ Y))
    (P : W.toAffine.Point) :
    P ∈ nativeAffineResidueDisk W X Y ↔ nativeSmoothSpecializes W P (.some _ _ h) := by
  cases P with
  | zero =>
    constructor
    · rintro ⟨U, V, hU, he, _⟩
      cases he
    · exact False.elim
  | some u v hP =>
    constructor
    · rintro ⟨U,V,hUV,he,hX,hY⟩
      obtain ⟨e₁,e₂⟩ : (U : K) = u ∧ (V : K) = v := by
        simpa only [Affine.Point.some.injEq] using he.symm
      exact ⟨U,V,e₁,e₂,hX,hY⟩
    · rintro ⟨U,V,hU,hV,hX,hY⟩
      subst u
      subst v
      exact ⟨U,V,hP,rfl,hX,hY⟩

omit [CompleteSpace K] in
private theorem nativeSmoothSpecializes_chooseUnit (W : WeierstrassCurve K)
    [W.IsMinimal O] (X Y : O) (h : (W.reduction O).toAffine.Nonsingular (ρ X) (ρ Y)) :
    ∃ useX : Bool, affineComplementaryUnit W (X : K) (Y : K) useX := by
  rcases ((W.reduction O).toAffine.nonsingular_iff' _ _).mp h |>.2 with hx | hy
  · exact ⟨false,(affineComplementaryUnit_iff W X Y false).mpr hx⟩
  · exact ⟨true,(affineComplementaryUnit_iff W X Y true).mpr hy⟩

include f hfn

theorem nativeAddInfinity_preserves_smoothSpecialization (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P Q : W.toAffine.Point}
    {R : (W.reduction O).toAffine.Point} (hP : nativeSmoothSpecializes W P R)
    (hQ : nativeProjectiveSpecializesInfinity W Q) : nativeSmoothSpecializes W (P + Q) R := by
  cases R with
  | zero =>
    apply (nativeSmoothSpecializes_zero_iff W _).mpr
    exact (nativeFormalDisc_add_isometry_of_algClosed f hfn W).1 P Q
      ((nativeSmoothSpecializes_zero_iff W _).mp hP) hQ
  | some r s hR =>
    cases P with
    | zero => exact False.elim hP
    | some x y h =>
      obtain ⟨X,Y,hX,hY,hρX,hρY⟩ := hP
      subst x
      subst y
      subst r
      subst s
      obtain ⟨b,hb⟩ := nativeSmoothSpecializes_chooseUnit W X Y hR
      apply (nativeAffineResidueDisk_iff_specializes W X Y hR _).mp
      exact (nativeTranslate_identity_to_affineResidue W X Y h b hb).1 Q hQ

theorem nativeSame_smoothSpecialization_translate (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P Q : W.toAffine.Point}
    {R : (W.reduction O).toAffine.Point} (hP : nativeSmoothSpecializes W P R)
    (hQ : nativeSmoothSpecializes W Q R) :
    ∃ S : W.toAffine.Point, nativeProjectiveSpecializesInfinity W S ∧ P + S = Q := by
  cases R with
  | zero =>
    have ha := (nativeSmoothSpecializes_zero_iff W _).mp hP
    have hb := (nativeSmoothSpecializes_zero_iff W _).mp hQ
    have hn := (nativeFormalDisc_add_isometry_of_algClosed f hfn W).2.1 P ha
    exact ⟨-P+Q,(nativeFormalDisc_add_isometry_of_algClosed f hfn W).1 _ _ hn hb,by abel⟩
  | some r s hR =>
    cases P with
    | zero => exact False.elim hP
    | some x y h =>
      obtain ⟨X,Y,hX,hY,hρX,hρY⟩ := hP
      subst x
      subst y
      subst r
      subst s
      obtain ⟨b,hb⟩ := nativeSmoothSpecializes_chooseUnit W X Y hR
      exact (nativeTranslate_identity_to_affineResidue W X Y h b hb).2.1 Q
        ((nativeAffineResidueDisk_iff_specializes W X Y hR Q).mpr hQ)

omit [CompleteSpace K] in
theorem nativeSmoothSpecializes_neg_of_algClosed (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point}
    {R : (W.reduction O).toAffine.Point} (hP : nativeSmoothSpecializes W P R) :
    nativeSmoothSpecializes W (-P) (-R) := by
  cases R with
  | zero =>
    change nativeSmoothSpecializes W (-P) 0
    apply (nativeSmoothSpecializes_zero_iff W _).mpr
    exact (nativeFormalDisc_add_isometry_of_algClosed f hfn W).2.1 P
      ((nativeSmoothSpecializes_zero_iff W _).mp hP)
  | some r s hR =>
    cases P with
    | zero => exact False.elim hP
    | some x y h =>
      obtain ⟨X,Y,hX,hY,hρX,hρY⟩ := hP
      subst x
      subst y
      subst r
      subst s
      rw [Affine.Point.neg_some, Affine.Point.neg_some]
      let M := W.integralModel O
      let f := algebraMap O K
      have hM : M.map f = W := baseChange_integralModel_eq O W
      refine ⟨X,M.toAffine.negY X Y,rfl,?_,rfl,?_⟩
      · have hn := (Affine.map_negY (W' := M.toAffine) f X Y).symm
        change f (M.toAffine.negY X Y) = (M.map f).toAffine.negY (X : K) (Y : K) at hn
        rwa [hM] at hn
      · exact (Affine.map_negY (W' := M.toAffine) ρ X Y).symm

/-- Specialization is compatible with the actual group law on the
nonsingular points of the chosen minimal Weierstrass equation. -/
theorem nativeSmoothSpecializes_add_of_algClosed (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P Q : W.toAffine.Point}
    {R S : (W.reduction O).toAffine.Point} (hP : nativeSmoothSpecializes W P R)
    (hQ : nativeSmoothSpecializes W Q S) :
    nativeSmoothSpecializes W (P + Q) (R + S) := by
  cases R with
  | zero =>
    change nativeSmoothSpecializes W P 0 at hP
    rw [show (Affine.Point.zero : (W.reduction O).toAffine.Point) = 0 from rfl, zero_add, add_comm]
    exact nativeAddInfinity_preserves_smoothSpecialization f hfn W hQ ((nativeSmoothSpecializes_zero_iff W _).mp hP)
  | some r s hR =>
    cases S with
    | zero =>
      change nativeSmoothSpecializes W Q 0 at hQ
      rw [show (Affine.Point.zero : (W.reduction O).toAffine.Point) = 0 from rfl, add_zero]
      exact nativeAddInfinity_preserves_smoothSpecialization f hfn W hP ((nativeSmoothSpecializes_zero_iff W _).mp hQ)
    | some t w hS =>
      cases P with
      | zero => exact False.elim hP
      | some x y h =>
        cases Q with
        | zero => exact False.elim hQ
        | some u v h' =>
          obtain ⟨X,Y,hX,hY,hρX,hρY⟩ := hP
          obtain ⟨U,V,hU,hV,hρU,hρV⟩ := hQ
          subst x; subst y; subst u; subst v
          subst r; subst s; subst t; subst w
          by_cases hxr : ρ X = ρ U
          · let PP := Affine.Point.some (X : K) (Y : K) h
            let QQ := Affine.Point.some (U : K) (V : K) h'
            let RR := Affine.Point.some (ρ X) (ρ Y) hR
            let SS := Affine.Point.some (ρ U) (ρ V) hS
            have hP' : nativeSmoothSpecializes W PP RR := ⟨X,Y,rfl,rfl,rfl,rfl⟩
            have hQ' : nativeSmoothSpecializes W QQ SS := ⟨U,V,rfl,rfl,rfl,rfl⟩
            change nativeSmoothSpecializes W (PP + QQ) (RR + SS)
            by_cases hr : SS = -RR
            · have hPR := nativeSmoothSpecializes_neg_of_algClosed f hfn W hP'
              obtain ⟨T,hT,he⟩ := nativeSame_smoothSpecialization_translate f hfn W (hr.symm ▸ hPR) hQ'
              rw [← he, hr, add_neg_cancel, ← add_assoc, add_neg_cancel, zero_add]
              exact (nativeSmoothSpecializes_zero_iff W _).mpr hT
            · have hrs : RR = SS := by
                rcases (Affine.Point.X_eq_iff (h₁ := hR) (h₂ := hS)).mp hxr with eq | inv
                · exact eq
                · have inv' : RR = -SS := inv
                  exact (hr ((neg_neg SS).symm.trans (congrArg Neg.neg inv'.symm))).elim
              have hy_not : ρ Y ≠ (W.reduction O).toAffine.negY (ρ X) (ρ Y) := by
                intro hy_eq
                apply hr
                rw [← hrs]
                change Affine.Point.some (ρ X) (ρ Y) hR = -Affine.Point.some (ρ X) (ρ Y) hR
                rw [Affine.Point.neg_some]
                rw [Affine.Point.some.injEq]
                exact ⟨rfl,hy_eq⟩
              have hdouble := nativeSmoothSpecializes_affine_double_of_not_selfInverse W h hR hy_not
              obtain ⟨T,hT,he⟩ := nativeSame_smoothSpecialization_translate f hfn W hP' (hrs.symm ▸ hQ')
              rw [← he, ← hrs, ← add_assoc]
              exact nativeAddInfinity_preserves_smoothSpecialization f hfn W hdouble hT
          · exact nativeSmoothSpecializes_affine_sum_distinctX W h h' hR hS hxr

/-- The genuine local subgroup E₀: precisely the points whose projective
specializations lie on the nonsingular special fiber. -/
def nativeSmoothReductionSubgroup_of_algClosed (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] : AddSubgroup W.toAffine.Point where
  carrier := {P | ∃ R, nativeSmoothSpecializes W P R}
  zero_mem' := ⟨0,trivial⟩
  add_mem' := by
    rintro P Q ⟨R,hR⟩ ⟨S,hS⟩
    exact ⟨R+S,nativeSmoothSpecializes_add_of_algClosed f hfn W hR hS⟩
  neg_mem' := by
    rintro P ⟨R,hR⟩
    exact ⟨-R,nativeSmoothSpecializes_neg_of_algClosed f hfn W hR⟩

/-- The reduction map on the actual group of points specializing to the
smooth locus, with the group law proved above. -/
def nativeSmoothReductionHom_of_algClosed (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    nativeSmoothReductionSubgroup_of_algClosed f hfn W →+ (W.reduction O).toAffine.Point where
  toFun P := nativeSmoothReduction W ⟨P.val, P.property⟩
  map_zero' :=
    nativeSmoothSpecializes_unique W (⟨(0 : W.toAffine.Point), ⟨0, trivial⟩⟩ :
      NativeSmoothDomain W).property.choose_spec trivial
  map_add' P Q := by
    let A : NativeSmoothDomain W := ⟨P.val, P.property⟩
    let B : NativeSmoothDomain W := ⟨Q.val, Q.property⟩
    let C : NativeSmoothDomain W := ⟨(P + Q).val, (P + Q).property⟩
    exact nativeSmoothSpecializes_unique W C.property.choose_spec
      (nativeSmoothSpecializes_add_of_algClosed f hfn W A.property.choose_spec B.property.choose_spec)

theorem nativeSmoothReductionHom_of_algClosed_surjective (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    Function.Surjective (nativeSmoothReductionHom_of_algClosed f hfn W) := by
  intro Q
  obtain ⟨P, hP⟩ := nativeSmoothReduction_surjective W Q
  exact ⟨⟨P.val, P.property⟩, hP⟩

theorem nativeSmoothReductionHom_of_algClosed_eq_zero_iff (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (P : nativeSmoothReductionSubgroup_of_algClosed f hfn W) :
    nativeSmoothReductionHom_of_algClosed f hfn W P = 0 ↔ nativeProjectiveSpecializesInfinity W P.val :=
  nativeSmoothReduction_eq_zero_iff W ⟨P.val, P.property⟩

/-- The actual inclusion of the identity residue disk into the smooth locus. -/
def nativeFormalDisc_inclusion_of_algClosed (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    nativeFormalDisc_of_algClosed f hfn W →+ nativeSmoothReductionSubgroup_of_algClosed f hfn W :=
  (nativeFormalDisc_of_algClosed f hfn W).subtype.codRestrict
    (nativeSmoothReductionSubgroup_of_algClosed f hfn W)
    (fun P ↦ ⟨0, (nativeSmoothSpecializes_zero_iff W P.val).mpr P.property⟩)

/-- The native smooth-reduction sequence. The isometric embedding is an
auxiliary tool for closure and does not occur in the carrier or pointwise map. -/
theorem nativeSmoothReduction_shortExact_of_algClosed (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    Function.Injective (nativeFormalDisc_inclusion_of_algClosed f hfn W) ∧
    Function.Exact (nativeFormalDisc_inclusion_of_algClosed f hfn W)
      (nativeSmoothReductionHom_of_algClosed f hfn W) ∧
    Function.Surjective (nativeSmoothReductionHom_of_algClosed f hfn W) := by
  refine ⟨?_, ?_, nativeSmoothReductionHom_of_algClosed_surjective f hfn W⟩
  · intro P Q h
    exact Subtype.ext (congrArg (fun T : nativeSmoothReductionSubgroup_of_algClosed f hfn W ↦ T.val) h)
  · intro P
    constructor
    · intro h
      exact ⟨⟨P.val, (nativeSmoothReductionHom_of_algClosed_eq_zero_iff f hfn W P).mp h⟩,
        Subtype.ext rfl⟩
    · rintro ⟨Q, rfl⟩
      exact (nativeSmoothReductionHom_of_algClosed_eq_zero_iff f hfn W _).mpr Q.property

end SmoothReductionHom

section RationalPadicSpecialization
open WeierstrassCurve Set IsLocalRing
open scoped Classical Padic
open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable {p : ℕ} [Fact p.Prime]

local notation "K" => ℚ_[p]
local notation "O" => integers K


local notation "ι" => (algebraMap ℚ_[p] ℂ_[p])
local notation "hι" => (PadicComplex.norm_extends' p)

theorem addInfinity_preserves_smoothSpecialization (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P Q : W.toAffine.Point}
    {R : (W.reduction O).toAffine.Point} (hP : nativeSmoothSpecializes W P R)
    (hQ : nativeProjectiveSpecializesInfinity W Q) : nativeSmoothSpecializes W (P + Q) R :=
  nativeAddInfinity_preserves_smoothSpecialization ι hι W hP hQ

theorem same_smoothSpecialization_translate (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P Q : W.toAffine.Point}
    {R : (W.reduction O).toAffine.Point} (hP : nativeSmoothSpecializes W P R)
    (hQ : nativeSmoothSpecializes W Q R) :
    ∃ S : W.toAffine.Point, nativeProjectiveSpecializesInfinity W S ∧ P + S = Q :=
  nativeSame_smoothSpecialization_translate ι hι W hP hQ

theorem padicNativeSmoothSpecializes_add (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P Q : W.toAffine.Point}
    {R S : (W.reduction O).toAffine.Point} (hP : nativeSmoothSpecializes W P R)
    (hQ : nativeSmoothSpecializes W Q S) :
    nativeSmoothSpecializes W (P + Q) (R + S) :=
  nativeSmoothSpecializes_add_of_algClosed ι hι W hP hQ

def padicNativeSmoothReductionSubgroup (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] : AddSubgroup W.toAffine.Point :=
  nativeSmoothReductionSubgroup_of_algClosed ι hι W

/-- Reduction on the rational p-adic smooth subgroup, using the same
specialization map as the integral atlas. -/
def padicNativeSmoothReductionHom (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    padicNativeSmoothReductionSubgroup W →+ (W.reduction O).toAffine.Point :=
  nativeSmoothReductionHom_of_algClosed ι hι W

theorem padicNativeSmoothReductionHom_apply_iff (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (P : padicNativeSmoothReductionSubgroup W)
    (Q : (W.reduction O).toAffine.Point) :
    padicNativeSmoothReductionHom W P = Q ↔ nativeSmoothSpecializes W P.val Q := by
  have hP : nativeSmoothSpecializes W P.val (padicNativeSmoothReductionHom W P) :=
    (⟨P.val, P.property⟩ : NativeSmoothDomain W).property.choose_spec
  exact ⟨fun h ↦ h ▸ hP, nativeSmoothSpecializes_unique W hP⟩

def padicNativeFormalDisc_inclusion (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    padicNativeFormalDisc p W →+ padicNativeSmoothReductionSubgroup W :=
  nativeFormalDisc_inclusion_of_algClosed ι hι W

/-- The rational p-adic short exact sequence, used by the local measure comparison. -/
theorem padicNativeSmoothReduction_shortExact (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    Function.Injective (padicNativeFormalDisc_inclusion W) ∧
    Function.Exact (padicNativeFormalDisc_inclusion W) (padicNativeSmoothReductionHom W) ∧
    Function.Surjective (padicNativeSmoothReductionHom W) :=
  nativeSmoothReduction_shortExact_of_algClosed ι hι W

end RationalPadicSpecialization

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
