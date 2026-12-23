import CasselsFiniteLineScalarBoundaryScratch
import CasselsCasselsTateScalarObstructionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCorrectedLineCocycleScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsTwistedLineCochainScratch CasselsGeometricLineScalarCocycleScratch
open CasselsCasselsTateScalarObstructionScratch CasselsNativeScalarLiftScratch
open CasselsScalarInflationNativeScratch CasselsIdeleClassTowerScratch
open CasselsNativeUnitPrimitiveScratch CasselsScalarObstructionLiftScratch
open scoped Classical

private theorem differential2_div {G A : Type} [Group G] [CommGroup A] (ρ : G →* MulAut A)
    (f t : G → G → A) (g h k : G) :
    differential2 ρ (fun i j => f i j / t i j) g h k =
      differential2 ρ f g h k / differential2 ρ t g h k := by
  simp only [differential2,div_eq_mul_inv,map_mul,map_inv,mul_inv_rev,inv_inv]
  apply (show Function.Injective (Additive.ofMul : A → Additive A) from
    fun _ _ e => congrArg Additive.toMul e)
  simp only [ofMul_mul,ofMul_inv]
  abel

private theorem unit_differential2 {G A : Type} [Group G] [CommGroup A]
    [MulDistribMulAction G A] (f : G → G → A) (g h k : G) :
    d₂ (action (Rep.ofMulDistribMulAction G A)) (fun i j => Additive.ofMul (f i j)) g h k =
      Additive.ofMul (differential2 (MulDistribMulAction.toMulAut G A) f g h k) := by
  change Additive.ofMul (g • f h k) - Additive.ofMul (f (g*h) k) +
    Additive.ofMul (f g (h*k)) - Additive.ofMul (f g h) =
      Additive.ofMul ((g • f h k) * (f (g*h) k)⁻¹ * f g (h*k) * (f g h)⁻¹)
  simp only [sub_eq_add_neg,ofMul_mul,ofMul_inv]

private theorem map_constant_natural {K F T : Type} [Field K] [Field F] [Field T]
    [Algebra K F] [Algebra K T] (W : WeierstrassCurve.Affine K) (ν : F →ₐ[K] T) (x : Fˣ) :
    Units.map (functionFieldMap W ν).toMonoidHom
      (Units.map (algebraMap F (W.baseChange F).FunctionField).toMonoidHom x) =
    Units.map (algebraMap T (W.baseChange T).FunctionField).toMonoidHom
      (Units.map ν.toMonoidHom x) := by
  apply Units.ext
  exact functionFieldMap_coefficient W ν x.val

variable {K C T : Type} [Field K] [Field C] [Field T]
variable [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra K T] [Algebra C T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois C T] [IsGalois K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => W.baseChange C
local notation "U" => W.baseChange T
local notation "G" => Gal(C/K)
local notation "H" => Gal(T/K)

abbrev coefficientInclusion : C →ₐ[K] T := IsScalarTower.toAlgHom K C T
abbrev quotient : H →* G := quotientOnAut K C T

theorem quotient_commutes (s : H) :
    (coefficientInclusion (K := K) (C := C) (T := T)).comp
        (quotient (K := K) (C := C) s).toAlgHom =
      s.toAlgHom.comp coefficientInclusion :=
  AlgHom.ext (s.restrictNormal_commutes C)

def extendPointCocycle (a : PointCocycle W (MonoidHom.id G)) :
    PointCocycle W (MonoidHom.id H) :=
  a.push W (MonoidHom.id G) (MonoidHom.id H) quotient coefficientInclusion quotient_commutes

/-- Dividing the line lift by a scalar primitive produces a genuine
rational-unit 2-cocycle for the actual twisted function action. -/
theorem corrected_line_differential (a b : PointCocycle W (MonoidHom.id G))
    (u : G → G → G → Cˣ)
    (hf :
      letI := rationalUnitAction W a
      ∀ g h k, differential2 (MulDistribMulAction.toMulAut G (Affine.FunctionField V)ˣ)
        (lineCochain W (MonoidHom.id G) a b) g h k =
        Units.map (algebraMap C (Affine.FunctionField V)).toMonoidHom (u g h k))
    (t : H → H → Additive Tˣ)
    (ht : ∀ g h k, d₂ (action (Rep.ofAlgebraAutOnUnits K T)) t g h k =
      (principalInflationCoeff K C T).hom
        (Additive.ofMul (u (quotient g) (quotient h) (quotient k)))) :
    let a' := extendPointCocycle W (T := T) a
    let b' := extendPointCocycle W (T := T) b
    letI := rationalUnitAction W a'
    ∀ g h k, differential2 (MulDistribMulAction.toMulAut H (Affine.FunctionField U)ˣ)
      (fun s z => lineCochain W (MonoidHom.id H) a' b' s z /
        Units.map (algebraMap T (Affine.FunctionField U)).toMonoidHom (t s z).toMul) g h k = 1 := by
  let a' := extendPointCocycle W (T := T) a
  let b' := extendPointCocycle W (T := T) b
  letI := rationalUnitAction W a
  letI := rationalUnitAction W a'
  let f := lineCochain W (MonoidHom.id G) a b
  let f' := lineCochain W (MonoidHom.id H) a' b'
  let ν : C →ₐ[K] T := coefficientInclusion
  let q : H →* G := quotient
  let i := Units.map (functionFieldMap W ν).toMonoidHom
  let c := Units.map (algebraMap T (Affine.FunctionField U)).toMonoidHom
  let α := MulDistribMulAction.toMulAut G (Affine.FunctionField V)ˣ
  let β := MulDistribMulAction.toMulAut H (Affine.FunctionField U)ˣ
  let γ := MulDistribMulAction.toMulAut H Tˣ
  have hif (g h : H) : i (f (q g) (q h)) = f' g h :=
    lineCochain_push W (MonoidHom.id G) (MonoidHom.id H) q ν quotient_commutes a b g h
  have hi (g : H) (x : (Affine.FunctionField V)ˣ) : i (α (q g) x) = β g (i x) := by
    apply Units.ext
    exact twistMap_push W (MonoidHom.id G) (MonoidHom.id H) q ν quotient_commutes a g x.val
  have hc (g : H) (x : Tˣ) : c (γ g x) = β g (c x) :=
    Units.ext (twistMap_constant W (MonoidHom.id H) a' g x.val).symm
  have hp (g h k : H) : differential2 β f' g h k =
      c (Units.map ν.toMonoidHom (u (q g) (q h) (q k))) := by
    have hh : i (differential2 α f (q g) (q h) (q k)) = differential2 β f' g h k := by
      simp only [differential2,map_mul,map_inv,hi]
      simp only [← q.map_mul,hif]
    rw [← hh,hf]
    exact map_constant_natural W ν _
  let t₀ (s z : H) : Tˣ := (t s z).toMul
  change ∀ g h k : H, differential2 β (fun s z => f' s z / c (t₀ s z)) g h k = 1
  intro g h k
  have ht' : differential2 γ t₀ g h k =
        Units.map ν.toMonoidHom (u (q g) (q h) (q k)) := by
    have e := ht g h k
    change d₂ (action (Rep.ofMulDistribMulAction H Tˣ))
      (fun s z => Additive.ofMul (t₀ s z)) g h k =
        Additive.ofMul (Units.map ν.toMonoidHom (u (q g) (q h) (q k))) at e
    exact congrArg Additive.toMul ((unit_differential2 t₀ g h k).symm.trans e)
  rw [differential2_div,differential2_map γ β c hc t₀ g h k,hp,ht',div_self']

/-- The same actual corrected line lift packaged as a native
degree-two group cocycle, not just a formal scalar equation. -/
def lineH2Cocycle (a' b' : PointCocycle W (MonoidHom.id H))
    (t : H → H → Tˣ)
    (ht :
      letI := rationalUnitAction W a'
      ∀ g h k, differential2 (MulDistribMulAction.toMulAut H (Affine.FunctionField U)ˣ)
        (fun s z => lineCochain W (MonoidHom.id H) a' b' s z /
          Units.map (algebraMap T (Affine.FunctionField U)).toMonoidHom (t s z)) g h k = 1) :
    letI := rationalUnitAction W a'
    cocycles₂ (Rep.ofMulDistribMulAction H (Affine.FunctionField U)ˣ) := by
  letI := rationalUnitAction W a'
  let f s z := lineCochain W (MonoidHom.id H) a' b' s z /
    Units.map (algebraMap T (Affine.FunctionField U)).toMonoidHom (t s z)
  refine ⟨fun p => Additive.ofMul (f p.1 p.2), (native_cocycle_iff_d2 _ _).2 fun g h k => ?_⟩
  change d₂ (action (Rep.ofMulDistribMulAction H (Affine.FunctionField U)ˣ))
    (fun s z => Additive.ofMul (f s z)) g h k = _
  rw [unit_differential2,ht g h k]
  rfl

#print axioms corrected_line_differential
#print axioms lineH2Cocycle

end CasselsCorrectedLineCocycleScratch
