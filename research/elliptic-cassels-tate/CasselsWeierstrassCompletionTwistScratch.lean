import CasselsWeierstrassRestrictedTwistScratch
import CasselsScalarIdelePrimitiveScratch
import Mathlib.Algebra.Group.Action.Units

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassCompletionTwistScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsNativeUnitPrimitiveScratch CasselsNativeScalarLiftScratch
open CasselsActualIdeleSequenceScratch CasselsScalarIdelePrimitiveScratch
open CasselsScalarObstructionLiftScratch
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)

/-- The coefficient algebra of the actual completion, through the
given finite extension K ⊂ L, without changing its metric model. -/
abbrev completionAlg (w : Place L) : Algebra K w.Completion :=
  ((algebraMap L w.Completion).comp (algebraMap K L)).toAlgebra

private theorem completionTower (w : Place L) :
    letI := completionAlg (K := K) w
    IsScalarTower K L w.Completion := by
  letI := completionAlg (K := K) w
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

abbrev completionInclusion (w : Place L) :
    letI := completionAlg (K := K) w
    L →ₐ[K] w.Completion :=
  letI := completionAlg (K := K) w
  letI := completionTower (K := K) w
  IsScalarTower.toAlgHom K L w.Completion

private def completionAut (w : Place L) (g : stabilizer G w) :
    letI := completionAlg (K := K) w
    Gal(w.Completion/K) :=
  letI := completionAlg (K := K) w
  { Place.mapEquiv g.val.toRingEquiv (Place.stabilizer_comap g) with
    commutes' x := by
      change Place.map (g.val : L →+* L) (Place.stabilizer_comap g)
        (algebraMap L w.Completion (algebraMap K L x)) =
          algebraMap L w.Completion (algebraMap K L x)
      rw [Place.map_algebraMap]
      exact congrArg (algebraMap L w.Completion) (g.val.commutes x) }

def completionAutHom (w : Place L) :
    letI := completionAlg (K := K) w
    stabilizer G w →* Gal(w.Completion/K) :=
  letI := completionAlg (K := K) w
  { toFun := completionAut w
    map_one' := AlgEquiv.ext (fun x => by
      change Place.map (RingHom.id L) w.comap_id x = x
      rw [Place.map_id]
      rfl)
    map_mul' g k := AlgEquiv.ext (Place.map_comp_apply _ _
      (Place.stabilizer_comap k) (Place.stabilizer_comap g)) }

private theorem completionAut_natural (w : Place L) (g : stabilizer G w) :
    letI := completionAlg (K := K) w
    (completionInclusion w).comp g.val.toAlgHom =
      (completionAutHom w g).toAlgHom.comp (completionInclusion w) := by
  letI := completionAlg (K := K) w
  apply AlgHom.ext
  intro x
  change algebraMap L w.Completion (g.val x) =
    Place.map (g.val : L →+* L) (Place.stabilizer_comap g) (algebraMap L w.Completion x)
  exact (Place.map_algebraMap (g.val : L →+* L) (Place.stabilizer_comap g) x).symm

/-- Completion of actual coefficients intertwines the
original stabilizer action and the completion automorphisms. -/
theorem completionInclusion_equivariant (w : Place L) (g : stabilizer G w) :
    letI := completionAlg (K := K) w
    (completionInclusion w).comp g.val.toAlgHom =
      (completionAutHom w g).toAlgHom.comp (completionInclusion w) :=
  completionAut_natural w g

variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local notation "V" => W.baseChange L
local notation "Fcal" => Affine.FunctionField V

private abbrev GlobalCocycle := PointCocycle W (MonoidHom.id G)

def localCocycle (a : GlobalCocycle W (L := L)) (w : Place L) :
    letI := completionAlg (K := K) w
    PointCocycle W (completionAutHom w) :=
  letI := completionAlg (K := K) w
  a.push W (MonoidHom.id G) (completionAutHom w) (stabilizer G w).subtype
    (completionInclusion w) (completionAut_natural w)

def hasLocalTwistedPoint (a : GlobalCocycle W (L := L)) (w : Place L) : Prop :=
  letI := completionAlg (K := K) w
  ∃ Q : Affine.Point (W.baseChange w.Completion),
    ∀ g : stabilizer G w,
      (localCocycle W a w).toFun g +
        CasselsWeierstrassTwistScratch.pointCoeff W (completionAutHom w g) Q = Q

@[instance_reducible]
def twistedUnits (a : GlobalCocycle W (L := L)) : MulDistribMulAction G Fcalˣ :=
  letI := twistAction W (MonoidHom.id G) a
  Units.mulDistribMulActionRight

private theorem constant_equivariant (a : GlobalCocycle W (L := L))
    (g : G) (x : Lˣ) :
    letI := twistedUnits W a
    Units.map (algebraMap L Fcal).toMonoidHom (g • x) = g • Units.map (algebraMap L Fcal).toMonoidHom x := by
  letI := twistedUnits W a
  apply Units.ext
  change algebraMap L Fcal (g x.val) =
    twistMap W (MonoidHom.id G) a g (algebraMap L Fcal x.val)
  exact (twistMap_constant W (MonoidHom.id G) a g x.val).symm

def localEvaluation (w : Place L) :
    letI := completionAlg (K := K) w
    Affine.Point (W.baseChange w.Completion) → Fcalˣ →* w.Completionˣ :=
  letI := completionAlg (K := K) w
  fun Q => (angularAt W Q).comp (Units.map (functionFieldMap W (completionInclusion w)).toMonoidHom)

private theorem localEvaluation_constant (w : Place L)
    (Q : letI := completionAlg (K := K) w; Affine.Point (W.baseChange w.Completion)) (x : Lˣ) :
    localEvaluation W w Q (Units.map (algebraMap L Fcal).toMonoidHom x) = Idele.diag x w := by
  letI := completionAlg (K := K) w
  let ν := completionInclusion (K := K) w
  let Vw := W.baseChange w.Completion
  let Fw := Affine.FunctionField Vw
  have h : Units.map (functionFieldMap W ν).toMonoidHom (Units.map (algebraMap L Fcal).toMonoidHom x) =
      Units.map (algebraMap w.Completion Fw).toMonoidHom (Units.map ν.toMonoidHom x) :=
    Units.ext (functionFieldMap_coefficient W ν (x : L))
  change angularAt W Q (Units.map (functionFieldMap W ν).toMonoidHom
      (Units.map (algebraMap L Fcal).toMonoidHom x)) = _
  exact (congrArg (angularAt W Q) h).trans (angularAt_constant W Q (Units.map ν.toMonoidHom x))

private theorem localEvaluation_equivariant (a : GlobalCocycle W (L := L)) (w : Place L)
    (Q : letI := completionAlg (K := K) w; Affine.Point (W.baseChange w.Completion))
    (s : stabilizer G w)
    (hQ : letI := completionAlg (K := K) w
      (localCocycle W a w).toFun s +
        CasselsWeierstrassTwistScratch.pointCoeff W (completionAutHom w s) Q = Q)
    (f : Fcalˣ) :
    letI := twistedUnits W a
    Place.mapUnits (Place.stabilizer_comap s) (localEvaluation W w Q f) =
      localEvaluation W w Q (s.val • f) := by
  letI := twistedUnits W a
  letI := completionAlg (K := K) w
  let ν := completionInclusion (K := K) w
  let η := completionAutHom (K := K) w
  let aw := localCocycle W a w
  let f' := Units.map (functionFieldMap W ν).toMonoidHom f
  have he : Units.map (functionFieldMap W ν).toMonoidHom (s.val • f) =
      Units.map (twistMap W η aw s).toMonoidHom f' := by
    apply Units.ext
    exact twistMap_push W (MonoidHom.id G) η (stabilizer G w).subtype ν
      (completionAut_natural w) a s f.val
  have hr := angularAt_equivariant W η aw s Q hQ f'
  change Units.map (η s).toAlgHom (angularAt W Q f') =
    angularAt W Q (Units.map (functionFieldMap W ν).toMonoidHom (s.val • f))
  exact hr.symm.trans (congrArg (angularAt W Q) he.symm)

/-- Local rational points of the actual finite twists provide the
idèle primitive required by the scalar-vanishing theorem. This does
not yet infer those local points from the absolute Sha condition. -/
theorem exists_idele_primitive_of_twisted_points (a : GlobalCocycle W (L := L))
    (r : ∀ v : Place K, Place.Above (algebraMap K L) v)
    (hLocal : ∀ v : Place K, hasLocalTwistedPoint W a (r v).val) :
    letI := twistedUnits W a
    ∀ (f : G → G → Fcalˣ) (u : G → G → G → Lˣ),
      (∀ g h k, differential2 (MulDistribMulAction.toMulAut G Fcalˣ) f g h k =
        Units.map (algebraMap L Fcal).toMonoidHom (u g h k)) →
      ∃ J : G → G → ideleRep K L, ∀ g h k, d₂ (action (ideleRep K L)) J g h k =
        (principalRepMap (K := K) (L := L)).hom (Additive.ofMul (u g h k)) := by
  letI := twistedUnits W a
  intro f u hf
  choose Q hQ using hLocal
  let b (v : Place K) := localEvaluation W (r v).val (Q v)
  refine exists_idele_primitive_from_local_evaluation r b ?_ (Units.map (algebraMap L Fcal).toMonoidHom)
    (constant_equivariant W a) (fun v x => localEvaluation_constant W (r v).val (Q v) x) f u hf
  intro v s hs z
  exact localEvaluation_equivariant W a (r v).val (Q v) ⟨s,hs⟩ (hQ v ⟨s,hs⟩) z

#print axioms completionAut_natural
#print axioms exists_idele_primitive_of_twisted_points

end CasselsWeierstrassCompletionTwistScratch
