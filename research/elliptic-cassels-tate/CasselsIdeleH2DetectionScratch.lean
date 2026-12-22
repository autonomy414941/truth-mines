import CasselsIdeleOrbitH2Scratch
import CasselsIdeleLocalPrimitiveUnitsScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

set_option autoImplicit false
noncomputable section

namespace CasselsIdeleH2DetectionScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdeleSequenceScratch
open CasselsIdeleOrbitH2Scratch CasselsIdeleLocalPrimitiveUnitsScratch
open CategoryTheory Rep groupCohomology Filter MulAction
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)
local notation "i" => algebraMap K L

abbrev D (w : Place L) := stabilizer G w

/-- The actual stabilizer of a global place, equipped with the exact
action on the units of the completion, before converting the group to
the Galois group of the completion extension. -/
@[instance_reducible]
def localAction (w : Place L) : MulDistribMulAction (D (K := K) w) w.Completionˣ where
  smul g := Place.mapUnits (Place.stabilizer_comap g)
  one_smul x := Place.mapUnits_id w x
  mul_smul g h x := Place.mapUnits_comp (Place.stabilizer_comap h) (Place.stabilizer_comap g) x
  smul_one g := map_one (Place.mapUnits (Place.stabilizer_comap g))
  smul_mul g := map_mul (Place.mapUnits (Place.stabilizer_comap g))

abbrev localRep (w : Place L) : Rep ℤ (D (K := K) w) :=
  letI := localAction (K := K) w
  Rep.ofMulDistribMulAction (D (K := K) w) w.Completionˣ

/-- Evaluation is equivariant only after actual restriction of the
idele action to the stabilizer of the evaluated place. -/
def evalRep (w : Place L) :
    Rep.res (D (K := K) w).subtype (ideleRep K L) ⟶ localRep (K := K) w :=
  Rep.ofHom ⟨(Idele.eval w).toAdditive.toIntLinearMap, fun g => by
    apply LinearMap.ext
    intro a
    let b : Additive (Idele L) := a
    change Additive.ofMul ((g.val • b.toMul) w) =
      Additive.ofMul (Place.mapUnits (Place.stabilizer_comap g) (b.toMul w))
    rw [Idele.smul_def,Idele.map_apply_of (Place.stabilizer_comap g)]⟩

/-- The honest native localization map in cohomological degree two. -/
def localize (w : Place L) : H2 (ideleRep K L) ⟶ H2 (localRep (K := K) w) :=
  groupCohomology.map (D (K := K) w).subtype (evalRep w) 2

/-- Identifies the target with actual (relative) local Brauer cohomology.
It uses the given completion algebra and the proved decomposition group
comparison, not a separately invented model of local cohomology. -/
def completionH2Iso {v : Place K} {w : Place L} (hw : w.comap i = v) :
    letI := Place.mapAlgebra _ hw
    H2 (localRep (K := K) w) ≅ H2 (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) := by
  let := Place.mapAlgebra _ hw
  exact groupCohomology.mapIso (Place.stabilizerEquiv hw) (LinearEquiv.refl ℤ _) (by
    intro g
    apply LinearMap.ext
    intro a
    let b : Additive w.Completionˣ := a
    change Additive.ofMul (Place.mapUnits (Place.stabilizer_comap g) b.toMul) =
      Additive.ofMul ((Place.stabilizerEquiv hw g) • b.toMul)
    rfl) 2

private def idCoeff (y : ideleRep K L) : Idele L :=
  Additive.toMul (show Additive (Idele L) from y)

private abbrev act (g : G) (a : Additive (Idele L)) : Additive (Idele L) :=
  Additive.ofMul (g • a.toMul)

private theorem local_primitive_of_zero (z : cocycles₂ (ideleRep K L)) (w : Place L)
    (hz : localize w (H2π (ideleRep K L) z) = 0) :
    ∃ a : D (K := K) w → w.Completionˣ, ∀ g h : D (K := K) w,
      a g * Place.mapUnits (Place.stabilizer_comap g) (a h) / a (g*h) =
        idCoeff (z (g.val,h.val)) w := by
  let d := groupCohomology.mapCocycles₂ (D (K := K) w).subtype (evalRep w) z
  have hz' : H2π _ d = 0 := by
    change ((H2π _ ≫ localize w) z) = 0 at hz
    rw [localize,groupCohomology.H2π_comp_map] at hz
    exact hz
  obtain ⟨b,hb⟩ := (H2π_eq_zero_iff d).1 hz'
  let B (g : D (K := K) w) : Additive w.Completionˣ := b g
  refine ⟨fun g => (B g).toMul,fun g h => ?_⟩
  have he := congrFun hb (g,h)
  change Additive.ofMul (Place.mapUnits (Place.stabilizer_comap g) (B h).toMul) -
      B (g*h) + B g = Additive.ofMul (idCoeff (z (g.val,h.val)) w) at he
  have hh := congrArg (Additive.toMul : Additive w.Completionˣ → w.Completionˣ) he
  change (Place.mapUnits (Place.stabilizer_comap g) (B h).toMul /
      (B (g*h)).toMul) * (B g).toMul = _ at hh
  rw [div_mul_eq_mul_div,mul_comm (Place.mapUnits _ _)] at hh
  exact hh

private def extend (w : Place L) (a : D (K := K) w → w.Completionˣ) (g : G) :
    w.Completionˣ := if h : g • w = w then a ⟨g,h⟩ else 1

private theorem primitive_unit_of_unit_cocycle (w : Place L)
    (a : D (K := K) w → w.Completionˣ)
    (c : D (K := K) w → D (K := K) w → w.Completionˣ)
    (h : ∀ g k, a g * Place.mapUnits (Place.stabilizer_comap g) (a k) / a (g*k) = c g k)
    (hc : ∀ g k, c g k ∈ w.subgroup) (g : D (K := K) w) : a g ∈ w.subgroup := by
  cases w with
  | inf W =>
    rw [Place.subgroup_inf]
    exact Subgroup.mem_top _
  | fin W => exact local_primitive_unit (K := K) W a c h hc g

private theorem extend_mem_subgroup {w : Place L} (a : D (K := K) w → w.Completionˣ)
    (ha : ∀ g, a g ∈ w.subgroup) (g : G) : extend w a g ∈ w.subgroup := by
  unfold extend
  split
  · exact ha _
  · exact w.subgroup.one_mem

/-- The product of the actual local relative Brauer restrictions detects
zero in native H² of ideles. This is injectivity only; it is not the
assertion that every local family is realized, or the reciprocity sum. -/
theorem ideleH2_zero_of_localize_zero (r : ∀ v : Place K, Place.Above i v)
    (x : H2 (ideleRep K L))
    (hx : ∀ v, localize (r v).val x = 0) : x = 0 := by
  revert hx
  refine H2_induction_on x (fun z hz => ?_)
  let c (g h : G) : Additive (Idele L) := z (g,h)
  have hc (g h k : G) :
      c g h + c (g*h) k = act g (c h k) + c g (h*k) := by
    have he := (mem_cocycles₂_iff _).1 z.2 g h k
    change c (g*h) k + c g h = act g (c h k) + c g (h*k) at he
    exact (add_comm _ _).trans he
  have he (v : Place K) := local_primitive_of_zero z (r v).val (hz v)
  choose a ha using he
  let u (v : Place K) (g : G) := extend (r v).val (a v) g
  let t (w : Place L) : G := (Place.exists_smul (r (w.comap i)).prop).choose
  have ht (w : Place L) : t w • (r (w.comap i)).val = w :=
    (Place.exists_smul (r (w.comap i)).prop).choose_spec
  have huUnit : ∀ᶠ w : Place L in cofinite, ∀ g : G,
      u (w.comap i) g ∈ (r (w.comap i)).val.subgroup := by
    have hAll : ∀ᶠ w : Place L in cofinite, ∀ g h : G, (c g h).toMul w ∈ w.subgroup :=
      eventually_all.2 fun g => eventually_all.2 fun h => Idele.eventually_mem (c g h).toMul
    filter_upwards [(Place.tendsto_comap i).eventually (Place.eventually_above i hAll)] with w hw g
    let v := w.comap i
    have hC : ∀ A B : G, (c A B).toMul (r v).val ∈ (r v).val.subgroup := hw (r v)
    apply extend_mem_subgroup
    exact primitive_unit_of_unit_cocycle (r v).val (a v) _ (ha v)
      (fun s t => hC s.val t.val)
  have hu (v : Place K) (g h : G) (hg : g • (r v).val = (r v).val)
      (hh : h • (r v).val = (r v).val) :
      Additive.ofMul (Idele.single (r v).val (u v g)) +
        act g (Additive.ofMul (Idele.single (r v).val (u v h))) -
        Additive.ofMul (Idele.single (r v).val (u v (g*h))) =
      Additive.ofMul (Idele.single (r v).val ((c g h).toMul (r v).val)) := by
    let W := (r v).val
    let A : D (K := K) W := ⟨g,hg⟩
    let B : D (K := K) W := ⟨h,hh⟩
    have hg' : g • W = W := hg
    have hh' : h • W = W := hh
    have hgH : (g*h) • W = W := by rw [mul_smul,hh',hg']
    have hEq := ha v A B
    apply Additive.toMul.injective
    change Idele.single W (u v g) * (g • Idele.single W (u v h)) /
      Idele.single W (u v (g*h)) = Idele.single W ((c g h).toMul W)
    have hS : g • Idele.single W (u v h) =
        Idele.single W (Place.mapUnits (Place.stabilizer_comap A) (u v h)) :=
      Idele.map_single_equiv g.toRingEquiv (Place.stabilizer_comap A) _
    rw [hS]
    change Idele.single W (extend W (a v) g) *
      Idele.single W (Place.mapUnits (Place.stabilizer_comap A) (extend W (a v) h)) /
      Idele.single W (extend W (a v) (g*h)) = _
    rw [← map_mul,← map_div]
    apply congrArg (Idele.single W)
    simp only [extend,dite_eq_left hg',dite_eq_left hh',dite_eq_left hgH]
    exact hEq
  obtain ⟨b,hb⟩ := coboundary_of_local_primitives r t ht c hc u hu huUnit
  apply (H2π_eq_zero_iff z).2
  refine ⟨b,funext fun ⟨g,h⟩ => ?_⟩
  change act g (b h) - b (g*h) + b g = c g h
  rw [add_comm,← add_sub_assoc]
  exact hb g h

#print axioms completionH2Iso
#print axioms ideleH2_zero_of_localize_zero

end CasselsIdeleH2DetectionScratch
