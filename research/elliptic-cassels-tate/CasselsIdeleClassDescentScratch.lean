import CasselsIdeleClassH90Scratch

open TruthMines.Core.NumberTheory.Arith
open CategoryTheory groupCohomology Rep Rep.FiniteCyclicGroup
open Filter
open scoped Classical

set_option autoImplicit false

noncomputable section
namespace CasselsIdeleClassH90Scratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)
local notation "i" => algebraMap K L
local notation "πK" => classProjection K
local notation "πL" => classProjection L

/-- At a place above a base place, a stabilizer-fixed component is from the
actual completion of the base field. -/
theorem fixed_idele_component_lift {v : Place K} {w : Place L}
    (h : w.comap i = v) (y : Idele L) (hy : ∀ g : G, g • y = y) :
    ∃ x : v.Completionˣ, Place.mapUnits h x = y w := by
  letI := Place.mapAlgebra _ h
  letI := Place.mapAlgebra_finite _ h
  letI := Place.mapAlgebra_isGalois h
  let q := Place.stabilizerEquiv h
  have hw : y w ∈ (MAction.field v.Completion w.Completion).fixed := by
    intro s
    have he := CasselsIdeleH90LocalScratch.stabilizer_component_action h (q.symm s) y
    change ((q.symm s).val • y) w = (q (q.symm s)) • y w at he
    rw [hy _,q.apply_symm_apply] at he
    exact he.symm
  rw [MAction.field_fixed] at hw
  exact hw

/-- Fixed idèles really are base idèles; the chosen lifts lie in the
restricted product by reflection of the local unit condition. -/
theorem fixed_idele_descent (y : Idele L) (hy : ∀ g : G, g • y = y) :
    ∃ x : Idele K, Idele.map i x = y := by
  let w (v : Place K) : Place.Above i v := Classical.ofNonempty
  choose b hb using fun v => fixed_idele_component_lift (w v).prop y hy
  let bad : Set (Place L) := {z | y z ∉ z.subgroup}
  have hbad : bad.Finite := eventually_cofinite.1 y.prop
  have hTail : ∀ᶠ v in cofinite, b v ∈ v.subgroup := by
    have hGood : ∀ᶠ v : Place K in cofinite, v ∉ Place.comap i '' bad :=
      eventually_cofinite.2 (by simpa only [not_not,Set.ofPred_mem_eq] using hbad.image (Place.comap i))
    filter_upwards [hGood] with v hv
    apply (Place.mapUnits_mem (w v).prop (b v)).1
    rw [hb v]
    by_contra hn
    exact hv ⟨(w v).val,hn,(w v).prop⟩
  let x : Idele K := ⟨b,hTail⟩
  refine ⟨x,Idele.ext ?_⟩
  intro z
  let v := z.comap i
  let w₀ := w v
  obtain ⟨g,hg⟩ := Place.exists_smul (K := K) w₀.prop
  have hAtW : (Idele.map i x) w₀.val = y w₀.val := by
    rw [Idele.map_apply_of w₀.prop]
    exact hb v
  have hEq : (Idele.map i x) (g • w₀.val) = y (g • w₀.val) := by
    calc
      _ = (g • Idele.map i x) (g • w₀.val) := by rw [Idele.smul_map]
      _ = Place.mapUnits (Place.comap_smul_self g w₀.val) ((Idele.map i x) w₀.val) :=
        Idele.smul_apply g _ _
      _ = Place.mapUnits (Place.comap_smul_self g w₀.val) (y w₀.val) := congrArg _ hAtW
      _ = (g • y) (g • w₀.val) := (Idele.smul_apply g _ _).symm
      _ = _ := by rw [hy g]
  rw [hg] at hEq
  exact hEq

def classMap : IdeleClasses K →* IdeleClasses L :=
  QuotientGroup.map (Idele.diag (K := K)).range (Idele.diag (K := L)).range
    (Idele.map i) (by
      rintro _ ⟨a,rfl⟩
      exact ⟨Units.map (algebraMap K L).toMonoidHom a,(Idele.map_diag _ a).symm⟩)

theorem classMap_project (x : Idele K) :
    classMap (K := K) (L := L) (πK x) = πL (Idele.map i x) :=
  rfl

/-- Injectivity uses that a principal idèle fixed by every Galois
automorphism is the diagonal of a base-field unit. -/
theorem classMap_injective : Function.Injective (classMap (K := K) (L := L)) := by
  have hKer (x : IdeleClasses K) (hx : classMap (L := L) x = 1) : x = 1 := by
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := K)).range x
    rw [classMap_project] at hx
    obtain ⟨b,hb⟩ := (QuotientGroup.eq_one_iff _).1 hx
    have hbfix : b ∈ (MAction.field K L).fixed := by
      intro g
      apply Idele.diag_injective
      change Idele.diag (g • b) = Idele.diag b
      rw [← Idele.smul_diag,hb,Idele.smul_map]
    rw [MAction.field_fixed] at hbfix
    obtain ⟨a,ha⟩ := hbfix
    apply (QuotientGroup.eq_one_iff _).2
    refine ⟨a,Idele.map_injective i ?_⟩
    rw [Idele.map_diag,ha,hb]
  intro x y h
  apply div_eq_one.mp
  apply hKer
  rw [map_div,h,div_self']

/-- The field Hilbert-90 adjustment converts a fixed class representative
into an actual fixed idèle, without assuming a split quotient. -/
theorem fixed_class_descent (x : IdeleClasses L) (hx : ∀ g : G, g • x = x) :
    ∃ y : IdeleClasses K, classMap y = x := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range x
  have hp (g : G) : (g • y) / y ∈ (Idele.diag (K := L)).range := by
    apply (QuotientGroup.eq_one_iff _).1
    change πL ((g • y) / y) = 1
    rw [map_div,← class_smul_project,hx g,div_self']
  choose a ha using hp
  have hc : IsMulCocycle₁ a := by
    intro g k
    apply Idele.diag_injective
    rw [map_mul,← Idele.smul_diag,ha,ha,ha]
    rw [mul_smul,smul_div']
    simp only [div_eq_mul_inv,mul_assoc]
    rw [inv_mul_cancel_left]
  obtain ⟨b,hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units a hc
  let z : Idele L := y / Idele.diag b
  have hz (g : G) : g • z = z := by
    have hEq : (g • y) / y = (g • Idele.diag b) / Idele.diag b := by
      calc
        _ = Idele.diag (a g) := (ha g).symm
        _ = Idele.diag ((g • b) / b) := congrArg Idele.diag (hb g).symm
        _ = _ := by rw [map_div,Idele.smul_diag]
    change g • (y / Idele.diag b) = _
    have hMul := congrArg (fun x : Idele L => x * y) hEq
    change ((g • y) / y) * y = ((g • Idele.diag b) / Idele.diag b) * y at hMul
    rw [div_mul_cancel] at hMul
    rw [smul_div',hMul]
    simp only [z,div_eq_mul_inv]
    calc
      _ = (y * (Idele.diag b)⁻¹) * ((g • Idele.diag b) * (g • Idele.diag b)⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel,mul_one]
  obtain ⟨o,ho⟩ := fixed_idele_descent z hz
  refine ⟨πK o,?_⟩
  rw [classMap_project,ho]
  have hb' : πL (Idele.diag b) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨b,rfl⟩
  change πL (y / Idele.diag b) = πL y
  rw [map_div,hb',div_one]

#print axioms fixed_idele_descent
#print axioms classMap_injective
#print axioms fixed_class_descent

end CasselsIdeleClassH90Scratch
