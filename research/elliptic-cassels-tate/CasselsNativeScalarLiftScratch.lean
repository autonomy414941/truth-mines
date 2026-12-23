import CasselsScalarObstructionLiftScratch
import CasselsActualIdeleSequenceScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

set_option autoImplicit false
noncomputable section

namespace CasselsNativeScalarLiftScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdeleSequenceScratch
open CasselsScalarObstructionLiftScratch
open scoped Classical

variable {G : Type} [Group G]

def action (A : Rep ℤ G) : G →* AddMonoid.End A where
  toFun g := (A.ρ g).toAddMonoidHom
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem action_apply (A : Rep ℤ G) (g : G) (x : A) : action A g x = A.ρ g x := rfl

theorem d2_projection {A B : Rep ℤ G} (p : A ⟶ B) (j : G → G → A) (g h k : G) :
    d₂ (action B) (fun s t => p.hom (j s t)) g h k = p.hom (d₂ (action A) j g h k) :=
  d₂_map (action A) (action B) p.hom.toLinearMap.toAddMonoidHom
    (fun g a => hom_comm_apply p g a) j g h k

theorem map_inflation_d2 {H : Type} [Group H] (q : H →* G)
    {A : Rep ℤ G} {B : Rep ℤ H} (p : res q A ⟶ B) (j : G → G → A) (g h k : H) :
    d₂ (action B) (fun s t => p.hom (j (q s) (q t))) g h k =
      p.hom (d₂ (action A) j (q g) (q h) (q k)) := by
  simp only [d₂,action_apply,map_mul,map_add,map_sub]
  have he : p.hom (A.ρ (q g) (j (q h) (q k))) = B.ρ g (p.hom (j (q h) (q k))) :=
    hom_comm_apply p g (j (q h) (q k))
  rw [he]

theorem native_cocycle_iff_d2 (A : Rep ℤ G) (s : G × G → A) :
    s ∈ cocycles₂ A ↔ ∀ g h k, d₂ (action A) (fun g h => s (g,h)) g h k = 0 := by
  rw [mem_cocycles₂_iff]
  constructor
  · intro h g k m
    have e := sub_eq_zero.mpr (h g k m).symm
    refine Eq.trans ?_ e
    simp only [d₂,action_apply]
    abel
  · intro h g k m
    have e : A.ρ g (s (k,m)) + s (g,k*m) - (s (g*k,m) + s (g,k)) = 0 := by
      rw [← h g k m]
      simp only [d₂,action_apply]
      abel
    exact (sub_eq_zero.mp e).symm

section Generic

variable {A B C : Rep ℤ G}
variable (i : A ⟶ B) (p : B ⟶ C)

def projectedPrimitiveGeneric (hzero : ∀ a : A, p.hom (i.hom a) = 0)
    (U : G → G → G → A) (J : G → G → B)
    (hJ : ∀ g h k, d₂ (action B) J g h k = i.hom (U g h k)) :
    cocycles₂ C :=
  ⟨fun z => p.hom (J z.1 z.2), (native_cocycle_iff_d2 C _).2 fun g h k => by
    change d₂ (action C) (fun g h => p.hom (J g h)) g h k = 0
    rw [d2_projection,hJ,hzero]⟩

theorem scalar_lift_of_projected_class_generic
    (hi : Function.Injective i.hom) (hp : Function.Surjective p.hom)
    (he : ∀ b : B, p.hom b = 0 ↔ ∃ a : A, i.hom a = b)
    (hzero : ∀ a : A, p.hom (i.hom a) = 0)
    (U : G → G → G → A) (J : G → G → B)
    (hJ : ∀ g h k, d₂ (action B) J g h k = i.hom (U g h k))
    (u : H2 B)
    (hu : ((groupCohomology.functor ℤ G 2).map p) u =
      H2π C (projectedPrimitiveGeneric i p hzero U J hJ)) :
    ∃ t : G → G → A, ∀ g h k, d₂ (action A) t g h k = U g h k := by
  let c := projectedPrimitiveGeneric i p hzero U J hJ
  revert hu
  refine H2_induction_on u fun V hV => ?_
  let z := mapCocycles₂ (MonoidHom.id G) p V
  have hc : H2π C c = H2π C z := hV.symm.trans (H2π_comp_map_apply (MonoidHom.id G) p V)
  obtain ⟨q,hq⟩ := (H2π_eq_iff c z).1 hc
  let Z (g h : G) := V (g,h)
  have hZ g h k := (native_cocycle_iff_d2 B V).1 V.prop g h k
  have hq' (g h : G) : p.hom (J g h) - p.hom (Z g h) =
      d₁ (action C) q g h := (congrFun hq (g,h)).symm
  exact scalarObstruction_lift (action A) (action B) (action C)
    i.hom.toLinearMap.toAddMonoidHom p.hom.toLinearMap.toAddMonoidHom hi hp he
    (fun g a => hom_comm_apply i g a) (fun g a => hom_comm_apply p g a) U J Z q hJ hZ hq'

end Generic

section Actual

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [IsGalois K L]

private abbrev A := Rep.ofAlgebraAutOnUnits K L
private abbrev B := ideleRep K L
private abbrev C := classRep K L
private abbrev i : A K L ⟶ B K L := principalRepMap
private abbrev p : B K L ⟶ C K L := classRepMap

private theorem class_principal_zero (a : A K L) : (p K L).hom ((i K L).hom a) = 0 :=
  (projection_eq_one_iff _).2 ⟨a.toMul,rfl⟩

private theorem exact_idele (b : B K L) :
    (p K L).hom b = 0 ↔ ∃ a : A K L, (i K L).hom a = b := by
  change projection L (Additive.toMul b) = 1 ↔ _
  rw [projection_eq_one_iff]
  rfl

/-- Taking classes of an actual idèle primitive erases its scalar
coboundary and gives the native degree-two cocycle. -/
def projectedPrimitive (U : Gal(L/K) → Gal(L/K) → Gal(L/K) → A K L)
    (J : Gal(L/K) → Gal(L/K) → B K L)
    (hJ : ∀ g h k, d₂ (action (B K L)) J g h k = (i K L).hom (U g h k)) :
    cocycles₂ (C K L) :=
  projectedPrimitiveGeneric (i K L) (p K L) (class_principal_zero K L) U J hJ

/-- If the projected idèle primitive has an idèle cohomology lift,
the original field-unit 3-cochain is a scalar coboundary. -/
theorem scalar_lift_of_projected_class
    (U : Gal(L/K) → Gal(L/K) → Gal(L/K) → A K L)
    (J : Gal(L/K) → Gal(L/K) → B K L)
    (hJ : ∀ g h k, d₂ (action (B K L)) J g h k = (i K L).hom (U g h k))
    (u : H2 (B K L))
    (hu : ((groupCohomology.functor ℤ Gal(L/K) 2).map (p K L)) u =
      H2π (C K L) (projectedPrimitive K L U J hJ)) :
    ∃ t : Gal(L/K) → Gal(L/K) → A K L, ∀ g h k, d₂ (action (A K L)) t g h k = U g h k :=
  scalar_lift_of_projected_class_generic (i K L) (p K L)
    Idele.diag_injective (fun b => by
      obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range (Additive.toMul b)
      exact ⟨Additive.ofMul a,congrArg Additive.ofMul ha⟩) (exact_idele K L)
    (class_principal_zero K L) U J hJ u hu

end Actual

#print axioms projectedPrimitive
#print axioms scalar_lift_of_projected_class

end CasselsNativeScalarLiftScratch
