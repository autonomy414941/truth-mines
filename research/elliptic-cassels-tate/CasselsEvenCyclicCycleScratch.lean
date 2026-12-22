import CasselsNativeSubgroupRestrictionScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

open CategoryTheory Rep groupCohomology ShortComplex
open Rep.FiniteCyclicGroup HomologicalComplex

set_option autoImplicit false
noncomputable section

namespace CasselsEvenCyclicCycleScratch

section CycleTransport

variable {k : Type} [CommRing k] {K L : CochainComplex (ModuleCat k) ℕ}
  (e : K ≅ L) {n : ℕ} {S : ShortComplex (ModuleCat k)} (eS : L.sc n ≅ S)

/-- Move a cycle of the short complex back through the two comparison
isomorphisms at the cochain level. -/
def liftCyclesThroughIso : S.cycles ⟶ K.cycles n :=
  ShortComplex.cyclesMap eS.inv ≫ HomologicalComplex.cyclesMap e.inv n

theorem liftCyclesThroughIso_i :
    liftCyclesThroughIso e eS ≫ K.iCycles n =
      S.iCycles ≫ eS.inv.τ₂ ≫ e.inv.f n := by
  let a : S.cycles ⟶ L.cycles n := ShortComplex.cyclesMap eS.inv
  let b := HomologicalComplex.cyclesMap e.inv n
  have hA : a ≫ L.iCycles n = S.iCycles ≫ eS.inv.τ₂ := ShortComplex.cyclesMap_i eS.inv
  have hB : b ≫ K.iCycles n = L.iCycles n ≫ e.inv.f n := HomologicalComplex.cyclesMap_i e.inv n
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => a ≫ z) hB).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun z => z ≫ e.inv.f n) hA).trans (Category.assoc _ _ _))))

theorem liftCyclesThroughIso_π :
    liftCyclesThroughIso e eS ≫ K.homologyπ n =
      S.homologyπ ≫ ShortComplex.homologyMap eS.inv ≫ HomologicalComplex.homologyMap e.inv n := by
  let a : S.cycles ⟶ L.cycles n := ShortComplex.cyclesMap eS.inv
  let b := HomologicalComplex.cyclesMap e.inv n
  have hA : a ≫ L.homologyπ n = S.homologyπ ≫ ShortComplex.homologyMap eS.inv :=
    (ShortComplex.homologyπ_naturality eS.inv).symm
  have hB : b ≫ K.homologyπ n = L.homologyπ n ≫ HomologicalComplex.homologyMap e.inv n :=
    (HomologicalComplex.homologyπ_naturality e.inv n).symm
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => a ≫ z) hB).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun z => z ≫ HomologicalComplex.homologyMap e.inv n) hA).trans
          (Category.assoc _ _ _))))

end CycleTransport

section Cyclic

variable {k G : Type} [CommRing k] [CommGroup G] [Fintype G]
  (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)

abbrev cycP := Rep.FiniteCyclicGroup.resolution k g hg
abbrev cycY := (cycP g hg).complex.linearYonedaObj k A

/-- The existing even short-complex comparison at degree two. -/
abbrev evenScIso :
    (moduleCatCochainComplex A g).sc 2 ≅ normHomCompSub A g :=
  HomologicalComplex.alternatingConstScIsoEven (ModuleCat.of k A.V)
    (by ext; simp [sub_hom]) (by ext; simp [sub_hom]) (by simp)
    (by simp) (by simp) (by decide : Even 2)

def evenLift :
    (normHomCompSub A g).moduleCatLeftHomologyData.K ⟶ (cycY A g hg).cycles 2 :=
  (ShortComplex.moduleCatCyclesIso (normHomCompSub A g)).inv ≫
    liftCyclesThroughIso (homResolutionIso A g hg) (evenScIso A g)

theorem evenLift_i :
    evenLift A g hg ≫ (cycY A g hg).iCycles 2 =
      (normHomCompSub A g).moduleCatLeftHomologyData.i ≫ (homResolutionIso A g hg).inv.f 2 := by
  let C := normHomCompSub A g
  let e := homResolutionIso A g hg
  let a := C.moduleCatCyclesIso.inv
  have h := liftCyclesThroughIso_i e (evenScIso A g)
  have h' : liftCyclesThroughIso e (evenScIso A g) ≫ (cycY A g hg).iCycles 2 =
      C.iCycles ≫ e.inv.f 2 :=
    h.trans (congrArg (fun z => C.iCycles ≫ z) (Category.id_comp _))
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => a ≫ z) h').trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun z => z ≫ e.inv.f 2) C.moduleCatCyclesIso_inv_iCycles)))

theorem evenLift_π :
    groupCohomologyπEven A g hg 2 (by decide) ≫ (groupCohomologyIso A 2 (cycP g hg)).hom =
      evenLift A g hg ≫ (cycY A g hg).homologyπ 2 := by
  let C := normHomCompSub A g
  let e := homResolutionIso A g hg
  let es := evenScIso A g
  let I := groupCohomologyIso A 2 (cycP g hg)
  let a := C.moduleCatCyclesIso.inv
  let p := C.homologyπ ≫ ShortComplex.homologyMap es.inv ≫ HomologicalComplex.homologyMap e.inv 2
  have hL : groupCohomologyπEven A g hg 2 (by decide) ≫ I.hom = (a ≫ p ≫ I.inv) ≫ I.hom := by
    congr 1
  have hR := liftCyclesThroughIso_π e es
  have e₁ : (a ≫ p ≫ I.inv) ≫ I.hom = a ≫ p := by
    simp only [Category.assoc,Iso.inv_hom_id, Category.comp_id]
  have e₂ : a ≫ p = a ≫ (liftCyclesThroughIso e es ≫ (cycY A g hg).homologyπ 2) :=
    congrArg (fun z => a ≫ z) hR.symm
  have e₃ : a ≫ (liftCyclesThroughIso e es ≫ (cycY A g hg).homologyπ 2) =
      evenLift A g hg ≫ (cycY A g hg).homologyπ 2 :=
    (Category.assoc a (liftCyclesThroughIso e es) ((cycY A g hg).homologyπ 2)).symm
  exact hL.trans (e₁.trans (e₂.trans e₃))

abbrev evenFixed := LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap

/-- On the degree-two regular generator the lifted cocycle records the
value in the even periodic fixed submodule. -/
theorem evenLift_eval (z : evenFixed A g) :
    ((cycY A g hg).iCycles 2 (evenLift A g hg z)).hom (MonoidAlgebra.single (1 : G) 1) =
      z.val := by
  let z₀ : (normHomCompSub A g).moduleCatLeftHomologyData.K := z
  have ht := congrArg (fun f : (normHomCompSub A g).moduleCatLeftHomologyData.K ⟶
      (cycY A g hg).X 2 => f.hom z₀) (evenLift_i A g hg)
  have h1 : (cycY A g hg).iCycles 2 (evenLift A g hg z) =
      (homResolutionIso A g hg).inv.f 2 z.val := ht
  have h2 := congrArg (fun w : leftRegular k G ⟶ A =>
    w.hom (MonoidAlgebra.single (1 : G) 1)) h1
  refine h2.trans ?_
  change ((leftRegularHomEquiv A).symm z.val).hom (MonoidAlgebra.single (1 : G) 1) = z.val
  rw [leftRegularHomEquiv_symm_single,map_one]
  rfl

end Cyclic

#print axioms evenLift_i
#print axioms evenLift_π
#print axioms evenLift_eval

end CasselsEvenCyclicCycleScratch
