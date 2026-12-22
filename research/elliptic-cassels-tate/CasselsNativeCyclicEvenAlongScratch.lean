import CasselsEvenCyclicCycleScratch
import CasselsSubgroupPeriodicScratch
import CasselsEquivResProjectiveScratch

open CategoryTheory Rep groupCohomology HomologicalComplex
open Rep.FiniteCyclicGroup CasselsEvenCyclicCycleScratch
open CasselsNativeInjectiveRestrictionScratch CasselsYonedaRestrictionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeCyclicEvenAlongScratch

variable {k H G : Type} [CommRing k] [CommGroup H] [Fintype H] [CommGroup G] [Fintype G]

private theorem regularHom_eq_at_one {J : Type} [Group J] {A : Rep k J}
    {a b : leftRegular k J ⟶ A}
    (h : a.hom (MonoidAlgebra.single 1 1) = b.hom (MonoidAlgebra.single 1 1)) : a = b := by
  apply (leftRegularHomEquiv A).injective
  have ha := leftRegularHomEquiv_symm_single (leftRegularHomEquiv A a) (1 : J)
  have hb := leftRegularHomEquiv_symm_single (leftRegularHomEquiv A b) (1 : J)
  rw [(leftRegularHomEquiv A).symm_apply_apply, map_one] at ha hb
  exact ha.symm.trans (h.trans hb)

set_option maxHeartbeats 700000 in
/-- Native restriction sends the degree-two periodic cycle with invariant
value x to the periodic cycle with value φ(x), when the even comparison
maps the regular generator to the regular generator. -/
theorem native_map_even_cycle (f : H →* G)
    [(resFunctor (k := k) f).PreservesProjectiveObjects]
    {A : Rep k G} {B : Rep k H} (φ : res f A ⟶ B)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (h : H) (hh : ∀ x, x ∈ Subgroup.zpowers h)
    (l : (cycP (k := k) h hh).complex ⟶ (resResolution f (cycP (k := k) g hg)).complex)
    (hl : l.f 0 ≫ (resResolution f (cycP (k := k) g hg)).π.f 0 = (cycP (k := k) h hh).π.f 0)
    (h₂ : (l.f 2).hom (MonoidAlgebra.single (1 : H) 1) = MonoidAlgebra.single (1 : G) 1)
    (z : evenFixed A g) (w : evenFixed B h) (hw : w.val = φ.hom z.val) :
    groupCohomology.map f φ 2 (groupCohomologyπEven A g hg 2 (by decide) z) =
      groupCohomologyπEven B h hh 2 (by decide) w := by
  let P := cycP (k := k) g hg
  let Q := cycP (k := k) h hh
  let C := cycY A g hg
  let D := cycY B h hh
  let t : C ⟶ D := yonedaRestrict f φ l
  let z₁ := evenLift A g hg z
  let z₂ := evenLift B h hh w
  have hzBase : (t.f 2 (C.iCycles 2 z₁)).hom (MonoidAlgebra.single (1 : H) 1) =
      (D.iCycles 2 z₂).hom (MonoidAlgebra.single (1 : H) 1) := by
    let v : P.complex.X 2 ⟶ A := C.iCycles 2 z₁
    have ht := yonedaRestrict_f_apply f (K := P.complex) (L := Q.complex) φ l 2 v
    calc
      _ = φ.hom ((C.iCycles 2 z₁).hom ((l.f 2).hom (MonoidAlgebra.single (1 : H) 1))) :=
        congrArg (fun x : leftRegular k H ⟶ B => x.hom (MonoidAlgebra.single 1 1)) ht
      _ = φ.hom ((C.iCycles 2 z₁).hom (MonoidAlgebra.single (1 : G) 1)) :=
        congrArg (fun x => φ.hom ((C.iCycles 2 z₁).hom x)) h₂
      _ = φ.hom z.val := congrArg (fun x => φ.hom x) (evenLift_eval A g hg z)
      _ = w.val := hw.symm
      _ = _ := (evenLift_eval B h hh w).symm
  have hn : t.f 2 (C.iCycles 2 z₁) = D.iCycles 2 z₂ := regularHom_eq_at_one hzBase
  have hC : cyclesMap t 2 z₁ = z₂ :=
    ((ModuleCat.mono_iff_injective (D.iCycles 2)).1 inferInstance)
      ((congrArg (fun u => u.hom z₁) (cyclesMap_i t 2)).trans hn)
  let eA := (groupCohomologyIso A 2 P).hom
  let eB := (groupCohomologyIso B 2 Q).hom
  apply ((ModuleCat.mono_iff_injective eB).1 inferInstance)
  have hmap := native_map_via_projective_restriction f φ 2 P Q l hl
  calc
    _ = homologyMap t 2 (eA (groupCohomologyπEven A g hg 2 (by decide) z)) :=
      congrArg (fun u => u.hom (groupCohomologyπEven A g hg 2 (by decide) z)) hmap
    _ = homologyMap t 2 (C.homologyπ 2 z₁) :=
      congrArg (fun q => homologyMap t 2 q) (congrArg (fun u => u.hom z) (evenLift_π A g hg))
    _ = D.homologyπ 2 (cyclesMap t 2 z₁) :=
      congrArg (fun u => u.hom z₁) (HomologicalComplex.homologyπ_naturality t 2)
    _ = D.homologyπ 2 z₂ := congrArg (fun q => D.homologyπ 2 q) hC
    _ = _ := (congrArg (fun u => u.hom w) (evenLift_π B h hh)).symm

#print axioms native_map_even_cycle

end CasselsNativeCyclicEvenAlongScratch
