import CasselsNativeTwoCochainRepresentabilityScratch

open CategoryTheory CategoryTheory.Limits TopRep NativeBarScratch CasselsNativeResidualScratch
open scoped Topology BigOperators

set_option autoImplicit false
noncomputable section

namespace CasselsNativeTwoClassAddScratch

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (X : TopRep.{0,0,0} ℤ G)

theorem resolutionEval_add (n : ℕ) (a b : resolutionX X n) (q : Fin n → G) :
    resolutionEval X n (a+b) q = resolutionEval X n a q + resolutionEval X n b q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [resolutionEval,ContinuousMap.add_apply,ih]

variable [LocallyCompactSpace G] [DiscreteTopology X]

/-- Linear compatibility of the native class map, stated so a syntactically
different representative of the pointwise sum can be used directly. -/
theorem nativeTwoClass_of_add
    (r s t : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (hs : IsLocallyConstant (fun p : G × G => s p.1 p.2))
    (ht : IsLocallyConstant (fun p : G × G => t p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hDr : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (hDs : ∀ g h k, X.ρ g (s h k) - s (g*h) k + s g (h*k) - s g h = 0)
    (hDt : ∀ g h k, X.ρ g (t h k) - t (g*h) k + t g (h*k) - t g h = 0)
    (hAdd : ∀ a b, t a b = r a b + s a b) :
    nativeTwoClass X t ht ho hDt = nativeTwoClass X r hr ho hDr + nativeTwoClass X s hs ho hDs := by
  let D := homogeneousCochains X
  let J := KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let P := native_homogeneous_two_cycle_exists X r hr ho hDr
  let Q := native_homogeneous_two_cycle_exists X s hs ho hDs
  let T := native_homogeneous_two_cycle_exists X t ht ho hDt
  let p : TopModuleCat.ker (D.d 2 3) := ⟨P.choose,P.choose_spec.1⟩
  let q : TopModuleCat.ker (D.d 2 3) := ⟨Q.choose,Q.choose_spec.1⟩
  let a : TopModuleCat.ker (D.d 2 3) := ⟨T.choose,T.choose_spec.1⟩
  have ha : T.choose = P.choose + Q.choose := by
    apply Subtype.ext
    apply resolutionEval_injective X 3
    funext w
    change resolutionEval X 3 T.choose.val w =
      resolutionEval X 3 (P.choose.val + Q.choose.val) w
    rw [T.choose_spec.2,resolutionEval_add,P.choose_spec.2,Q.choose_spec.2]
    simp only [barTwo,hAdd,map_add]
  have hb : a = p + q := Subtype.ext ha
  let π := ContinuousCohomology.π X 2
  change π.hom (J.inv.hom a) = π.hom (J.inv.hom p) + π.hom (J.inv.hom q)
  rw [hb,map_add,map_add]

#print axioms nativeTwoClass_of_add

end CasselsNativeTwoClassAddScratch
