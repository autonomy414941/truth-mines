import CasselsH2NativeInflationKernelScratch
import CasselsH2InflationCochainInjectiveScratch

open CategoryTheory Rep groupCohomology
open CasselsH2DescentCochainScratch CasselsH2MixedGaugeScratch CasselsH2QuotientFactorScratch
open CasselsH2NativeInflationKernelScratch CasselsH2InflationCochainInjectiveScratch

set_option autoImplicit false
noncomputable section

namespace CasselsH2NativeInflationExactScratch

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable (N : Subgroup G) [N.Normal]

theorem inflation_then_restriction_zero (y : H2 (quotientFixedRep (A := A) N)) :
    nativeRestriction (A := A) N (nativeInflation (A := A) N y) = 0 := by
  induction y using H2_induction_on with
  | _ d =>
    let f := quotientMap N
    let iD := mapCocycles₂ f (inflationCoeff (A := A) N) d
    let rD := mapCocycles₂ N.subtype (restrictionCoeff (A := A) N) iD
    have hR : H2π (subgroupRep (A := A) N) rD = 0 := by
      apply (H2π_eq_zero_iff rD).2
      let D₁ : fixedA (A := A) N := d (1,1)
      let cb : N × N → A := fun _ => D₁.val
      have hCB : IsCoboundary₂ cb := by
        refine ⟨fun _ => D₁.val,fun n m => ?_⟩
        change n.val • D₁.val - D₁.val + D₁.val = D₁.val
        have hD : n.val • D₁.val = D₁.val := D₁.prop n
        rw [hD,sub_self,zero_add]
      have eqRep : (⇑rD : N × N → A) = cb := by
        funext p
        change (d (f p.1.val,f p.2.val)).val = D₁.val
        rw [show f p.1.val = 1 from (QuotientGroup.eq_one_iff _).2 p.1.prop,
          show f p.2.val = 1 from (QuotientGroup.eq_one_iff _).2 p.2.prop]
      rw [eqRep]
      exact (coboundariesOfIsCoboundary₂ (k := ℤ) hCB).prop
    calc
      _ = nativeRestriction (A := A) N (H2π (wholeRep (G := G) (A := A)) iD) :=
        congrArg (fun z => nativeRestriction (A := A) N z) (H2π_comp_map_apply _ _ d)
      _ = H2π (subgroupRep (A := A) N) rD := H2π_comp_map_apply _ _ iD
      _ = _ := hR

theorem native_inflation_eq_zero_iff
    (h90 : ∀ d : N → A, IsCocycle₁ d → IsCoboundary₁ d)
    (Y : H2 (quotientFixedRep (A := A) N)) :
    nativeInflation (A := A) N Y = 0 ↔ Y = 0 := by
  refine ⟨fun h => ?_,?_⟩
  · revert h
    induction Y using H2_induction_on with
    | _ d =>
      intro hi
      let f := quotientMap N
      let iD := mapCocycles₂ f (inflationCoeff (A := A) N) d
      have hz : H2π (wholeRep (G := G) (A := A)) iD = 0 :=
        (H2π_comp_map_apply _ _ d).symm.trans hi
      let dA (p : (G ⧸ N) × (G ⧸ N)) : A := (d p : fixedA (A := A) N).val
      have hFix (n : N) (u v : G ⧸ N) : n.val • dA (u,v) = dA (u,v) :=
        ((d (u,v) : fixedA (A := A) N).prop n)
      have hc : IsCoboundary₂ (fun p : G × G => dA (f p.1,f p.2)) :=
        isCoboundary₂_of_mem_coboundaries₂ (k := ℤ) (G := G) (A := A)
          _ ((H2π_eq_zero_iff iD).1 hz)
      obtain ⟨b,hb⟩ := hc
      obtain ⟨u,hU,hD⟩ := descend_coboundary_witness N dA hFix b hb h90
      let u₀ (q : G ⧸ N) : fixedA (A := A) N := ⟨u q,fun n => hU n q⟩
      let d₀ : (G ⧸ N) × (G ⧸ N) → fixedA (A := A) N := d
      have he : IsCoboundary₂ d₀ := by
        refine ⟨u₀,?_⟩
        intro g h
        obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
        obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N h
        apply Subtype.ext
        change g • u (f h) - u (f g * f h) + u (f g) = dA (f g,f h)
        rw [← f.map_mul]
        exact hD g h
      exact (H2π_eq_zero_iff d).2 ((coboundariesOfIsCoboundary₂ (k := ℤ) he).prop)
  · rintro rfl
    exact map_zero _

/-- Under the native H¹ vanishing hypothesis, the first nontrivial
degree-two inflation–restriction sequence is exact and inflation is
injective. All maps are Mathlib's actual `groupCohomology.map`. -/
theorem native_H2_inflation_restriction
    (h90 : ∀ d : N → A, IsCocycle₁ d → IsCoboundary₁ d) :
    Function.Injective (nativeInflation (A := A) N) ∧
      Function.Exact (nativeInflation (A := A) N) (nativeRestriction (A := A) N) := by
  refine ⟨fun x y h => ?_,fun x => ?_⟩
  · apply sub_eq_zero.mp
    apply (native_inflation_eq_zero_iff N h90 (x-y)).1
    rw [map_sub,h,sub_self]
  · refine ⟨native_H2_kernel_le_inflation_range N h90 x,?_⟩
    rintro ⟨y,rfl⟩
    exact inflation_then_restriction_zero N y

#print axioms native_H2_inflation_restriction

end CasselsH2NativeInflationExactScratch
