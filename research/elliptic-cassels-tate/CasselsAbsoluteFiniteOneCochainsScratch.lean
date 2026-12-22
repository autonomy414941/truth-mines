import CasselsAbsoluteFiniteH2RepresentationScratch

open CategoryTheory Rep TopRep groupCohomology AlgEquiv
open FiniteCochainScratch CasselsNativeResidualScratch CasselsNativeCoboundaryScratch
open CasselsFiniteNativeGlueScratch CasselsH2NativeInflationKernelScratch CasselsH2FiniteFixedUnitsScratch
open CasselsAbsoluteFiniteTwoCocyclesScratch CasselsAbsoluteFiniteH2RepresentationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsAbsoluteFiniteOneCochainsScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

variable {B : Type} [Field B] [CharZero B]

abbrev stageKernel (E : Stage B) : OpenNormalSubgroup (GA B) where
  toSubgroup := (stageRestriction E).ker
  isOpen' := by
    change IsOpen ((AlgEquiv.restrictNormalHom E.toIntermediateField : GA B →* Gal(E/B)).ker :
      Set (GA B))
    rw [E.toIntermediateField.restrictNormalHom_ker]
    exact IntermediateField.fixingSubgroup_isOpen E.toIntermediateField

private def pair {G : Type} [One G] (s : G) : Fin 2 → G := ![1,s]

private theorem quotient_pair {G H : Type} [Group G] [Group H] (q : G →* H) (s : G) :
    (fun i => q (pair s i)) = pair (q s) := by
  funext i
  fin_cases i
  · exact map_one _
  · rfl

/-- A continuous one-cochain of absolute units descends to actual finite-stage
units, with the stage chosen to contain any previously specified stage. -/
theorem absolute_one_cochain_finite_stage_containing (E : Stage B)
    (u : GA B → AbsoluteUnitTop B) (hu : IsLocallyConstant u) :
    ∃ (F : Stage B), E.toIntermediateField ≤ F.toIntermediateField ∧
      ∃ (a : Gal(F/B) → Additive Fˣ), ∀ s, finiteStageUnitIncl F (a (stageRestriction F s)) = u s := by
  let X := AbsoluteUnitTop B
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (GA B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  let f (q : Fin 2 → GA B) : Additive (AlgebraicClosure B)ˣ := barOne X u q
  have hf : IsLocallyConstant f := barOne_locallyConstant X u hu (absoluteUnitOrbit B)
  have hEqv (g : GA B) (x : Fin 2 → GA B) :
      f (fun i => g * x i) = (g • f x : Additive (AlgebraicClosure B)ˣ) := by
    have h := barOne_equivariant X u g (fun i => g*x i)
    have hInv : (fun i => g⁻¹*(g*x i)) = x := by funext i; simp only [inv_mul_cancel_left]
    change X.ρ g (f (fun i => g⁻¹ * (g * x i))) = f (fun i => g * x i) at h
    change f (fun i => g * x i) = X.ρ g (f x)
    rw [hInv] at h
    exact h.symm
  obtain ⟨N,g,hg⟩ := locallyConstant_equivariant_tuple_factors f hf hEqv
  let M := N ⊓ stageKernel E
  have hMN : M.toSubgroup ≤ N.toSubgroup := inf_le_left (a := N) (b := stageKernel E)
  have hME : M.toSubgroup ≤ (stageRestriction E).ker := inf_le_right (a := N) (b := stageKernel E)
  let F := finiteStageOfOpen M
  have hE : E.toIntermediateField ≤ F.toIntermediateField := by
    change E.toIntermediateField ≤ IntermediateField.fixedField M.toSubgroup
    have h' : M.toSubgroup ≤ E.toIntermediateField.fixingSubgroup := by
      rw [← E.toIntermediateField.restrictNormalHom_ker]
      exact hME
    have h'' := IntermediateField.fixedField_le h'
    rwa [InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField] at h''
  let e := finiteStageQuotientEquiv M
  let q := QuotientGroup.mk' M.toSubgroup
  let p := QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id _) hMN
  have hp (s : GA B) : p (q s) = QuotientGroup.mk' N.toSubgroup s := rfl
  let Ψ : Additive Fˣ ≃+ fixedA (A := Additive (AlgebraicClosure B)ˣ) M.toSubgroup :=
    fixedFieldUnitsEquiv M.toSubgroup
  let gM (x : Fin 2 → GA B ⧸ M.toSubgroup) : fixedA
      (A := Additive (AlgebraicClosure B)ˣ) M.toSubgroup :=
    ⟨(g (fun i => p (x i))).val,fun a => (g (fun i => p (x i))).prop ⟨a.val,hMN a.prop⟩⟩
  let a (s : Gal(F/B)) : Additive Fˣ := Ψ.symm (gM (pair (e.symm s)))
  refine ⟨F,hE,a,fun s => ?_⟩
  have he : e.symm (stageRestriction F s) = q s := by
    rw [← quotient_equiv_is_restriction M s,e.symm_apply_apply]
  have hEval : f (pair s) = u s := by
    change X.ρ 1 (u (1⁻¹ * s)) = u s
    rw [inv_one,one_mul,map_one]
    rfl
  calc
    finiteStageUnitIncl F (a (stageRestriction F s)) =
        (gM (pair (e.symm (stageRestriction F s)))).val := by
      change (Ψ (Ψ.symm _)).val = _
      rw [Ψ.apply_symm_apply]
    _ = (gM (fun i => q (pair s i))).val := by rw [he,quotient_pair]
    _ = f (pair s) := by
      change (g (fun i => p (q (pair s i)))).val = _
      simp only [hp]
      exact hg _
    _ = (show Additive (AlgebraicClosure B)ˣ from u s) := hEval

#print axioms absolute_one_cochain_finite_stage_containing

end CasselsAbsoluteFiniteOneCochainsScratch
