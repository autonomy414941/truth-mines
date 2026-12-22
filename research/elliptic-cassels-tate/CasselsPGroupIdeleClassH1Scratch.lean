import CasselsIdeleClassTowerScratch
import Mathlib.GroupTheory.PGroup

set_option autoImplicit false
noncomputable section

namespace CasselsPGroupIdeleClassH1Scratch

open CategoryTheory groupCohomology IntermediateField
open CasselsActualIdeleSequenceScratch CasselsIdeleClassH90Scratch CasselsIdeleClassTowerScratch
open scoped Classical

section Tower

variable (K C W : Type)
variable [Field K] [Field C] [Field W] [NumberField K] [NumberField C] [NumberField W]
variable [Algebra K C] [Algebra K W] [Algebra C W] [IsScalarTower K C W]
variable [IsGalois K C] [IsGalois K W] [IsGalois C W]

/-- The actual lower and upper H¹ groups suffice to kill H¹ in a
finite tower, by the native exact sequence. -/
theorem classH1_of_tower
    (hC : Subsingleton (H1 (classRep K C)))
    (hW : Subsingleton (H1 (classRep C W))) :
    Subsingleton (H1 (classRep K W)) := by
  let S := H1InfRes (classRep K W) (kernelOnAut K C W)
  let e1 := towerLowerIso K C W 1
  let e3 := towerUpperIso K C W 1
  have h1 : Subsingleton S.X₁ :=
    ⟨fun a b => (ModuleCat.mono_iff_injective e1.inv).1 inferInstance (hC.elim _ _)⟩
  have h3 : Subsingleton S.X₃ :=
    ⟨fun a b => (ModuleCat.mono_iff_injective e3.hom).1 inferInstance (hW.elim _ _)⟩
  have he : Function.Exact S.f S.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (H1InfRes_exact (classRep K W) (kernelOnAut K C W))
  have hzero (x : S.X₂) : x = 0 := by
    obtain ⟨a,ha⟩ := (he x).1 (h3.elim (S.g x) 0)
    rw [h1.elim a 0,map_zero] at ha
    exact ha.symm
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end Tower

/-- The standard proper cyclic central subgroup used in the finite
p-group induction. -/
private theorem properNormal {G : Type} [Group G] [Finite G] (p : ℕ)
    [Fact p.Prime] (hP : IsPGroup p G) (hC : ¬ IsCyclic G) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
  let : Nontrivial G := not_subsingleton_iff_nontrivial.1 fun h =>
    hC ⟨⟨1,fun x => (h.elim 1 x) ▸ (Subgroup.zpowers (1 : G)).one_mem⟩⟩
  let : Nontrivial (Subgroup.center G) := hP.center_nontrivial
  obtain ⟨x,hx⟩ := exists_ne (1 : Subgroup.center G)
  let N := Subgroup.zpowers x.val
  have hN : N ≤ Subgroup.center G := Subgroup.zpowers_le.2 x.prop
  refine ⟨N,Subgroup.normal_of_le_center hN,?_,?_⟩
  · intro h
    have hxN : x.val ∈ N := Subgroup.mem_zpowers x.val
    rw [h,Subgroup.mem_bot] at hxN
    exact hx (Subtype.ext hxN)
  · intro h
    exact hC ⟨⟨x.val,fun y => (h.symm ▸ Subgroup.mem_top y : y ∈ N)⟩⟩

/-- Both genuine field degrees decrease across a nontrivial proper
normal subgroup of a finite Galois group. -/
private theorem fixedDegrees {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (N : Subgroup Gal(L/K)) [N.Normal]
    (h0 : N ≠ ⊥) (h1 : N ≠ ⊤) :
    Module.finrank K (fixedField N) < Module.finrank K L ∧
    Module.finrank (fixedField N) L < Module.finrank K L := by
  let F := fixedField N
  have hF : Module.finrank K F = N.index := by
    calc
      _ = Nat.card Gal(F/K) := (IsGalois.card_aut_eq_finrank K F).symm
      _ = Nat.card (Gal(L/K) ⧸ N) := Nat.card_congr (IsGalois.normalAutEquivQuotient N).symm.toEquiv
      _ = _ := N.index_eq_card.symm
  have hbigF : 1 < Module.finrank K F := hF.symm ▸ N.one_lt_index_of_ne_top h1
  have hbigL : 1 < Module.finrank F L := (finrank_fixedField_eq_card N).symm ▸ N.one_lt_card_iff_ne_bot.2 h0
  have hFpos := Nat.zero_lt_one.trans hbigF
  have hLpos := Nat.zero_lt_one.trans hbigL
  have hmul := Module.finrank_mul_finrank K F L
  constructor
  · calc
      Module.finrank K F = Module.finrank K F * 1 := (Nat.mul_one _).symm
      _ < Module.finrank K F * Module.finrank F L := Nat.mul_lt_mul_of_pos_left hbigL hFpos
      _ = _ := hmul
  · calc
      Module.finrank F L = 1 * Module.finrank F L := (Nat.one_mul _).symm
      _ < Module.finrank K F * Module.finrank F L := Nat.mul_lt_mul_of_pos_right hbigF hLpos
      _ = _ := hmul

variable (p : ℕ) [Fact p.Prime]

private theorem classH1_pGroup_aux (d : ℕ) :
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L] [IsGalois K L], IsPGroup p Gal(L/K) → Module.finrank K L = d →
      Subsingleton (H1 (classRep K L)) := by
  refine Nat.strongRecOn d ?_
  intro d ih K L _ _ _ _ _ _ hP hd
  by_cases hC : IsCyclic Gal(L/K)
  · letI := hC
    exact ⟨fun a b => (cyclic_idele_class_H1_zero a).trans (cyclic_idele_class_H1_zero b).symm⟩
  · obtain ⟨N,hN,h0,h1⟩ := properNormal p hP hC
    letI := hN
    let F := fixedField N
    have hw := fixedDegrees N h0 h1
    have hP₁ : IsPGroup p Gal(F/K) :=
      (hP.to_quotient N).of_equiv (IsGalois.normalAutEquivQuotient N)
    have hP₂ : IsPGroup p Gal(L/F) :=
      (hP.to_subgroup N).of_equiv (IntermediateField.subgroupEquivAlgEquiv N)
    exact classH1_of_tower K F L (ih _ (hw.1.trans_eq hd) K F hP₁ rfl)
      (ih _ (hw.2.trans_eq hd) F L hP₂ rfl)

/-- Vanishing for any finite p-group Galois extension, on the native
idele class representation. -/
theorem classH1_pGroup (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (hP : IsPGroup p Gal(L/K)) :
    Subsingleton (H1 (classRep K L)) :=
  classH1_pGroup_aux p (Module.finrank K L) K L hP rfl

#print axioms classH1_pGroup

end CasselsPGroupIdeleClassH1Scratch
