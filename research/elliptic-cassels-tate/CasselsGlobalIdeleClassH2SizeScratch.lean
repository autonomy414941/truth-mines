import CasselsNativeH2ExactRepresentationScratch
import CasselsIdeleClassH2Scratch
import CasselsGlobalIdeleClassH1Scratch
import CasselsExactFiniteSizeScratch
import CasselsSylowH2SizeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsGlobalIdeleClassH2SizeScratch

open CategoryTheory groupCohomology Rep IntermediateField
open CasselsActualIdeleSequenceScratch CasselsIdeleClassH90Scratch
open CasselsIdeleClassTowerScratch CasselsGlobalIdeleClassH1Scratch
open CasselsNativeH2ExactRepresentationScratch CasselsExactFiniteSizeScratch
open CasselsSylowH2SizeScratch
open scoped Classical

abbrev classH2 (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] :=
  H2 (classRep K L)

section Tower

variable (K C W : Type) [Field K] [Field C] [Field W]
    [NumberField K] [NumberField C] [NumberField W] [Algebra K C] [Algebra K W]
    [Algebra C W] [IsScalarTower K C W] [IsGalois K C] [IsGalois K W] [IsGalois C W]

/-- The actual class-representation sequence in a finite Galois tower
has injective inflation with restriction as its cokernel test. -/
theorem class_tower_H2_exact :
    let S := HInfRes (classRep K W) (kernelOnAut K C W) 2
    Function.Injective S.f ∧ Function.Exact S.f S.g := by
  let N := kernelOnAut K C W
  let A := classRep K W
  let E := towerUpperIso K C W 1
  have h := global_classH1_subsingleton (K := C) (L := W)
  have h1 : Subsingleton (H1 (res N.subtype A)) :=
    ⟨fun a b => (ModuleCat.mono_iff_injective E.hom).1 inferInstance (h.elim _ _)⟩
  exact H2InfRes_injective_exact A N h1

/-- The upper size bound descends through the actual idèle-class
inflation–restriction sequence. -/
theorem class_tower_size_le_of_bounds
    (hC : Finite (classH2 K C) ∧ Nat.card (classH2 K C) ≤ Module.finrank K C)
    (hW : Finite (classH2 C W) ∧ Nat.card (classH2 C W) ≤ Module.finrank C W) :
    Finite (classH2 K W) ∧ Nat.card (classH2 K W) ≤ Module.finrank K W := by
  let S := HInfRes (classRep K W) (kernelOnAut K C W) 2
  let e₁ : classH2 K C ≃ S.X₁ := (towerLowerIso K C W 2).toLinearEquiv.toEquiv
  let e₃ : S.X₃ ≃ classH2 C W := (towerUpperIso K C W 2).toLinearEquiv.toEquiv
  let : Finite (classH2 K C) := hC.1
  let : Finite (classH2 C W) := hW.1
  let : Finite S.X₁ := Finite.of_equiv _ e₁
  let : Finite S.X₃ := Finite.of_equiv _ e₃.symm
  have h := finite_card_le_of_exact S.f.hom.toAddMonoidHom S.g.hom.toAddMonoidHom
    (class_tower_H2_exact K C W).2
  refine ⟨h.1,h.2.trans ?_⟩
  calc
    _ = Nat.card (classH2 K C) * Nat.card (classH2 C W) :=
      congrArg₂ (· * ·) (Nat.card_congr e₁).symm (Nat.card_congr e₃)
    _ ≤ Module.finrank K C * Module.finrank C W := Nat.mul_le_mul hC.2 hW.2
    _ = _ := Module.finrank_mul_finrank K C W

end Tower

private theorem proper_normal_of_not_cyclic
    {G : Type} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hP : IsPGroup p G) (hC : ¬ IsCyclic G) :
    ∃ S : Subgroup G, S.Normal ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
  have hN : Nontrivial G := not_subsingleton_iff_nontrivial.1 fun h =>
    hC ⟨⟨1,fun x => (h.elim 1 x) ▸ (Subgroup.zpowers (1 : G)).one_mem⟩⟩
  by_contra h
  have hS : IsSimpleGroup G :=
    { toNontrivial := hN
      eq_bot_or_eq_top_of_normal := fun S inst => by
        by_cases hb : S = ⊥
        · exact Or.inl hb
        · exact Or.inr (by_contra fun ht => h ⟨S,inst,hb,ht⟩) }
  exact hC (isCyclic_of_prime_card ((hP.isSimpleGroup_iff_card_eq).1 hS))

variable (p : ℕ) [Fact p.Prime]

private theorem classH2_pGroup_aux (d : ℕ) :
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L] [IsGalois K L], IsPGroup p Gal(L/K) → Module.finrank K L = d →
      Finite (classH2 K L) ∧ Nat.card (classH2 K L) ≤ Module.finrank K L := by
  refine Nat.strongRecOn d ?_
  intro d ih K L _ _ _ _ _ _ hP hd
  by_cases hC : IsCyclic Gal(L/K)
  · letI := hC
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
    have hx := cyclicGlobalH2_card g hg
    exact ⟨(Nat.card_pos_iff.mp (hx.symm ▸ Module.finrank_pos)).2,hx.le⟩
  · obtain ⟨N,hN,h0,h1⟩ := proper_normal_of_not_cyclic p hP hC
    letI := hN
    let F := fixedField N
    have hF : Module.finrank K F = N.index :=
      (IsGalois.card_aut_eq_finrank K F).symm.trans
      ((Nat.card_congr (IsGalois.normalAutEquivQuotient N).symm.toEquiv).trans N.index_eq_card.symm)
    have h₀ : 1 < Module.finrank F L :=
      (finrank_fixedField_eq_card N).symm ▸ N.one_lt_card_iff_ne_bot.2 h0
    have h₁ : 1 < Module.finrank K F := hF.symm ▸ N.one_lt_index_of_ne_top h1
    have hmul := Module.finrank_mul_finrank K F L
    have hm₀ : Module.finrank F L < d := by
      have hh := Nat.mul_lt_mul_of_pos_right h₁ (Nat.zero_lt_one.trans h₀)
      rwa [Nat.one_mul,hmul,hd] at hh
    have hm₁ : Module.finrank K F < d := by
      have hh := Nat.mul_lt_mul_of_pos_left h₀ (Nat.zero_lt_one.trans h₁)
      rwa [Nat.mul_one,hmul,hd] at hh
    have hp₁ : IsPGroup p Gal(F/K) :=
      (hP.to_quotient N).of_equiv (IsGalois.normalAutEquivQuotient N)
    have hp₂ : IsPGroup p Gal(L/F) :=
      (hP.to_subgroup N).of_equiv (IntermediateField.subgroupEquivAlgEquiv N)
    exact class_tower_size_le_of_bounds K F L (ih _ hm₁ K F hp₁ rfl) (ih _ hm₀ F L hp₂ rfl)

/-- Global class-representation H² is finite with the Galois degree as
an upper bound. This does not assume a global Brauer exact sequence. -/
theorem global_classH2_size_le_degree (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] :
    Finite (classH2 K L) ∧ Nat.card (classH2 K L) ≤ Module.finrank K L := by
  let A := classRep K L
  have hSyl (r : SylowPrime Gal(L/K)) : Finite (primeSylowH2 A r) ∧
      Nat.card (primeSylowH2 A r) ≤ Nat.card (primeSylow r : Subgroup Gal(L/K)) := by
    let N := (primeSylow r).toSubgroup
    let F := fixedField N
    let : Fact r.val.Prime := ⟨(Nat.mem_primeFactors.1 r.prop).1⟩
    have hP : IsPGroup r.val Gal(L/F) :=
      (primeSylow r).isPGroup'.of_equiv (IntermediateField.subgroupEquivAlgEquiv N)
    have hs := classH2_pGroup_aux r.val (Module.finrank F L) F L hP rfl
    let : Finite (classH2 F L) := hs.1
    let e := (subgroupCohomologyIso (K := K) N 2).toLinearEquiv.toEquiv
    exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans_le
      (hs.2.trans_eq (finrank_fixedField_eq_card N))⟩
  have h := finite_H2_size_of_sylow A hSyl
  exact ⟨h.1,h.2.trans_eq (IsGalois.card_aut_eq_finrank K L)⟩

#print axioms class_tower_H2_exact
#print axioms global_classH2_size_le_degree

end CasselsGlobalIdeleClassH2SizeScratch
