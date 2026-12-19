module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.FieldTheory.Galois.Basic
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.Unramified
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.Core.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
public import TruthMines.NormFormCampanaManin.NormTorusHeight
public import TruthMines.NormFormCampanaManin.OrbitExponent

/-!
# Orbit Intermediate Fields, Idele Transfer, and Spherical Grossencharacter Convexity Bounds

For each boundary weight orbit `o ∈ Γ_{M°}(Gal(E/K), m) / Gal(E/K)` with representative
`w_o = orbitRep o` and stabilizer `H_o = orbitStab o ≤ Gal(E/K)`, let
`F_o = IntermediateField.fixedField H_o` be the fixed intermediate number field.

This module constructs:
1. The canonical Galois idele transfer homomorphism `ideleTransfer o : Idele F_o →* Idele E`,
   its preservation of principal ideles, base-field ideles, and `Idele.unitBall`, the
   free-orbit `m`-th power surjectivity identity, and the exact Mackey bijection between
   `D_v`-fixed cosets `(G ⧸ H_o)^{D_v}` and relative degree-`1` places of `F_o` above any
   unramified finite place `v` of `K` together with the exact uniformizer valuation identity.
2. Normalized spherical Grossencharacters on arbitrary number fields `F`, their Tate `L`-functions
   (agreeing with `(1 : CFT.Hecke F).L ∅` when trivial and entire on all of `ℂ` when nontrivial),
   and the zero-Stirling vertical-strip Phragmén–Lindelöf convexity bound uniform over bounded
   finite-unit conductors and arbitrary archimedean frequency vectors.
-/

open Finset Filter MeasureTheory Set NumberField
open scoped Classical Topology

@[expose] public section

noncomputable section

namespace TruthMines.NormFormCampanaManin

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith

section OrbitFieldsAndTransfer

set_option linter.unusedSectionVars false

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E]

/-- Fixed intermediate number field `F_o = E^{H_o}` attached to a boundary weight orbit
`o ∈ WeightOrbit Gal(E/K) m`. -/
abbrev orbitField (K E : Type*) [Field K] [Field E] [Algebra K E] [Fintype Gal(E/K)]
    {m : ℕ} (o : WeightOrbit Gal(E/K) m) : IntermediateField K E :=
  IntermediateField.fixedField (orbitStab o)

lemma ringHom_comp_orbitField {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {h : Gal(E/K)} (hh : h ∈ orbitStab o) :
    (h : E →+* E).comp (algebraMap (orbitField K E o) E) =
      algebraMap (orbitField K E o) E := by
  ext x
  exact x.2 ⟨h, hh⟩

lemma smul_map_orbitField {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {h : Gal(E/K)} (hh : h ∈ orbitStab o) (α : Idele (orbitField K E o)) :
    h • Idele.map (algebraMap (orbitField K E o) E) α =
      Idele.map (algebraMap (orbitField K E o) E) α := by
  rw [Idele.smul_def, ← MonoidHom.comp_apply, ← Idele.map_comp,
    ringHom_comp_orbitField o hh]

/-- Well-defined weight `w_o(r)` on a left coset `q = r H_o ∈ Gal(E/K) ⧸ orbitStab o`. -/
def orbitCosetWeight {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (q : Gal(E/K) ⧸ orbitStab o) : ℕ :=
  Quotient.liftOn' q (fun r => orbitRep o r) fun a b hab => by
    have hmem : a⁻¹ * b ∈ orbitStab o := QuotientGroup.leftRel_apply.mp hab
    have hfix : (a⁻¹ * b) • orbitRep o = orbitRep o := hmem
    have hval := congrArg (fun v : WeightVec Gal(E/K) m => v a) hfix
    simpa [mul_assoc] using hval.symm

@[simp]
lemma orbitCosetWeight_mk {m : ℕ} (o : WeightOrbit Gal(E/K) m) (r : Gal(E/K)) :
    orbitCosetWeight o (r : Gal(E/K) ⧸ orbitStab o) = orbitRep o r := rfl

/-- Single-coset factor `(r • map_{F_o → E} α)^{w_o(r)}` on `Gal(E/K) ⧸ orbitStab o`. -/
def ideleCosetTerm {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (q : Gal(E/K) ⧸ orbitStab o) : Idele (orbitField K E o) →* Idele E where
  toFun α :=
    Quotient.liftOn' q
      (fun r => (r • Idele.map (algebraMap (orbitField K E o) E) α) ^ orbitRep o r)
      fun a b hab => by
        have hmem : a⁻¹ * b ∈ orbitStab o := QuotientGroup.leftRel_apply.mp hab
        have hb : b = a * (a⁻¹ * b) := by group
        have hsmul :
            b • Idele.map (algebraMap (orbitField K E o) E) α =
              a • Idele.map (algebraMap (orbitField K E o) E) α := by
          conv_lhs => rw [hb, mul_smul, smul_map_orbitField o hmem]
        have hw : orbitRep o b = orbitRep o a :=
          (orbitCosetWeight_mk o b).symm.trans
            ((congrArg (orbitCosetWeight o) (Quotient.sound' hab)).symm ▸ orbitCosetWeight_mk o a)
        rw [hsmul, hw]
  map_one' := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change (r • Idele.map (algebraMap (orbitField K E o) E) 1) ^ orbitRep o r = 1
    simp
  map_mul' α β := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change (r • Idele.map (algebraMap (orbitField K E o) E) (α * β)) ^ orbitRep o r =
      ((r • Idele.map _ α) ^ orbitRep o r) * ((r • Idele.map _ β) ^ orbitRep o r)
    rw [map_mul, MulDistribMulAction.smul_mul, mul_pow]

@[simp]
lemma ideleCosetTerm_mk {m : ℕ} (o : WeightOrbit Gal(E/K) m) (r : Gal(E/K))
    (α : Idele (orbitField K E o)) :
    ideleCosetTerm o (r : Gal(E/K) ⧸ orbitStab o) α =
      (r • Idele.map (algebraMap (orbitField K E o) E) α) ^ orbitRep o r := rfl

lemma continuous_ideleCosetTerm {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (q : Gal(E/K) ⧸ orbitStab o) :
    Continuous (ideleCosetTerm o q) := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  have heq : (ideleCosetTerm o (r : Gal(E/K) ⧸ orbitStab o) :
      Idele (orbitField K E o) → Idele E) =
      fun α => (r • Idele.map (algebraMap (orbitField K E o) E) α) ^ orbitRep o r := rfl
  rw [heq]
  exact ((continuous_const_smul r).comp (Idele.continuous_map _)).pow _

/-- Canonical idele transfer `Φ_o : Idele F_o →* Idele E` attached to an orbit `o`. -/
def ideleTransfer {m : ℕ} (o : WeightOrbit Gal(E/K) m) :
    Idele (orbitField K E o) →* Idele E where
  toFun α := ∏ q : Gal(E/K) ⧸ orbitStab o, ideleCosetTerm o q α
  map_one' := prod_eq_one fun q _ => map_one (ideleCosetTerm o q)
  map_mul' α β := by
    simp only [map_mul, prod_mul_distrib]

lemma ideleTransfer_apply {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (α : Idele (orbitField K E o)) :
    ideleTransfer o α = ∏ q : Gal(E/K) ⧸ orbitStab o, ideleCosetTerm o q α := rfl

lemma continuous_ideleTransfer {m : ℕ} (o : WeightOrbit Gal(E/K) m) :
    Continuous (ideleTransfer o) := by
  unfold ideleTransfer
  change Continuous fun α => ∏ q : Gal(E/K) ⧸ orbitStab o, ideleCosetTerm o q α
  exact continuous_finsetProd _ fun q _ => continuous_ideleCosetTerm o q

lemma ideleTransfer_diag {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (γ : (orbitField K E o)ˣ) :
    ∃ β : Eˣ, ideleTransfer o (Idele.diag γ) = Idele.diag β := by
  have hterm : ∀ q : Gal(E/K) ⧸ orbitStab o,
      ∃ β_q : Eˣ, ideleCosetTerm o q (Idele.diag γ) = Idele.diag β_q := by
    intro q
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨(r • Units.map (algebraMap (orbitField K E o) E).toMonoidHom γ) ^ orbitRep o r, ?_⟩
    rw [ideleCosetTerm_mk, Idele.map_diag, Idele.smul_diag, ← map_pow]
  choose β_q hβ_q using hterm
  refine ⟨∏ q : Gal(E/K) ⧸ orbitStab o, β_q q, ?_⟩
  rw [ideleTransfer_apply, map_prod]
  exact prod_congr rfl fun q _ => hβ_q q

lemma ideleTransfer_map_base {m : ℕ} (o : WeightOrbit Gal(E/K) m) (c : Idele K) :
    ideleTransfer o (Idele.map (algebraMap K (orbitField K E o)) c) =
      Idele.map (algebraMap K E) (c ^ (∑ q : Gal(E/K) ⧸ orbitStab o, orbitCosetWeight o q)) := by
  rw [ideleTransfer_apply, map_pow, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun q _ => ?_
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  rw [ideleCosetTerm_mk, orbitCosetWeight_mk, ← MonoidHom.comp_apply (Idele.map _),
    ← Idele.map_comp, ← IsScalarTower.algebraMap_eq K (orbitField K E o) E, Idele.smul_map]

lemma ideleTransfer_mem_unitBall {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {α : Idele (orbitField K E o)} (hα : α ∈ Idele.unitBall (orbitField K E o)) :
    ideleTransfer o α ∈ Idele.unitBall E := by
  intro w
  change ‖((ideleTransfer o α) w : w.Completion)‖ = 1
  rw [ideleTransfer_apply, Idele.prod_apply, Units.coe_prod, norm_prod]
  refine prod_eq_one fun q _ => ?_
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  rw [ideleCosetTerm_mk, Idele.pow_apply, Units.val_pow_eq_pow_val, norm_pow]
  have h1 : ‖(((r • Idele.map (algebraMap (orbitField K E o) E) α) w : w.Completionˣ) :
      w.Completion)‖ = 1 := by
    rw [Idele.smul_def, Idele.map_apply, Place.norm_mapUnits, Idele.map_apply,
      Place.norm_mapUnits]
    exact hα _
  rw [h1, one_pow]

/-- On the free orbit `o_free = ⟦w_0⟧` (`w_0(1) = m`, `w_0(g) = 0` for `g ≠ 1`), every `m`-th
power `β^m` in `Idele E` lies in the image of `ideleTransfer o_free`. -/
lemma exists_orbit_ideleTransfer_eq_pow
    (hd : 2 ≤ Fintype.card Gal(E/K)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ o₀ : WeightOrbit Gal(E/K) m,
      ∀ β : Idele E, ∃ α : Idele (orbitField K E o₀), ideleTransfer o₀ α = β ^ m := by
  classical
  have h1 : 1 < Fintype.card Gal(E/K) := lt_of_lt_of_le one_lt_two hd
  have : Nontrivial Gal(E/K) := Fintype.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : Gal(E/K))
  let w₀ : WeightVec Gal(E/K) m :=
    ⟨fun g => if g = 1 then m else 0,
      ⟨g₀, ite_eq_right_iff.mpr fun h => (hg₀ h).elim⟩, by simp⟩
  let o₀ : WeightOrbit Gal(E/K) m := toWeightOrbit w₀
  have hrel : (MulAction.orbitRel Gal(E/K) (WeightVec Gal(E/K) m)).r (orbitRep o₀) w₀ :=
    Quotient.exact (Quotient.out_eq o₀)
  obtain ⟨y₀, hy₀⟩ := hrel
  have hrep_apply : ∀ g : Gal(E/K), orbitRep o₀ g = if g = y₀⁻¹ then m else 0 := by
    intro g
    rw [← hy₀]
    change (if g * y₀ = 1 then m else 0) = if g = y₀⁻¹ then m else 0
    have hiff : g * y₀ = 1 ↔ g = y₀⁻¹ := mul_eq_one_iff_eq_inv
    by_cases h : g = y₀⁻¹
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
  have hstab_bot : orbitStab o₀ = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    have hfix : h • orbitRep o₀ = orbitRep o₀ := hh
    have hval := congrArg (fun v : WeightVec Gal(E/K) m => v y₀⁻¹) hfix
    change orbitRep o₀ (y₀⁻¹ * h) = orbitRep o₀ y₀⁻¹ at hval
    rw [hrep_apply, hrep_apply, ite_eq_left rfl] at hval
    by_cases heq : y₀⁻¹ * h = y₀⁻¹
    · exact mul_left_cancel (heq.trans (mul_one y₀⁻¹).symm)
    · rw [ite_eq_right heq] at hval
      omega
  have hfield_top : orbitField K E o₀ = (⊤ : IntermediateField K E) := by
    unfold orbitField
    rw [hstab_bot, IntermediateField.fixedField_bot]
  let eField : orbitField K E o₀ ≃+* E :=
    (IntermediateField.equivOfEq hfield_top).toRingEquiv.trans
      IntermediateField.topEquiv.toRingEquiv
  have he_coe : eField.toRingHom = algebraMap (orbitField K E o₀) E := by
    ext x; rfl
  refine ⟨o₀, fun β => ?_⟩
  let α : Idele (orbitField K E o₀) := Idele.map eField.symm.toRingHom (y₀ • β)
  refine ⟨α, ?_⟩
  have hmap_α : Idele.map (algebraMap (orbitField K E o₀) E) α = y₀ • β := by
    dsimp only [α]
    rw [← he_coe, ← MonoidHom.comp_apply, ← Idele.map_comp]
    have hcomp : eField.toRingHom.comp eField.symm.toRingHom = RingHom.id E :=
      RingHom.ext eField.apply_symm_apply
    rw [hcomp, Idele.map_id, MonoidHom.id_apply]
  rw [ideleTransfer_apply]
  let q₀ : Gal(E/K) ⧸ orbitStab o₀ := (y₀⁻¹ : Gal(E/K))
  rw [prod_eq_single_of_mem q₀ (mem_univ q₀)]
  · dsimp only [q₀]
    rw [ideleCosetTerm_mk, hmap_α, inv_smul_smul, hrep_apply, ite_eq_left rfl]
  · intro q _ hq
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    have hr : r ≠ y₀⁻¹ := fun h => hq (congrArg _ h)
    rw [ideleCosetTerm_mk, hrep_apply, ite_eq_right hr, pow_zero]

/-! ### Mackey bijection with degree-`1` places above unramified `v` -/

lemma relE_orbitField_eq_one {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1)
    (w : FinPlace.Above (algebraMap K E) v) :
    (w.1.comap (algebraMap (orbitField K E o) E)).relE
        (algebraMap K (orbitField K E o)) = 1 ∧
      w.1.relE (algebraMap (orbitField K E o) E) = 1 := by
  have hcomp : (algebraMap (orbitField K E o) E).comp
      (algebraMap K (orbitField K E o)) = algebraMap K E :=
    (IsScalarTower.algebraMap_eq K (orbitField K E o) E).symm
  have hprod := FinPlace.relE_comp (algebraMap K (orbitField K E o))
    (algebraMap (orbitField K E o) E) w.1
  rw [hcomp, hunr w] at hprod
  exact ⟨Nat.eq_one_of_mul_eq_one_right hprod.symm, Nat.eq_one_of_mul_eq_one_left hprod.symm⟩

lemma restrictScalars_smul_place {F : IntermediateField K E}
    (σ : Gal(E/F)) (p : Place E) :
    (σ.restrictScalars K) • p = σ • p :=
  Place.ext fun x => by
    rw [Place.abv_smul, Place.abv_smul]
    rfl

private lemma stabilizer_orbitField_equiv {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (w : FinPlace E) :
    Nat.card (MulAction.stabilizer Gal(E/orbitField K E o) (Place.fin w)) =
      Nat.card ↥(orbitStab o ⊓ MulAction.stabilizer Gal(E/K) (Place.fin w)) := by
  let F := orbitField K E o
  have hfix : F.fixingSubgroup = orbitStab o :=
    IntermediateField.fixingSubgroup_fixedField (orbitStab o)
  let e : F.fixingSubgroup ≃* Gal(E/F) := IntermediateField.fixingSubgroupEquiv F
  let f : ↥(orbitStab o ⊓ MulAction.stabilizer Gal(E/K) (Place.fin w)) ≃
      ↥(MulAction.stabilizer Gal(E/F) (Place.fin w)) :=
    { toFun := fun g =>
        ⟨e ⟨g.1, hfix.symm ▸ g.2.1⟩, by
          change (e ⟨g.1, hfix.symm ▸ g.2.1⟩) • Place.fin w = Place.fin w
          have hrs : (e ⟨g.1, hfix.symm ▸ g.2.1⟩).restrictScalars K = g.1 := rfl
          rw [← restrictScalars_smul_place (F := F), hrs]
          exact g.2.2⟩
      invFun := fun σ =>
        ⟨σ.1.restrictScalars K,
          ⟨hfix ▸ (e.symm σ.1).2, by
            change (σ.1.restrictScalars K) • Place.fin w = Place.fin w
            rw [restrictScalars_smul_place]
            exact σ.2⟩⟩
      left_inv := fun g => Subtype.ext (by
        change ((e ⟨g.1, _⟩).restrictScalars K) = g.1
        rfl)
      right_inv := fun σ => Subtype.ext (by
        apply (AlgEquiv.restrictScalars_injective K)
        rfl) }
  exact (Nat.card_congr f).symm

lemma relF_orbitField_eq_one_iff_stabilizer_le {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1)
    (w : FinPlace.Above (algebraMap K E) v) :
    (w.1.comap (algebraMap (orbitField K E o) E)).relF
        (algebraMap K (orbitField K E o)) = 1 ↔
      MulAction.stabilizer Gal(E/K) (Place.fin w.1) ≤ orbitStab o := by
  obtain ⟨_, he2⟩ := relE_orbitField_eq_one o hunr w
  let wE : FinPlace E := w.1
  have hcard_G : Nat.card (MulAction.stabilizer Gal(E/K) (Place.fin wE)) =
      wE.relF (algebraMap K E) := by
    rw [Place.card_stabilizer K (Place.fin wE), FinPlace.relDeg_fin, hunr w, one_mul]
  have hcard_H : Nat.card ↥(orbitStab o ⊓ MulAction.stabilizer Gal(E/K) (Place.fin wE)) =
      wE.relF (algebraMap (orbitField K E o) E) := by
    rw [← stabilizer_orbitField_equiv o wE,
      Place.card_stabilizer (orbitField K E o) (Place.fin wE),
      FinPlace.relDeg_fin, he2, one_mul]
  have hf_mul : wE.relF (algebraMap K E) =
      (wE.comap (algebraMap (orbitField K E o) E)).relF
        (algebraMap K (orbitField K E o)) *
        wE.relF (algebraMap (orbitField K E o) E) := by
    have h := FinPlace.relF_comp (algebraMap K (orbitField K E o))
      (algebraMap (orbitField K E o) E) wE
    rwa [← IsScalarTower.algebraMap_eq K (orbitField K E o) E] at h
  have hf_pos : 0 < wE.relF (algebraMap (orbitField K E o) E) :=
    FinPlace.relF_pos (algebraMap (orbitField K E o) E) wE
  constructor
  · intro hf1
    change (wE.comap (algebraMap (orbitField K E o) E)).relF _ = 1 at hf1
    rw [hf1, one_mul] at hf_mul
    have heq_card : Nat.card ↥(orbitStab o ⊓ MulAction.stabilizer Gal(E/K) (Place.fin wE)) =
        Nat.card (MulAction.stabilizer Gal(E/K) (Place.fin wE)) := by
      rw [hcard_H, hcard_G, hf_mul]
    have hsub_eq : orbitStab o ⊓ MulAction.stabilizer Gal(E/K) (Place.fin wE) =
        MulAction.stabilizer Gal(E/K) (Place.fin wE) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right heq_card.ge
    exact inf_eq_right.mp hsub_eq
  · intro hle
    rw [inf_of_le_right hle] at hcard_H
    have heq : wE.relF (algebraMap K E) = 1 * wE.relF (algebraMap (orbitField K E o) E) := by
      rw [one_mul, ← hcard_G, ← hcard_H]
    exact Nat.eq_of_mul_eq_mul_right hf_pos (hf_mul.symm.trans heq)

lemma stabilizer_inv_smul_le_iff_fixedCoset {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (w₀ : FinPlace E) (y : Gal(E/K)) :
    let D := MulAction.stabilizer Gal(E/K) (Place.fin w₀)
    MulAction.stabilizer Gal(E/K) (Place.fin (y⁻¹ • w₀)) ≤ orbitStab o ↔
      ∀ d : D, (d : Gal(E/K)) • (y : Gal(E/K) ⧸ orbitStab o) =
        (y : Gal(E/K) ⧸ orbitStab o) := by
  intro D
  constructor
  · intro hle d
    apply QuotientGroup.eq.mpr
    have hmem : y⁻¹ * (d : Gal(E/K)) * y ∈
        MulAction.stabilizer Gal(E/K) (Place.fin (y⁻¹ • w₀)) := by
      rw [MulAction.mem_stabilizer_iff, ← Place.smul_fin, mul_smul, mul_smul,
        smul_inv_smul, d.2]
    have hin : y⁻¹ * (d : Gal(E/K)) * y ∈ orbitStab o := hle hmem
    have : ((d : Gal(E/K)) * y)⁻¹ * y ∈ orbitStab o := by
      have heq : ((d : Gal(E/K)) * y)⁻¹ * y = (y⁻¹ * (d : Gal(E/K)) * y)⁻¹ := by group
      rw [heq]
      exact (orbitStab o).inv_mem hin
    exact this
  · intro hfix g hg
    rw [MulAction.mem_stabilizer_iff, ← Place.smul_fin] at hg
    have hd : y * g * y⁻¹ ∈ D := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hg, smul_inv_smul]
    have hq := QuotientGroup.eq.mp (hfix ⟨y * g * y⁻¹, hd⟩)
    change ((y * g * y⁻¹ * y)⁻¹ * y) ∈ orbitStab o at hq
    have heq : ((y * g * y⁻¹ * y)⁻¹ * y) = g⁻¹ := by group
    rw [heq] at hq
    exact (orbitStab o).inv_mem hq

lemma finPlace_comap_gal (g : Gal(E/K)) (z : FinPlace E) :
    z.comap (g : E →+* E) = g⁻¹ • z := by
  have h := FinPlace.comap_smul_self g (g⁻¹ • z)
  rwa [smul_inv_smul] at h

/-- Bijection between `D_v`-fixed cosets `q ∈ (Gal(E/K) ⧸ orbitStab o)^{D_v}` and relative
degree-`1` places of `orbitField K E o` above an unramified finite place `v` of `K`. -/
def fixedCosetEquivDegreeOnePlace {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1)
    (vTilde : FinPlace.Above (algebraMap K E) v) :
    {q : Gal(E/K) ⧸ orbitStab o //
      ∀ d : MulAction.stabilizer Gal(E/K) (Place.fin vTilde.1), (d : Gal(E/K)) • q = q} ≃
    {u : FinPlace.Above (algebraMap K (orbitField K E o)) v //
      u.1.relF (algebraMap K (orbitField K E o)) = 1} := by
  classical
  let F := orbitField K E o
  let D := MulAction.stabilizer Gal(E/K) (Place.fin vTilde.1)
  have hwell : ∀ a b : Gal(E/K), QuotientGroup.leftRel (orbitStab o) a b →
      (a⁻¹ • vTilde.1).comap (algebraMap F E) = (b⁻¹ • vTilde.1).comap (algebraMap F E) := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ orbitStab o := QuotientGroup.leftRel_apply.mp hab
    let h : Gal(E/K) := b⁻¹ * a
    have hh : h ∈ orbitStab o := by
      dsimp only [h]
      have heq : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
      rw [heq]; exact (orbitStab o).inv_mem hmem
    have hcomp : (h : E →+* E).comp (algebraMap F E) = algebraMap F E :=
      ringHom_comp_orbitField o hh
    conv_rhs => rw [← hcomp]
    rw [FinPlace.comap_comp, finPlace_comap_gal]
    have hsmul : h⁻¹ • (b⁻¹ • vTilde.1) = a⁻¹ • vTilde.1 := by
      dsimp only [h]
      rw [← mul_smul]
      have : (b⁻¹ * a)⁻¹ * b⁻¹ = a⁻¹ := by group
      rw [this]
    rw [hsmul]
  let toPlace (q : Gal(E/K) ⧸ orbitStab o) : FinPlace F :=
    Quotient.liftOn' q (fun y => (y⁻¹ • vTilde.1).comap (algebraMap F E)) hwell
  have htoPlace_over : ∀ q : Gal(E/K) ⧸ orbitStab o,
      (toPlace q).comap (algebraMap K F) = v := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    let wT : FinPlace E := vTilde.1
    have hwT : wT.comap (algebraMap K E) = v := vTilde.2
    change ((y⁻¹ • wT).comap (algebraMap F E)).comap (algebraMap K F) = v
    rw [← FinPlace.comap_comp]
    have hcomp : (algebraMap F E).comp (algebraMap K F) = algebraMap K E :=
      (IsScalarTower.algebraMap_eq K F E).symm
    rw [hcomp, FinPlace.comap_smul]
    exact hwT
  have htoPlace_relF : ∀ q : {q : Gal(E/K) ⧸ orbitStab o // ∀ d : D, (d : Gal(E/K)) • q = q},
      (toPlace q.1).relF (algebraMap K F) = 1 := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    change ((y⁻¹ • vTilde.1).comap (algebraMap F E)).relF (algebraMap K F) = 1
    let wy : FinPlace.Above (algebraMap K E) v :=
      ⟨y⁻¹ • vTilde.1, (FinPlace.comap_smul y⁻¹ vTilde.1).trans vTilde.2⟩
    rw [relF_orbitField_eq_one_iff_stabilizer_le o hunr wy]
    exact (stabilizer_inv_smul_le_iff_fixedCoset o vTilde.1 y).mpr hq
  refine Equiv.ofBijective
    (fun q => ⟨⟨toPlace q.1, htoPlace_over q.1⟩, htoPlace_relF q⟩) ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    apply Subtype.ext
    obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hcomap : (y₁⁻¹ • vTilde.1).comap (algebraMap F E) =
        (y₂⁻¹ • vTilde.1).comap (algebraMap F E) := by
      simpa [toPlace] using congrArg (fun x => x.1.1) heq
    obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := F) (L := E) hcomap
    have hfix : F.fixingSubgroup = orbitStab o :=
      IntermediateField.fixingSubgroup_fixedField (orbitStab o)
    let h : Gal(E/K) := σ.restrictScalars K
    have hh : h ∈ orbitStab o := by
      rw [← hfix]
      intro x
      exact σ.commutes x
    have hsmul : h • (y₁⁻¹ • vTilde.1) = y₂⁻¹ • vTilde.1 := by
      have hp := restrictScalars_smul_place (K := K) σ (Place.fin (y₁⁻¹ • vTilde.1))
      rw [Place.smul_fin, Place.smul_fin, hσ] at hp
      exact Place.fin.inj hp
    have hd_mem : y₂ * h * y₁⁻¹ ∈ D := by
      rw [MulAction.mem_stabilizer_iff, Place.smul_fin]
      apply congrArg Place.fin
      calc
        (y₂ * h * y₁⁻¹) • vTilde.1 = y₂ • (h • (y₁⁻¹ • vTilde.1)) := by
          rw [mul_assoc, mul_smul, mul_smul]
        _ = y₂ • (y₂⁻¹ • vTilde.1) := by rw [hsmul]
        _ = vTilde.1 := smul_inv_smul y₂ vTilde.1
    have hq₁_app := hq₁ ⟨y₂ * h * y₁⁻¹, hd_mem⟩
    have hmul_q : ((y₂ * h * y₁⁻¹ : Gal(E/K)) • (y₁ : Gal(E/K) ⧸ orbitStab o)) =
        (y₂ : Gal(E/K) ⧸ orbitStab o) := by
      change (((y₂ * h * y₁⁻¹) * y₁ : Gal(E/K)) : Gal(E/K) ⧸ orbitStab o) =
        (y₂ : Gal(E/K) ⧸ orbitStab o)
      have hgrp : (y₂ * h * y₁⁻¹) * y₁ = y₂ * h := by group
      rw [hgrp]
      apply QuotientGroup.eq.mpr
      have : (y₂ * h)⁻¹ * y₂ = h⁻¹ := by group
      rw [this]
      exact (orbitStab o).inv_mem hh
    exact hq₁_app.symm.trans hmul_q
  · rintro ⟨⟨u, hu_over⟩, hu_relF⟩
    obtain ⟨w_u, hw_u⟩ := FinPlace.comap_surjective (algebraMap F E) u
    have hw_over : w_u.comap (algebraMap K E) = v := by
      have hcomp : algebraMap K E = (algebraMap F E).comp (algebraMap K F) :=
        IsScalarTower.algebraMap_eq K F E
      have h1 := FinPlace.comap_comp (algebraMap K F) (algebraMap F E) w_u
      rw [← hcomp] at h1
      rw [h1, hw_u, hu_over]
    obtain ⟨g, hg⟩ := FinPlace.exists_smul (K := K) (L := E) (hw_over.trans vTilde.2.symm)
    let y : Gal(E/K) := g
    have hy_eq : y⁻¹ • vTilde.1 = w_u := by
      rw [← hg, inv_smul_smul]
    let wy : FinPlace.Above (algebraMap K E) v := ⟨w_u, hw_over⟩
    have hstab_le : MulAction.stabilizer Gal(E/K) (Place.fin (y⁻¹ • vTilde.1)) ≤ orbitStab o := by
      rw [hy_eq]
      exact (relF_orbitField_eq_one_iff_stabilizer_le o hunr wy).mp (by rwa [hw_u])
    have hq_fix : ∀ d : D, (d : Gal(E/K)) • (y : Gal(E/K) ⧸ orbitStab o) =
        (y : Gal(E/K) ⧸ orbitStab o) :=
      (stabilizer_inv_smul_le_iff_fixedCoset o vTilde.1 y).mp hstab_le
    refine ⟨⟨(y : Gal(E/K) ⧸ orbitStab o), hq_fix⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change (y⁻¹ • vTilde.1).comap (algebraMap F E) = u
    rw [hy_eq, hw_u]

lemma absNorm_degreeOnePlace {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {v : FinPlace K}
    (u : {u : FinPlace.Above (algebraMap K (orbitField K E o)) v //
      u.1.relF (algebraMap K (orbitField K E o)) = 1}) :
    u.1.1.asIdeal.absNorm = v.asIdeal.absNorm := by
  rw [FinPlace.absNorm_relF u.1.2, u.2, pow_one]

/-- Exact uniformizer valuation identity for `ideleTransfer o` at an unramified finite place `v`:
for every `D_v`-fixed coset `q` and its corresponding degree-`1` place `u` of `F_o` above `v`,
`ideleTransfer o (single (.fin u) u.uniformizer)` is trivial at all infinite places and at all
finite places of `E` not above `v`, and has valuation `(orbitCosetEval o q g : ℤ)` at every
place `g • vTilde` above `v`. -/
theorem ideleTransfer_single_degreeOnePlace {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1)
    (vTilde : FinPlace.Above (algebraMap K E) v)
    (q : {q : Gal(E/K) ⧸ orbitStab o //
      ∀ d : MulAction.stabilizer Gal(E/K) (Place.fin vTilde.1), (d : Gal(E/K)) • q = q}) :
    let u := (fixedCosetEquivDegreeOnePlace o hunr vTilde q).1.1
    let β := ideleTransfer o (Idele.single (.fin u) u.uniformizer)
    (∀ u_inf : InfinitePlace E, β (.inf u_inf) = 1) ∧
    (∀ w : FinPlace E, w.comap (algebraMap K E) ≠ v → w.ord (β (.fin w)) = 0) ∧
    (∀ g : Gal(E/K), (g • vTilde.1).ord (β (.fin (g • vTilde.1))) =
      ((orbitCosetEval o q.1 g : ℕ) : ℤ)) := by
  classical
  let F := orbitField K E o
  let D := MulAction.stabilizer Gal(E/K) (Place.fin vTilde.1)
  intro u β
  have hu_over : u.comap (algebraMap K F) = v :=
    (fixedCosetEquivDegreeOnePlace o hunr vTilde q).1.2
  obtain ⟨y, hy_q⟩ := QuotientGroup.mk_surjective q.1
  have hu_def : u = (y⁻¹ • vTilde.1).comap (algebraMap F E) := by
    have hq_eq : q = ⟨(y : Gal(E/K) ⧸ orbitStab o), hy_q ▸ q.2⟩ :=
      Subtype.ext hy_q.symm
    change ((fixedCosetEquivDegreeOnePlace o hunr vTilde q).1.1) = _
    rw [hq_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro u_inf
    dsimp only [β]
    rw [ideleTransfer_apply, Idele.prod_apply]
    refine prod_eq_one fun q' _ => ?_
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q'
    rw [ideleCosetTerm_mk, Idele.pow_apply, Idele.smul_def, Idele.map_apply, Idele.map_apply]
    have hne : ((Place.inf u_inf).comap (r : E →+* E)).comap (algebraMap F E) ≠ Place.fin u := by
      intro heq
      have hinf : (((Place.inf u_inf).comap (r : E →+* E)).comap (algebraMap F E)).IsInf := by
        rw [Place.isInf_comap, Place.isInf_comap]
        exact Place.isInf_inf u_inf
      rw [heq] at hinf
      exact Place.not_isInf_fin u hinf
    rw [Idele.single_ne hne, map_one, map_one, one_pow]
  · intro w hw_ne
    dsimp only [β]
    rw [ideleTransfer_apply, Idele.prod_apply]
    change (w.ordHom (∏ q' : Gal(E/K) ⧸ orbitStab o,
      ideleCosetTerm o q' (Idele.single (.fin u) u.uniformizer) (.fin w))).toAdd = 0
    rw [map_prod]
    change ∑ q' : Gal(E/K) ⧸ orbitStab o,
      w.ord (ideleCosetTerm o q' (Idele.single (.fin u) u.uniformizer) (.fin w)) = 0
    refine sum_eq_zero fun q' _ => ?_
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q'
    rw [ideleCosetTerm_mk, Idele.pow_apply, FinPlace.ord_pow, Idele.smul_def, Idele.map_apply,
      Idele.map_apply]
    have hne : ((Place.fin w).comap (r : E →+* E)).comap (algebraMap F E) ≠ Place.fin u := by
      intro heq
      have hfin : ((Place.fin w).comap (r : E →+* E)).comap (algebraMap F E) =
          Place.fin ((w.comap (r : E →+* E)).comap (algebraMap F E)) := rfl
      have hcomap_u : (w.comap (r : E →+* E)).comap (algebraMap F E) = u :=
        Place.fin.inj (hfin.symm.trans heq)
      have hv_eq : w.comap (algebraMap K E) = v := by
        rw [finPlace_comap_gal] at hcomap_u
        have h1 := congrArg (FinPlace.comap (algebraMap K F)) hcomap_u
        rw [← FinPlace.comap_comp] at h1
        have hcomp : (algebraMap F E).comp (algebraMap K F) = algebraMap K E :=
          (IsScalarTower.algebraMap_eq K F E).symm
        rw [hcomp, FinPlace.comap_smul, hu_over] at h1
        exact h1
      exact hw_ne hv_eq
    rw [Idele.single_ne hne, map_one, map_one, FinPlace.ord_one, mul_zero]
  · intro g
    dsimp only [β]
    rw [ideleTransfer_apply, Idele.prod_apply]
    change ((g • vTilde.1).ordHom (∏ q' : Gal(E/K) ⧸ orbitStab o,
      ideleCosetTerm o q' (Idele.single (.fin u) u.uniformizer)
        (.fin (g • vTilde.1)))).toAdd = _
    rw [map_prod]
    change ∑ q' : Gal(E/K) ⧸ orbitStab o,
      (g • vTilde.1).ord (ideleCosetTerm o q' (Idele.single (.fin u) u.uniformizer)
        (.fin (g • vTilde.1))) = _
    let q_target : Gal(E/K) ⧸ orbitStab o := ((g * y : Gal(E/K)) : Gal(E/K) ⧸ orbitStab o)
    rw [sum_eq_single_of_mem q_target (mem_univ q_target)]
    · dsimp only [q_target]
      rw [ideleCosetTerm_mk, Idele.pow_apply, FinPlace.ord_pow]
      have hplace_r : (Place.fin (g • vTilde.1)).comap ((g * y : Gal(E/K)) : E →+* E) =
          Place.fin (y⁻¹ • vTilde.1) := by
        apply congrArg Place.fin
        rw [finPlace_comap_gal, mul_inv_rev, mul_smul, inv_smul_smul]
      have hplace_u : (Place.fin (y⁻¹ • vTilde.1)).comap (algebraMap F E) = Place.fin u :=
        congrArg Place.fin hu_def.symm
      have hrelE_gy : (g • vTilde.1).relE ((g * y : Gal(E/K)) : E →+* E) = 1 :=
        FinPlace.relE_equiv (g * y : Gal(E/K)).toRingEquiv (g • vTilde.1)
      rw [Idele.smul_def, Idele.map_apply_of hplace_r, FinPlace.ord_mapUnits hplace_r,
        hrelE_gy, Nat.cast_one, one_mul,
        Idele.map_apply_of hplace_u, FinPlace.ord_mapUnits hplace_u]
      let wy : FinPlace.Above (algebraMap K E) v :=
        ⟨y⁻¹ • vTilde.1, (FinPlace.comap_smul y⁻¹ vTilde.1).trans vTilde.2⟩
      rw [(relE_orbitField_eq_one o hunr wy).2, Nat.cast_one, one_mul,
        Idele.single_same, FinPlace.ord_uniformizer, mul_one, ← hy_q, orbitCosetEval_mk,
        WeightVec.smul_apply]
    · intro q' _ hq'
      obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q'
      rw [ideleCosetTerm_mk, Idele.pow_apply, FinPlace.ord_pow, Idele.smul_def, Idele.map_apply,
        Idele.map_apply]
      have hne : ((Place.fin (g • vTilde.1)).comap (r : E →+* E)).comap (algebraMap F E) ≠
          Place.fin u := by
        intro heq
        have hcomap_u : (r⁻¹ • (g • vTilde.1)).comap (algebraMap F E) =
            (y⁻¹ • vTilde.1).comap (algebraMap F E) := by
          have h1 : ((g • vTilde.1).comap (r : E →+* E)).comap (algebraMap F E) = u :=
            Place.fin.inj heq
          rw [finPlace_comap_gal] at h1
          exact h1.trans hu_def
        obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := F) (L := E) hcomap_u
        have hfix : F.fixingSubgroup = orbitStab o :=
          IntermediateField.fixingSubgroup_fixedField (orbitStab o)
        let h : Gal(E/K) := σ.restrictScalars K
        have hh : h ∈ orbitStab o := by
          rw [← hfix]; intro x; exact σ.commutes x
        have hsmul : h • ((r⁻¹ * g) • vTilde.1) = y⁻¹ • vTilde.1 := by
          rw [mul_smul]
          have hp := restrictScalars_smul_place (K := K) σ (Place.fin (r⁻¹ • (g • vTilde.1)))
          rw [Place.smul_fin, Place.smul_fin, hσ] at hp
          exact Place.fin.inj hp
        have hd_mem : y * h * r⁻¹ * g ∈ D := by
          rw [MulAction.mem_stabilizer_iff, Place.smul_fin]
          apply congrArg Place.fin
          calc
            (y * h * r⁻¹ * g) • vTilde.1 = y • (h • ((r⁻¹ * g) • vTilde.1)) := by
              simp only [mul_assoc, mul_smul]
            _ = y • (y⁻¹ • vTilde.1) := by rw [hsmul]
            _ = vTilde.1 := smul_inv_smul y vTilde.1
        have hq_fix_y : ((y * h * r⁻¹ * g : Gal(E/K)) • (y : Gal(E/K) ⧸ orbitStab o)) =
            (y : Gal(E/K) ⧸ orbitStab o) := by
          have := q.2 ⟨y * h * r⁻¹ * g, hd_mem⟩
          rwa [← hy_q] at this
        have hrel := QuotientGroup.eq.mp hq_fix_y
        change (((y * h * r⁻¹ * g) * y)⁻¹ * y) ∈ orbitStab o at hrel
        have h_in_stab : r⁻¹ * (g * y) ∈ orbitStab o := by
          have heq_grp : (((y * h * r⁻¹ * g) * y)⁻¹ * y) = y⁻¹ * g⁻¹ * r * h⁻¹ := by group
          rw [heq_grp] at hrel
          have h1 := (orbitStab o).mul_mem hrel hh
          have heq2 : (y⁻¹ * g⁻¹ * r * h⁻¹) * h = (r⁻¹ * (g * y))⁻¹ := by group
          rw [heq2] at h1
          exact (orbitStab o).inv_mem h1
        exact hq' (QuotientGroup.eq.mpr h_in_stab)
      rw [Idele.single_ne hne, map_one, map_one, FinPlace.ord_one, mul_zero]

end OrbitFieldsAndTransfer

section SphericalGrossencharBase

open scoped ComplexConjugate FourierTransform

/-- The unit circle `S¹ ⊂ ℂ` has no small subgroups: any element of norm `1` whose positive
powers all have real part `≥ 1/2` equals `1`. -/
lemma no_small_subgroups_circle {z : ℂ} (hz : ‖z‖ = 1)
    (hre : ∀ n : ℕ, (1 / 2 : ℝ) ≤ (z ^ n).re) : z = 1 := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    simpa [Complex.normSq_apply, sq] using h1
  have him_not_pos : ∀ w : ℂ, ‖w‖ = 1 → (∀ n : ℕ, (1 / 2 : ℝ) ≤ (w ^ n).re) → ¬ 0 < w.im := by
    intro w hw hw_re hw_im
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
      simpa [Complex.normSq_apply, sq] using h1
    have hw_re1 : (1 / 2 : ℝ) ≤ w.re := by simpa using hw_re 1
    have hw_re_pos : 0 < w.re := by linarith
    have hw_re_lt : w.re < 1 := by
      nlinarith [sq_pos_of_pos hw_im]
    have him_pow_pos : ∀ n : ℕ, 1 ≤ n → 0 < (w ^ n).im := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simpa using hw_im
        · rw [pow_succ, Complex.mul_im]
          have h1 : 0 < (w ^ k).re := lt_of_lt_of_le (by norm_num) (hw_re k)
          have h2 : 0 < (w ^ k).im := ih hk_pos
          positivity
    have hre_pow_le : ∀ n : ℕ, 1 ≤ n → (w ^ n).re ≤ w.re ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simp
        · rw [pow_succ, pow_succ, Complex.mul_re]
          have him_k : 0 < (w ^ k).im := him_pow_pos k hk_pos
          have hsub : (w ^ k).re * w.re - (w ^ k).im * w.im ≤ (w ^ k).re * w.re := by
            nlinarith
          exact hsub.trans (mul_le_mul_of_nonneg_right (ih hk_pos) hw_re_pos.le)
    have htend : Tendsto (fun n : ℕ => w.re ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hw_re_pos.le hw_re_lt
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (eventually_ge_atTop 1) |>.exists
    linarith [hw_re N, hre_pow_le N hN.2, hN.1]
  have him0 : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · exfalso
      refine him_not_pos (conj z) (by rw [Complex.norm_conj, hz]) (fun n => ?_) (by simp [hneg])
      rw [← map_pow, Complex.conj_re]
      exact hre n
    · exact hzero
    · exact (him_not_pos z hz hre hpos).elim
  have hre1_ge : (1 / 2 : ℝ) ≤ z.re := by simpa using hre 1
  have hre1 : z.re = 1 := by nlinarith
  exact Complex.ext hre1 him0

/-- Normalized spherical Grossencharacter on a number field `F`: a continuous unitary character
of `Idele F` trivial on principal ideles `Fˣ`, spherical at all archimedean places with normalized
frequency vector `∑_w d_w κ_w = 0`. -/
structure SphericalGrossenchar (F : Type*) [Field F] [NumberField F] where
  toHom : Idele F →* ℂ
  continuous_toHom : Continuous toHom
  norm_eq_one : ∀ t : Idele F, ‖toHom t‖ = 1
  map_diag : ∀ x : Fˣ, toHom (Idele.diag x) = 1
  archFreq : InfinitePlace F → ℝ
  sum_deg_archFreq : ∑ w : InfinitePlace F, ((Place.inf w).deg : ℝ) * archFreq w = 0
  apply_single_inf : ∀ (w : InfinitePlace F) (z : (Place.inf w).Completionˣ),
    toHom (Idele.single (.inf w) z) =
      ((Place.inf w).moduleCharacter z : ℂ) ^ (Complex.I * (archFreq w : ℂ))

namespace SphericalGrossenchar

variable {F : Type*} [Field F] [NumberField F]

private lemma posRealUnit_moduleCharacter (w : InfinitePlace F) (x : ℝ) :
    ∃ z : (Place.inf w).Completionˣ,
      (Place.inf w).moduleCharacter z = Real.exp x := by
  let v := Place.inf w
  let y := Real.exp (x / v.deg / 2)
  let z0 : v.Completionˣ := Units.mk0 (algebraMap ℝ _ y)
    ((map_ne_zero _).mpr (Real.exp_pos _).ne')
  refine ⟨z0 ^ 2, ?_⟩
  rw [Place.moduleCharacter_def, Units.val_pow_eq_pow_val, norm_pow]
  have hnorm : ‖z0.val‖ = y :=
    (norm_algebraMap' _ _).trans (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  rw [hnorm, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hdeg : (v.deg : ℝ) ≠ 0 := by exact_mod_cast v.deg_pos.ne'
  congr 1
  push_cast
  field_simp
  ring

private lemma archFreq_unique {ψ₁ ψ₂ : SphericalGrossenchar F}
    (h : ∀ t : Idele F, ψ₁.toHom t = ψ₂.toHom t) :
    ψ₁.archFreq = ψ₂.archFreq := by
  funext w
  have hexp : ∀ x : ℝ,
      Complex.exp (Complex.I * (ψ₁.archFreq w : ℂ) * (x : ℂ)) =
        Complex.exp (Complex.I * (ψ₂.archFreq w : ℂ) * (x : ℂ)) := by
    intro x
    obtain ⟨z, hz⟩ := posRealUnit_moduleCharacter w x
    have h1 := ψ₁.apply_single_inf w z
    have h2 := ψ₂.apply_single_inf w z
    rw [h] at h1
    have heq := h1.symm.trans h2
    have hmc_ne : ((Place.inf w).moduleCharacter z : ℂ) ≠ 0 := by
      rw [hz]; exact_mod_cast (Real.exp_pos x).ne'
    rw [Complex.cpow_def_of_ne_zero hmc_ne, Complex.cpow_def_of_ne_zero hmc_ne,
      ← Complex.ofReal_log ((Place.inf w).moduleCharacter_pos z).le, hz, Real.log_exp] at heq
    simpa [mul_comm] using heq
  have hd1 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ψ₁.archFreq w : ℂ) * (x : ℂ)))
      (Complex.I * (ψ₁.archFreq w : ℂ)) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul
      (Complex.I * (ψ₁.archFreq w : ℂ))).cexp)
  have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ψ₂.archFreq w : ℂ) * (x : ℂ)))
      (Complex.I * (ψ₂.archFreq w : ℂ)) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul
      (Complex.I * (ψ₂.archFreq w : ℂ))).cexp)
  rw [funext hexp] at hd1
  have hIeq : Complex.I * (ψ₁.archFreq w : ℂ) = Complex.I * (ψ₂.archFreq w : ℂ) :=
    hd1.unique hd2
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hIeq)

instance : FunLike (SphericalGrossenchar F) (Idele F) ℂ where
  coe ψ := ψ.toHom
  coe_injective ψ₁ ψ₂ h := by
    have hhom : ψ₁.toHom = ψ₂.toHom := DFunLike.coe_injective h
    have haf : ψ₁.archFreq = ψ₂.archFreq := archFreq_unique (congrFun h)
    cases ψ₁; cases ψ₂; simp only [mk.injEq]; exact ⟨hhom, haf⟩

instance : MonoidHomClass (SphericalGrossenchar F) (Idele F) ℂ where
  map_one ψ := ψ.toHom.map_one
  map_mul ψ := ψ.toHom.map_mul

@[ext]
lemma ext {ψ₁ ψ₂ : SphericalGrossenchar F} (h : ∀ t : Idele F, ψ₁ t = ψ₂ t) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h

@[simp] lemma apply_toHom (ψ : SphericalGrossenchar F) (t : Idele F) : ψ.toHom t = ψ t := rfl

lemma apply_single_inf' (ψ : SphericalGrossenchar F) (w : InfinitePlace F)
    (z : (Place.inf w).Completionˣ) :
    ψ (Idele.single (.inf w) z) =
      ((Place.inf w).moduleCharacter z : ℂ) ^ (Complex.I * (ψ.archFreq w : ℂ)) :=
  ψ.apply_single_inf w z

@[simp] lemma apply_diag (ψ : SphericalGrossenchar F) (x : Fˣ) : ψ (Idele.diag x) = 1 :=
  ψ.map_diag x

@[simp] lemma norm_apply (ψ : SphericalGrossenchar F) (t : Idele F) : ‖ψ t‖ = 1 :=
  ψ.norm_eq_one t

lemma ne_zero (ψ : SphericalGrossenchar F) (t : Idele F) : ψ t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [ψ.norm_apply]; exact one_ne_zero)

@[fun_prop]
lemma continuous (ψ : SphericalGrossenchar F) : Continuous ψ := ψ.continuous_toHom

instance : One (SphericalGrossenchar F) where
  one :=
    { toHom := 1
      continuous_toHom := continuous_const
      norm_eq_one := fun _ => norm_one
      map_diag := fun _ => rfl
      archFreq := 0
      sum_deg_archFreq := by simp
      apply_single_inf := fun _ _ => by simp }

instance : Mul (SphericalGrossenchar F) where
  mul ψ₁ ψ₂ :=
    { toHom := ψ₁.toHom * ψ₂.toHom
      continuous_toHom := ψ₁.continuous.mul ψ₂.continuous
      norm_eq_one := fun t => by
        change ‖ψ₁ t * ψ₂ t‖ = 1
        rw [norm_mul, ψ₁.norm_apply, ψ₂.norm_apply, one_mul]
      map_diag := fun x => by
        change ψ₁ (Idele.diag x) * ψ₂ (Idele.diag x) = 1
        rw [ψ₁.apply_diag, ψ₂.apply_diag, one_mul]
      archFreq := ψ₁.archFreq + ψ₂.archFreq
      sum_deg_archFreq := by
        simp only [Pi.add_apply, mul_add, sum_add_distrib,
          ψ₁.sum_deg_archFreq, ψ₂.sum_deg_archFreq, add_zero]
      apply_single_inf := fun w z => by
        change ψ₁ (Idele.single (.inf w) z) * ψ₂ (Idele.single (.inf w) z) = _
        rw [ψ₁.apply_single_inf', ψ₂.apply_single_inf', Pi.add_apply, Complex.ofReal_add, mul_add,
          Complex.cpow_add _ _ (by exact_mod_cast ((Place.inf w).moduleCharacter_pos z).ne')] }

instance : Inv (SphericalGrossenchar F) where
  inv ψ :=
    { toHom :=
        { toFun := fun t => (ψ t)⁻¹
          map_one' := by simp
          map_mul' := fun a b => by rw [map_mul, mul_inv] }
      continuous_toHom := ψ.continuous.inv₀ ψ.ne_zero
      norm_eq_one := fun t => by
        change ‖(ψ t)⁻¹‖ = 1
        rw [norm_inv, ψ.norm_apply, inv_one]
      map_diag := fun x => by
        change (ψ (Idele.diag x))⁻¹ = 1
        rw [ψ.apply_diag, inv_one]
      archFreq := -ψ.archFreq
      sum_deg_archFreq := by
        simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, ψ.sum_deg_archFreq, neg_zero]
      apply_single_inf := fun w z => by
        change (ψ (Idele.single (.inf w) z))⁻¹ = _
        rw [ψ.apply_single_inf', Pi.neg_apply, Complex.ofReal_neg, mul_neg, Complex.cpow_neg] }

@[simp] lemma one_apply (t : Idele F) : (1 : SphericalGrossenchar F) t = 1 := rfl
@[simp] lemma mul_apply (ψ₁ ψ₂ : SphericalGrossenchar F) (t : Idele F) :
    (ψ₁ * ψ₂) t = ψ₁ t * ψ₂ t := rfl
@[simp] lemma inv_apply (ψ : SphericalGrossenchar F) (t : Idele F) :
    (ψ⁻¹) t = (ψ t)⁻¹ := rfl
@[simp] lemma one_archFreq : (1 : SphericalGrossenchar F).archFreq = 0 := rfl
@[simp] lemma inv_archFreq (ψ : SphericalGrossenchar F) : (ψ⁻¹).archFreq = -ψ.archFreq := rfl

instance : CommGroup (SphericalGrossenchar F) where
  mul_assoc _ _ _ := ext fun _ => mul_assoc ..
  one_mul _ := ext fun _ => one_mul ..
  mul_one _ := ext fun _ => mul_one ..
  inv_mul_cancel ψ := ext fun t => inv_mul_cancel₀ (ψ.ne_zero t)
  mul_comm _ _ := ext fun _ => mul_comm ..

/-- Supremum norm `‖ψ_∞‖ = max_{w | ∞} |κ_w|` of the archimedean frequency vector. -/
def archNorm (ψ : SphericalGrossenchar F) : ℝ :=
  univ.sup' univ_nonempty (fun w : InfinitePlace F => |ψ.archFreq w|)

lemma abs_archFreq_le_archNorm (ψ : SphericalGrossenchar F) (w : InfinitePlace F) :
    |ψ.archFreq w| ≤ ψ.archNorm :=
  le_sup' (fun u : InfinitePlace F => |ψ.archFreq u|) (mem_univ w)

lemma archNorm_nonneg (ψ : SphericalGrossenchar F) : 0 ≤ ψ.archNorm := by
  let w₀ : InfinitePlace F := Classical.arbitrary _
  exact (abs_nonneg _).trans (ψ.abs_archFreq_le_archNorm w₀)

@[simp] lemma archNorm_inv (ψ : SphericalGrossenchar F) : (ψ⁻¹).archNorm = ψ.archNorm := by
  unfold archNorm
  simp only [inv_archFreq, Pi.neg_apply, abs_neg]

/-- Local component at a finite place `w`. -/
def finComp (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    (Place.fin w).Completionˣ →* ℂ :=
  ψ.toHom.comp (Idele.single (.fin w))

@[simp] lemma finComp_apply (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completionˣ) :
    ψ.finComp w x = ψ (Idele.single (.fin w) x) := rfl

@[simp] lemma finComp_inv (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completionˣ) :
    (ψ⁻¹).finComp w x = (ψ.finComp w x)⁻¹ := rfl

@[simp] lemma norm_finComp (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completionˣ) :
    ‖ψ.finComp w x‖ = 1 :=
  ψ.norm_apply _

private def ultraPrincipalUnits (w : FinPlace F) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Subgroup (Place.fin w).Completionˣ where
  carrier := {x | ‖(x : (Place.fin w).Completion) - 1‖ ≤ r}
  one_mem' := by simp [hr0.le]
  mul_mem' {x y} hx hy := by
    have : IsUltrametricDist (Place.fin w).Completion :=
      (Place.fin w).isUltrametricDist (Place.not_isInf_fin w)
    have hnx : ‖(x : (Place.fin w).Completion)‖ ≤ 1 := by
      have h1 : (x : (Place.fin w).Completion) = ((x : _) - 1) + 1 := by ring
      rw [h1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.trans hr1.le) (by simp))
    have hmul : ((x * y : (Place.fin w).Completionˣ) : (Place.fin w).Completion) - 1 =
        (x : _) * ((y : _) - 1) + ((x : _) - 1) := by
      push_cast; ring
    change ‖((x * y : (Place.fin w).Completionˣ) : (Place.fin w).Completion) - 1‖ ≤ r
    rw [hmul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hnx).trans hy
  inv_mem' {x} hx := by
    have : IsUltrametricDist (Place.fin w).Completion :=
      (Place.fin w).isUltrametricDist (Place.not_isInf_fin w)
    have hnx : ‖(x : (Place.fin w).Completion)‖ = 1 := by
      have h1 : (x : (Place.fin w).Completion) = 1 + ((x : _) - 1) := by ring
      rw [h1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
      · simp [max_eq_left (hx.trans hr1.le)]
      · simp [(hx.trans_lt hr1).ne']
    have hinv : ((x⁻¹ : (Place.fin w).Completionˣ) : (Place.fin w).Completion) - 1 =
        -(x⁻¹ : _) * ((x : _) - 1) := by
      have hx0 : (x : (Place.fin w).Completion) ≠ 0 := x.ne_zero
      push_cast
      field_simp
      ring
    change ‖((x⁻¹ : (Place.fin w).Completionˣ) : (Place.fin w).Completion) - 1‖ ≤ r
    rw [hinv, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, hnx, inv_one, one_mul]
    exact hx

lemma isOpen_ker_finComp (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    IsOpen ((ψ.finComp w).ker : Set (Place.fin w).Completionˣ) := by
  have : IsUltrametricDist (Place.fin w).Completion :=
    (Place.fin w).isUltrametricDist (Place.not_isInf_fin w)
  have hcont : Continuous (ψ.finComp w) := ψ.continuous.comp (Idele.continuous_single (.fin w))
  have hopen_half : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnhds : (ψ.finComp w) ⁻¹' {z : ℂ | (1 / 2 : ℝ) < z.re} ∈
      𝓝 (1 : (Place.fin w).Completionˣ) :=
    (hopen_half.preimage hcont).mem_nhds (by norm_num)
  rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.nhds_eq_comap, mem_comap] at hnhds
  obtain ⟨V, hV, hVsub⟩ := hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let U := ultraPrincipalUnits w r hr0 hr1
  have hU_open : IsOpen (U : Set (Place.fin w).Completionˣ) := by
    have heq : (U : Set (Place.fin w).Completionˣ) =
        Units.val ⁻¹' Metric.closedBall (1 : (Place.fin w).Completion) r := by
      ext x; simp [U, ultraPrincipalUnits, Metric.mem_closedBall, dist_eq_norm]
    rw [heq]
    exact (IsUltrametricDist.isClopen_closedBall _ hr0.ne').isOpen.preimage Units.continuous_val
  refine Subgroup.isOpen_mono (H₁ := U) ?_ hU_open
  intro x hx
  change ψ.finComp w x = 1
  refine no_small_subgroups_circle (ψ.norm_finComp w x) fun n => ?_
  rw [← map_pow]
  have hxn : x ^ n ∈ U := U.pow_mem hx n
  have hdist : (x ^ n : (Place.fin w).Completionˣ).val ∈
      Metric.ball (1 : (Place.fin w).Completion) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hxn ((min_le_left _ _).trans_lt (half_lt_self hε))
  exact le_of_lt (hVsub (hball hdist))

lemma isLocallyConstant_finComp (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    IsLocallyConstant (ψ.finComp w) :=
  CFT.Char.locallyConstant_aux (ψ.finComp w) (ψ.isOpen_ker_finComp w)

/-- Unramifiedness of `ψ` at a finite place `w`. -/
def Unramified (ψ : SphericalGrossenchar F) (w : FinPlace F) : Prop :=
  ∀ x ∈ (Place.fin w).subgroup, ψ.finComp w x = 1

@[simp] lemma unramified_one (w : FinPlace F) : (1 : SphericalGrossenchar F).Unramified w :=
  fun _ _ => rfl

@[simp] lemma unramified_inv (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    (ψ⁻¹).Unramified w ↔ ψ.Unramified w := by
  simp [Unramified]

lemma unramified_of_subgroup_le_ker {ψ : SphericalGrossenchar F} {w : FinPlace F}
    {H₀ : Subgroup (Idele F)} (hker : H₀ ≤ ψ.toHom.ker)
    (hw : (Place.fin w).subgroup ≤ H₀.comap (Idele.single (.fin w))) :
    ψ.Unramified w :=
  fun _ hx => hker (hw hx)

lemma eventually_unramified (ψ : SphericalGrossenchar F) :
    ∀ᶠ w : FinPlace F in cofinite, ψ.Unramified w := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnhds : ψ ⁻¹' {z : ℂ | (1 / 2 : ℝ) < z.re} ∈ 𝓝 (1 : Idele F) :=
    (hopen.preimage ψ.continuous).mem_nhds (by norm_num)
  obtain ⟨U, hU1, hUcof, hUsub⟩ := Idele.exists_pi hnhds
  rw [Place.eventually_iff_fin] at hUcof
  filter_upwards [hUcof] with w hw x hx
  exact no_small_subgroups_circle (ψ.norm_finComp w x) fun n => by
    rw [← map_pow]
    have hmem_pi : Idele.single (.fin w) (x ^ n) ∈ Idele.pi U := by
      intro u
      rcases eq_or_ne u (.fin w) with rfl | hne
      · rw [Idele.single_same, hw]
        exact (Place.fin w).subgroup.pow_mem hx n
      · rw [Idele.single_ne hne]
        exact mem_of_mem_nhds (hU1 u)
    exact le_of_lt (hUsub hmem_pi)

/-- Arithmetic-Frobenius Euler coefficient at `w`. -/
def euler (ψ : SphericalGrossenchar F) (w : FinPlace F) : ℂ :=
  if ψ.Unramified w then ψ.finComp w w.uniformizer else 0

@[simp] lemma euler_one (w : FinPlace F) : (1 : SphericalGrossenchar F).euler w = 1 := by
  simp [euler]

lemma norm_euler_le (ψ : SphericalGrossenchar F) (w : FinPlace F) : ‖ψ.euler w‖ ≤ 1 := by
  unfold euler
  split_ifs
  · exact (ψ.norm_finComp w w.uniformizer).le
  · simp

lemma unramified_finComp_eq {ψ : SphericalGrossenchar F} {w : FinPlace F}
    (h : ψ.Unramified w) (x : (Place.fin w).Completionˣ) :
    ψ.finComp w x = ψ.euler w ^ w.ord x := by
  have heul : ψ.euler w = ψ.finComp w w.uniformizer := ite_eq_left h
  rw [heul, ← map_zpow, ← div_eq_one_iff_eq (by
    apply norm_ne_zero_iff.mp; rw [ψ.norm_finComp]; exact one_ne_zero), ← map_div]
  apply h
  rw [← Idele.mem_subgroup_ord]
  change Multiplicative.toAdd (w.ordHom (x / w.uniformizer ^ w.ord x)) = 0
  rw [map_div, map_zpow, toAdd_div, toAdd_zpow]
  change w.ord x - _ • w.ord w.uniformizer = 0
  simp

/-- Inverse local Euler factor `1 - ψ(π_w) N(w)^{-u}`. -/
def eulerDen (ψ : SphericalGrossenchar F) (w : FinPlace F) (u : ℂ) : ℂ :=
  1 - ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u)

@[simp] lemma eulerDen_one (w : FinPlace F) (u : ℂ) :
    (1 : SphericalGrossenchar F).eulerDen w u = (1 : CFT.Hecke F).eulerDen w u := by
  simp [eulerDen, CFT.Hecke.eulerDen]

lemma analyticAt_eulerDen (ψ : SphericalGrossenchar F) (w : FinPlace F) (u : ℂ) :
    AnalyticAt ℂ (ψ.eulerDen w) u := by
  have h : (w.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop

private lemma one_lt_absNorm_finPlace (w : FinPlace F) : 1 < w.asIdeal.absNorm := by
  rw [w.absNorm_eq]
  exact one_lt_pow₀ w.resPrime.property.one_lt w.f_pos.ne'

lemma norm_euler_term_le (ψ : SphericalGrossenchar F) (w : FinPlace F) (u : ℂ) :
    ‖ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u)‖ ≤ (w.asIdeal.absNorm : ℝ) ^ (-u.re) := by
  have hq : 0 < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (one_lt_absNorm_finPlace w))
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hq.le _) (ψ.norm_euler_le w)

lemma eulerDen_ne_zero (ψ : SphericalGrossenchar F) (w : FinPlace F) {u : ℂ} (hu : u.re ≠ 0) :
    ψ.eulerDen w u ≠ 0 := by
  have hq1 : 1 < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast one_lt_absNorm_finPlace w
  by_cases h : ψ.Unramified w
  · intro heq
    have hnorm : ‖ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u)‖ = 1 := by
      rw [← sub_eq_zero.mp heq, norm_one]
    have heul1 : ‖ψ.euler w‖ = 1 := by
      rw [euler, ite_eq_left h]
      exact ψ.norm_finComp w w.uniformizer
    rw [norm_mul, heul1, one_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq1), Complex.neg_re] at hnorm
    have h0 : -u.re = 0 :=
      (Real.strictMono_rpow_of_base_gt_one hq1).injective (hnorm.trans (Real.rpow_zero _).symm)
    exact hu (neg_eq_zero.mp h0)
  · simp [eulerDen, euler, h]

lemma euler_hasProd_exists (ψ : SphericalGrossenchar F) {u : ℂ} (hu : 1 < u.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fun w : FinPlace F => (ψ.eulerDen w u)⁻¹) l := by
  let f (w : FinPlace F) := -(ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u))
  have hf : Summable (fun w => ‖f w‖) :=
    (FinPlace.summable_absNorm F hu).of_nonneg_of_le (fun _ => norm_nonneg _) fun w => by
      rw [norm_neg]
      exact ψ.norm_euler_term_le w u
  have hm := multipliable_one_add_of_summable hf
  have hn := tprod_one_add_ne_zero_of_summable
    (fun w => ψ.eulerDen_ne_zero w (by linarith : u.re ≠ 0)) hf
  refine ⟨_, inv_ne_zero hn, ?_⟩
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn

/-! ### Standard spherical test tensor and Tate local/global integrals -/

/-- Ramified unit-sphere test function at a finite place `w`. -/
def unitTestFin (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completion) : ℂ :=
  if ‖x‖ = 1 then (ψ.finComp w (Thesis.unitOf x))⁻¹ else 0

lemma unitTestFin_val (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completionˣ) :
    ψ.unitTestFin w x = if ‖x.val‖ = 1 then (ψ.finComp w x)⁻¹ else 0 := by
  simp [unitTestFin]

lemma test_unitTestFin (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    (Place.fin w).Test (ψ.unitTestFin w) := by
  have : IsUltrametricDist (Place.fin w).Completion :=
    (Place.fin w).isUltrametricDist (Place.not_isInf_fin w)
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin w).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (Thesis.continuousAt_unitOf hx0).eventually
          ((ψ.isLocallyConstant_finComp w).eventually_eq (Thesis.unitOf x))] with y hy hψ
      simp [unitTestFin, hx, show ‖y‖ = 1 by simpa using hy, hψ]
    · filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
        with y hy
      simp [unitTestFin, hx, hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (ite_eq_right (by simpa using hn))

/-- Standard spherical test tensor attached to `ψ`. -/
def standard (ψ : SphericalGrossenchar F) : Thesis.Tests F
  | .inf w => (1 : CFT.Hecke F).standard (.inf w)
  | .fin w => if ψ.Unramified w then (Place.fin w).basic else ψ.unitTestFin w

lemma test_standard (ψ : SphericalGrossenchar F) : Thesis.Test ψ.standard where
  each v := by
    cases v with
    | inf w => exact (1 : CFT.Hecke F).test_standard.each (.inf w)
    | fin w =>
      dsimp only [standard]
      split_ifs
      · exact Place.test_basic w
      · exact ψ.test_unitTestFin w
  basic := Place.eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w hw => by
    dsimp only [standard]; rw [ite_eq_left hw])

/-- Exact Fourier self-duality of the standard spherical Gaussian at every infinite place
(both real and complex). -/
lemma hat_standard_inf (ψ : SphericalGrossenchar F) (w : InfinitePlace F) :
    (Thesis.hat ψ.standard) (.inf w) = ψ.standard (.inf w) := by
  change (Place.inf w).fourier ((1 : CFT.Hecke F).standard (.inf w)) =
    (1 : CFT.Hecke F).standard (.inf w)
  rcases w.isReal_or_isComplex with hw | hw
  · rw [CFT.Hecke.standard_real _ hw, CFT.Hecke.parityBit_one,
      Place.Infinity.fourier_wave_small hw (.inl rfl)]
    funext x; simp
  · rw [CFT.Hecke.standard_complex _ hw,
      Place.Infinity.fourier_complex hw
        (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ))]
    funext x
    have hfg := fourier_gaussian_innerProductSpace (V := ℂ) (b := (2 * Real.pi : ℂ))
      (by simp [Real.pi_pos]) (conj (Place.Infinity.equivComplex hw (2 * x)))
    have hfun : (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) =
        (fun v : ℂ => Complex.exp (-(2 * (Real.pi : ℂ)) * (‖v‖ : ℂ) ^ 2)) := by
      funext z
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hfun, hfg]
    have hfin : (Module.finrank ℝ ℂ : ℂ) = 2 := by
      rw [Complex.finrank_real_complex]
      norm_num
    have hnorm : ‖conj (Place.Infinity.equivComplex hw (2 * x))‖ =
        2 * ‖Place.Infinity.equivComplex hw x‖ := by
      rw [Complex.norm_conj, map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
    rw [hfin, hnorm]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiv : (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = (1 / 2 : ℂ) := by field_simp
    have hpow : ((1 / 2 : ℂ)) ^ ((2 : ℂ) / 2) = (1 / 2 : ℂ) := by norm_num
    rw [hdiv, hpow]
    have hexp : -(Real.pi : ℂ) ^ 2 *
        ((2 * ‖Place.Infinity.equivComplex hw x‖ : ℝ) : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) =
        -(2 * (Real.pi : ℂ)) * (‖Place.Infinity.equivComplex hw x‖ : ℂ) ^ 2 := by
      push_cast; field_simp
    rw [hexp, Complex.ofReal_exp]
    have hexp_eq : -(2 * (Real.pi : ℂ)) * (‖Place.Infinity.equivComplex hw x‖ : ℂ) ^ 2 =
        (-(2 * Real.pi) * ‖Place.Infinity.equivComplex hw x‖ ^ 2 : ℝ) := by
      push_cast; ring
    rw [hexp_eq]
    ring

/-- Complex power twist `t ↦ ψ(t) |t|^u` on `Idele F`. -/
def zetaTwist (ψ : SphericalGrossenchar F) (u : ℂ) : Idele F →* ℂ where
  toFun t := ψ t * (Idele.moduleCharacter t : ℂ) ^ u
  map_one' := by simp
  map_mul' t₁ t₂ := by
    rw [map_mul, map_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Idele.moduleCharacter_pos _).le
        (Idele.moduleCharacter_pos _).le]
    ring

lemma zetaTwist_apply (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    ψ.zetaTwist u t = ψ t * (Idele.moduleCharacter t : ℂ) ^ u := rfl

@[simp] lemma zetaTwist_diag (ψ : SphericalGrossenchar F) (u : ℂ) (x : Fˣ) :
    ψ.zetaTwist u (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]

@[fun_prop]
lemma continuous_zetaTwist (ψ : SphericalGrossenchar F) (u : ℂ) :
    Continuous (ψ.zetaTwist u) :=
  ψ.continuous.mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t))

lemma norm_zetaTwist (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    ‖ψ.zetaTwist u t‖ = Idele.moduleCharacter t ^ u.re := by
  rw [zetaTwist_apply, norm_mul, ψ.norm_apply, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]

lemma zetaTwist_invert (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    (ψ⁻¹).zetaTwist (1 - u) t⁻¹ = (Idele.moduleCharacter t : ℂ)⁻¹ * ψ.zetaTwist u t := by
  have hmc : (Idele.moduleCharacter t : ℂ) ≠ 0 :=
    by exact_mod_cast (Idele.moduleCharacter_pos t).ne'
  rw [map_inv, zetaTwist_apply, zetaTwist_apply, inv_apply, mul_inv, inv_inv,
    Complex.cpow_sub _ _ hmc, Complex.cpow_one]
  field_simp

/-- Local twist at place `v`. -/
def localTwist (ψ : SphericalGrossenchar F) (v : Place F) (u : ℂ) : v.Completionˣ →* ℂ :=
  (ψ.zetaTwist u).comp (Idele.single v)

lemma localTwist_apply (ψ : SphericalGrossenchar F) (v : Place F) (u : ℂ)
    (x : v.Completionˣ) :
    ψ.localTwist v u x = ψ (Idele.single v x) * (v.moduleCharacter x : ℂ) ^ u := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]

lemma localTwist_inf_eq (ψ : SphericalGrossenchar F) (w : InfinitePlace F) (u : ℂ)
    (x : (Place.inf w).Completionˣ) :
    ψ.localTwist (.inf w) u x =
      (1 : CFT.Hecke F).localTwist (.inf w) (u + Complex.I * (ψ.archFreq w : ℂ)) x := by
  rw [localTwist_apply, ψ.apply_single_inf', CFT.Hecke.localTwist_apply,
    CFT.Hecke.component_one, CFT.Char.one_apply, IntermediateField.coe_one, one_mul,
    ← Complex.cpow_add _ _ (by exact_mod_cast ((Place.inf w).moduleCharacter_pos x).ne'),
    add_comm]

lemma norm_localTwist (ψ : SphericalGrossenchar F) (v : Place F) (u : ℂ)
    (x : v.Completionˣ) :
    ‖ψ.localTwist v u x‖ = v.moduleCharacter x ^ u.re := by
  rw [localTwist_apply, norm_mul, ψ.norm_apply, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]

lemma eventually_localTwist (ψ : SphericalGrossenchar F) :
    ∀ᶠ v : Place F in cofinite, ∀ x ∈ v.subgroup, ∀ u : ℂ, ψ.localTwist v u x = 1 :=
  Place.eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w hw x hx u => by
    rw [localTwist_apply, ← finComp_apply, hw x hx, one_mul,
      Place.moduleCharacter_def, (Place.mem_subgroup_fin w x).mp hx, one_pow,
      Complex.ofReal_one, Complex.one_cpow])

lemma finite_localTwist (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v u (t v)) :=
  show ∀ᶠ v in cofinite, ψ.localTwist v u (t v) = 1 by
    filter_upwards [ψ.eventually_localTwist, t.eventually_mem] with v hv hx
    exact hv _ hx _

lemma prod_localTwist (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    ψ.zetaTwist u t = ∏ᶠ v, ψ.localTwist v u (t v) := by
  have h : HasProd (fun v => ψ.localTwist v u (t v)) (ψ.zetaTwist u t) :=
    (Idele.hasProd_single t).map (ψ.zetaTwist u) (ψ.continuous_zetaTwist u)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (ψ.finite_localTwist u t))

/-- Local zeta integral of `f` against `ψ.localTwist v u`. -/
def localZeta (ψ : SphericalGrossenchar F) (v : Place F) (f : v.Completion → ℂ) (u : ℂ) : ℂ :=
  ∫ x : v.Completionˣ, f x * ψ.localTwist v u x ∂v.dmul

lemma localZeta_integrable (ψ : SphericalGrossenchar F) {v : Place F}
    {f : v.Completion → ℂ} (hf : v.Test f) {u : ℂ} (hu : 0 < u.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v u x) v.dmul := by
  have hc := hf.continuous
  have hct : Continuous (ψ.localTwist v u) :=
    (ψ.continuous_zetaTwist u).comp (Idele.continuous_single v)
  exact (hf.integrable_mul_power hu).mono' (by fun_prop)
    (Eventually.of_forall fun x => by rw [norm_mul, ψ.norm_localTwist])

/-- Shifted archimedean Gamma factor `γ_w(u + i κ_w)` of `ψ`. -/
def gammaFactor (ψ : SphericalGrossenchar F) (w : InfinitePlace F) (u : ℂ) : ℂ :=
  (1 : CFT.Hecke F).gammaFactor w (u + Complex.I * (ψ.archFreq w : ℂ))

lemma localZeta_standard_inf (ψ : SphericalGrossenchar F) (w : InfinitePlace F)
    {u : ℂ} (hu : 0 < u.re) :
    ψ.localZeta (.inf w) (ψ.standard (.inf w)) u = ψ.gammaFactor w u := by
  have hre : 0 < (u + Complex.I * (ψ.archFreq w : ℂ)).re := by
    simpa [Complex.mul_re] using hu
  have heq : ψ.localZeta (.inf w) (ψ.standard (.inf w)) u =
      (1 : CFT.Hecke F).localZeta (.inf w) ((1 : CFT.Hecke F).standard (.inf w))
        (u + Complex.I * (ψ.archFreq w : ℂ)) := by
    unfold localZeta CFT.Hecke.localZeta
    dsimp only [standard]
    congr 1; funext x; rw [ψ.localTwist_inf_eq]
  rw [heq]
  exact (1 : CFT.Hecke F).localZeta_standard_inf w hre

lemma gammaFactor_ne_zero (ψ : SphericalGrossenchar F) (w : InfinitePlace F)
    {u : ℂ} (hu : 0 < u.re) :
    ψ.gammaFactor w u ≠ 0 := by
  have hre : 0 < (u + Complex.I * (ψ.archFreq w : ℂ)).re := by
    simpa [Complex.mul_re] using hu
  exact (1 : CFT.Hecke F).gammaFactor_ne w hre

/-- Reciprocal archimedean product `∏_{w | ∞} γ_w(u + i κ_w)⁻¹` (entire on `ℂ`). -/
def invArch (ψ : SphericalGrossenchar F) (u : ℂ) : ℂ :=
  ∏ w : InfinitePlace F, (ψ.gammaFactor w u)⁻¹

lemma differentiable_invArch (ψ : SphericalGrossenchar F) :
    Differentiable ℂ ψ.invArch := by
  unfold invArch gammaFactor
  refine Differentiable.fun_finsetProd fun w _ => ?_
  exact ((1 : CFT.Hecke F).differentiable_gammaFactor_inv w).comp
    (differentiable_id.add_const _)

lemma analyticAt_invArch (ψ : SphericalGrossenchar F) (u : ℂ) :
    AnalyticAt ℂ ψ.invArch u :=
  ψ.differentiable_invArch.analyticAt u

lemma invArch_ne_zero (ψ : SphericalGrossenchar F) {u : ℂ} (hu : 0 < u.re) :
    ψ.invArch u ≠ 0 :=
  prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (ψ.gammaFactor_ne_zero w hu)

lemma localZeta_unitTestFin (ψ : SphericalGrossenchar F) (w : FinPlace F) (u : ℂ) :
    ψ.localZeta (.fin w) (ψ.unitTestFin w) u = 1 := by
  have e (x : (Place.fin w).Completionˣ) :
      ψ.unitTestFin w x * ψ.localTwist (.fin w) u x =
        ((Place.fin w).subgroup : Set _).indicator (fun _ => (1 : ℂ)) x := by
    rw [unitTestFin_val, localTwist_apply, ← finComp_apply, Place.moduleCharacter_def]
    have h0 : ψ.finComp w x ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [ψ.norm_finComp]; exact one_ne_zero)
    by_cases hx : ‖x.val‖ = 1
    · rw [ite_eq_left hx, indicator_of_mem ((Place.mem_subgroup_fin w x).mpr hx),
        hx, one_pow, Complex.ofReal_one, Complex.one_cpow, mul_one, inv_mul_cancel₀ h0]
    · rw [ite_eq_right hx, zero_mul,
        indicator_of_notMem (mt (Place.mem_subgroup_fin w x).mp hx)]
  simp_rw [localZeta, e]
  rw [integral_indicator (Place.fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, Place.dmul_units]
  simp

lemma localZeta_basic (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (hw : ψ.Unramified w) {u : ℂ} (hu : 0 < u.re) :
    ψ.localZeta (.fin w) (Place.fin w).basic u = (ψ.eulerDen w u)⁻¹ := by
  have hv := Place.test_basic w
  have hdil : ψ.localZeta (.fin w)
      (fun x => (Place.fin w).basic ((w.uniformizer⁻¹).val * x)) u =
      ψ.localTwist (.fin w) u w.uniformizer * ψ.localZeta (.fin w) (Place.fin w).basic u := by
    unfold localZeta
    rw [← integral_mul_left_eq_self _ w.uniformizer, ← integral_const_mul]
    congr 1; funext x
    dsimp only
    rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ w.uniformizer.ne_zero,
      map_mul, mul_left_comm]
  have hunif : ψ.localTwist (.fin w) u w.uniformizer =
      ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u) := by
    rw [localTwist_apply, ← finComp_apply, euler, ite_eq_left hw,
      Place.moduleCharacter_def, Place.deg_fin, w.norm_eq, w.ord_uniformizer,
      zpow_neg, zpow_one, inv_pow, w.step_pow_deg,
      Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
      Complex.arg_ofReal_of_nonneg (by positivity), ite_eq_right Real.pi_ne_zero.symm,
      Complex.ofReal_natCast, Complex.cpow_neg]
  have hsub : ψ.localZeta (.fin w)
      (fun x => (Place.fin w).basic x -
        (Place.fin w).basic ((w.uniformizer⁻¹).val * x)) u =
      ψ.localZeta (.fin w) (Place.fin w).basic u -
        ψ.localZeta (.fin w)
          (fun x => (Place.fin w).basic ((w.uniformizer⁻¹).val * x)) u := by
    simp only [localZeta, sub_mul]
    exact integral_sub (ψ.localZeta_integrable hv hu)
      (ψ.localZeta_integrable (hv.dilate w.uniformizer⁻¹) hu)
  have hdiff_unit : ψ.localZeta (.fin w)
      (fun x => (Place.fin w).basic x -
        (Place.fin w).basic ((w.uniformizer⁻¹).val * x)) u =
      ψ.localZeta (.fin w) (ψ.unitTestFin w) u := by
    unfold localZeta
    congr 1; funext x
    have e : ‖(w.uniformizer⁻¹).val * x.val‖ ≤ 1 ↔ ‖x.val‖ < 1 := by
      rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
        w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
        mul_lt_iff_lt_one_right w.step_pos]
    rw [unitTestFin_val]
    simp only [Place.basic, indicator, mem_ofPred, e]
    rcases lt_trichotomy ‖x.val‖ 1 with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h, hw x ((Place.mem_subgroup_fin w x).mpr h)]
    · simp [h.not_ge, h.not_gt, h.ne']
  rw [hdiff_unit, localZeta_unitTestFin, hdil, hunif] at hsub
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_sub, mul_one, mul_comm (ψ.localZeta (.fin w) (Place.fin w).basic u), ← hsub]

lemma localZeta_standard_fin (ψ : SphericalGrossenchar F) (w : FinPlace F)
    {u : ℂ} (hu : 0 < u.re) :
    ψ.localZeta (.fin w) (ψ.standard (.fin w)) u = (ψ.eulerDen w u)⁻¹ := by
  dsimp only [standard]
  split_ifs with hw
  · exact ψ.localZeta_basic w hw hu
  · simp [ψ.localZeta_unitTestFin, eulerDen, euler, hw]

lemma integral_norm_basic (ψ : SphericalGrossenchar F) (w : FinPlace F)
    {u : ℂ} (hu : 0 < u.re) :
    (∫ x : (Place.fin w).Completionˣ,
      ‖(Place.fin w).basic x * ψ.localTwist (.fin w) u x‖ ∂(Place.fin w).dmul) =
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-u.re))⁻¹ := by
  have heq : (fun x : (Place.fin w).Completionˣ =>
      ‖(Place.fin w).basic x * ψ.localTwist (.fin w) u x‖) =
      (fun x : (Place.fin w).Completionˣ =>
        ‖(Place.fin w).basic x * (1 : CFT.Hecke F).localTwist (.fin w) u x‖) := by
    funext x
    rw [norm_mul, norm_mul, ψ.norm_localTwist, CFT.Hecke.norm_localTwist]
  rw [heq]
  exact (1 : CFT.Hecke F).integral_norm_basic w hu

/-- Global unfolded zeta integral of any test tensor `f` on `1 < u.re`. -/
lemma unfolded_test (ψ : SphericalGrossenchar F) {f : Thesis.Tests F} (hf : Thesis.Test f)
    {u : ℂ} (hu : 1 < u.re) :
    Integrable (fun t => Thesis.thetaStar f t * ψ.zetaTwist u t) (Idele.classSlice F) ∧
    HasProd (fun v => ψ.localZeta v (f v) u)
      (∫ t, Thesis.thetaStar f t * ψ.zetaTwist u t ∂Idele.classSlice F) := by
  let g (v : Place F) (x : v.Completionˣ) := f v x * ψ.localTwist v u x
  have he : (fun t => Thesis.thetaStar f t * ψ.zetaTwist u t) =
      Idele.periodize (Thesis.tensorMul g) := by
    have eq (t) : Thesis.tensorMul g t =
        Thesis.tensor f (Idele.toAdele t) * ψ.zetaTwist u t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (Idele.toAdele t)) (ψ.finite_localTwist u t)
    funext t
    unfold Thesis.thetaStar Idele.periodize
    simp_rw [eq, map_mul (ψ.zetaTwist u), ψ.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place F in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu' x hx
    dsimp only [g]
    rw [hu' x hx u, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hu' := zero_lt_one.trans hu
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply Thesis.multipliable_of_bound _ hu
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hu']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast one_lt_absNorm_finPlace w
    exact ⟨one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hu')),
      sub_le_self _ (by positivity)⟩, le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (Idele.projective F).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hu') hc hm
  obtain ⟨hi', he', -⟩ := Idele.periodize_unfold (f := Thesis.tensorMul g) hi
  rw [he, he']
  exact ⟨hi', hp⟩

/-! ### Centered Tate difference integral, functional equation, and `L`-function -/

/-- Difference-operator denominator `(1 - ψ(a⁻¹)|a|^{-u})(1 - ψ(a⁻¹)|a|^{1-u})`. -/
def denom (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) : ℂ :=
  (1 - ψ.zetaTwist u a⁻¹) * (1 - ψ.zetaTwist (u - 1) a⁻¹)

lemma analyticAt_denom (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    AnalyticAt ℂ (ψ.denom a) u := by
  have hmc : (Idele.moduleCharacter a⁻¹ : ℂ) ≠ 0 :=
    by exact_mod_cast (Idele.moduleCharacter_pos a⁻¹).ne'
  unfold denom
  simp_rw [zetaTwist_apply, Complex.cpow_def_of_ne_zero hmc]
  fun_prop

lemma denom_dual (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    (ψ⁻¹).denom a⁻¹ (1 - u) = ψ.denom a u := by
  have hmc : (Idele.moduleCharacter a : ℂ) ≠ 0 :=
    by exact_mod_cast (Idele.moduleCharacter_pos a).ne'
  have hshift : ∀ (φ : SphericalGrossenchar F) (b : Idele F) (s : ℂ),
      1 - φ.zetaTwist (s - 1) b⁻¹ =
        1 - (Idele.moduleCharacter b : ℂ) * φ.zetaTwist s b⁻¹ := by
    intro φ b s
    have hb : (Idele.moduleCharacter b⁻¹ : ℂ) ≠ 0 :=
      by exact_mod_cast (Idele.moduleCharacter_pos b⁻¹).ne'
    rw [zetaTwist_apply, zetaTwist_apply, Complex.cpow_sub _ _ hb, Complex.cpow_one,
      map_inv Idele.moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
    ring
  rw [denom, denom, hshift, hshift]
  have hinv := ψ.zetaTwist_invert u a⁻¹
  rw [inv_inv] at hinv ⊢
  rw [hinv, map_inv Idele.moduleCharacter, Complex.ofReal_inv,
    inv_inv, inv_mul_cancel_left₀ hmc, mul_comm]

lemma denom_ne_of_re {ψ : SphericalGrossenchar F} {a : Idele F}
    (ha : Idele.moduleCharacter a ≠ 1) {u : ℂ} (hu0 : u.re ≠ 0) (hu1 : u.re ≠ 1) :
    ψ.denom a u ≠ 0 := by
  have hfac : ∀ s : ℂ, s.re ≠ 0 → 1 - ψ.zetaTwist s a⁻¹ ≠ 0 := by
    intro s hs he
    rw [map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    have hlog := congrArg (fun z => Real.log ‖z‖) he
    rw [ψ.norm_zetaTwist, Real.log_rpow (Idele.moduleCharacter_pos a),
      norm_one, Real.log_one] at hlog
    exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (Idele.moduleCharacter_pos a) ha) hlog
  exact mul_ne_zero (hfac u hu0) (hfac (u - 1) (by simp [sub_ne_zero.mpr hu1]))

lemma exists_denom_ne (ψ : SphericalGrossenchar F) (u : ℂ)
    (hu : ψ = 1 → u ≠ 0 ∧ u ≠ 1) :
    ∃ a : Idele F, Idele.moduleCharacter a ≠ 1 ∧ ψ.denom a u ≠ 0 := by
  have hex_delta : ∀ s : ℂ, (ψ = 1 → s ≠ 0) →
      ∃ a : Idele F, Idele.moduleCharacter a ≠ 1 ∧ 1 - ψ.zetaTwist s a⁻¹ ≠ 0 := by
    intro s hs
    by_contra! h
    have hd : ∀ a : Idele F, Idele.moduleCharacter a ≠ 1 → ψ.zetaTwist s a = 1 := by
      intro a ha
      have he := h a ha
      rwa [map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    have hall : ∀ a : Idele F, ψ.zetaTwist s a = 1 := by
      intro a
      by_cases ha : Idele.moduleCharacter a = 1
      · obtain ⟨b, hb⟩ := Thesis.Tate.exists_mc_ne F
        have e := hd (a * b) (by simpa [ha])
        simpa [hd b hb] using e
      · exact hd a ha
    have hw_zero : ∀ w : InfinitePlace F, s + Complex.I * (ψ.archFreq w : ℂ) = 0 := by
      intro w
      have hexp : (fun x : ℝ =>
          Complex.exp ((x : ℂ) * (s + Complex.I * (ψ.archFreq w : ℂ)))) = fun _ => 1 := by
        funext x
        obtain ⟨z, hz⟩ := posRealUnit_moduleCharacter w x
        have h1 := hall (Idele.single (.inf w) z)
        rw [zetaTwist_apply, ψ.apply_single_inf', Idele.moduleCharacter_single] at h1
        have hmc_ne : ((Place.inf w).moduleCharacter z : ℂ) ≠ 0 :=
          by rw [hz]; exact_mod_cast (Real.exp_pos x).ne'
        rw [← Complex.cpow_add _ _ hmc_ne, Complex.cpow_def_of_ne_zero hmc_ne,
          ← Complex.ofReal_log ((Place.inf w).moduleCharacter_pos z).le,
          hz, Real.log_exp, add_comm] at h1
        exact h1
      have hder := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const
        (s + Complex.I * (ψ.archFreq w : ℂ))).cexp)
      rw [hexp] at hder
      simpa using hder.unique (hasDerivAt_const _ _)
    have hsum_deg : (∑ w : InfinitePlace F, ((Place.inf w).deg : ℂ)) * s = 0 := by
      have h1 : ∑ w : InfinitePlace F,
          ((Place.inf w).deg : ℂ) * (s + Complex.I * (ψ.archFreq w : ℂ)) = 0 :=
        sum_eq_zero fun w _ => by rw [hw_zero w, mul_zero]
      have h2 : ∑ w : InfinitePlace F,
          ((Place.inf w).deg : ℂ) * (Complex.I * (ψ.archFreq w : ℂ)) = 0 := by
        have := congrArg (fun r : ℝ => Complex.I * (r : ℂ)) ψ.sum_deg_archFreq
        simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_sum,
          Complex.ofReal_mul, Complex.ofReal_natCast, mul_sum] at this
        refine (sum_congr rfl fun w _ => ?_).trans this
        ring
      simp only [mul_add, sum_add_distrib, h2, add_zero, ← sum_mul] at h1
      exact h1
    have hdeg_pos : 0 < ∑ w : InfinitePlace F, (Place.inf w).deg :=
      sum_pos (fun w _ => (Place.inf w).deg_pos) univ_nonempty
    have hdeg_ne : (∑ w : InfinitePlace F, ((Place.inf w).deg : ℂ)) ≠ 0 := by
      rw [← Nat.cast_sum]; exact_mod_cast hdeg_pos.ne'
    have hs0 : s = 0 := (mul_eq_zero.mp hsum_deg).resolve_left hdeg_ne
    subst hs0
    refine hs (ext fun a => ?_) rfl
    simpa [zetaTwist_apply] using hall a
  have hfac_ne : ∀ (a : Idele F) (s : ℂ),
      Idele.moduleCharacter a ≠ 1 → s.re ≠ 0 → 1 - ψ.zetaTwist s a⁻¹ ≠ 0 := by
    intro a s ha hs he
    rw [map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    have hlog := congrArg (fun z => Real.log ‖z‖) he
    rw [ψ.norm_zetaTwist, Real.log_rpow (Idele.moduleCharacter_pos a),
      norm_one, Real.log_one] at hlog
    exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (Idele.moduleCharacter_pos a) ha) hlog
  by_cases hre0 : u.re = 0
  · obtain ⟨a, ha, hsa⟩ := hex_delta u (fun h1 => (hu h1).1)
    exact ⟨a, ha, mul_ne_zero hsa (hfac_ne a (u - 1) ha (by simp [hre0]))⟩
  · obtain ⟨a, ha, hsa⟩ := hex_delta (u - 1) (fun h1 => sub_ne_zero.mpr (hu h1).2)
    exact ⟨a, ha, mul_ne_zero (hfac_ne a u ha hre0) hsa⟩

/-- Centered global Tate integral `∫_{classSlice F} centered(θ*_f, a)(t) ψ(t) |t|^u d^× t`. -/
def zetaCentered (f : Thesis.Tests F) (ψ : SphericalGrossenchar F)
    (a : Idele F) (u : ℂ) : ℂ :=
  ∫ t, Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t ∂Idele.classSlice F

lemma periodic_centered_twist (f : Thesis.Tests F) (ψ : SphericalGrossenchar F)
    (a : Idele F) (u : ℂ) :
    Idele.Periodic (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t) := by
  intro t x
  dsimp only [Thesis.Tate.centered, Thesis.Tate.diff]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
    Thesis.periodic_thetaStar f t x,
    Thesis.periodic_thetaStar f (a * t) x,
    Thesis.periodic_thetaStar f (a * a * t) x,
    map_mul (ψ.zetaTwist u), ψ.zetaTwist_diag, mul_one]

lemma integrable_zetaCentered {f : Thesis.Tests F} (hf : Thesis.Test f)
    (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    Integrable (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t)
      (Idele.classSlice F) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 |u.re|)
  have hr1 : 1 < r := (le_max_left ..).trans_lt hr
  have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right ..).trans_lt hr)
  have int_pos : ∀ (g : Thesis.Tests F), Thesis.Test g →
      ∀ (φ : SphericalGrossenchar F) (b : Idele F) {s : ℂ}, 1 < s.re →
        Integrable (fun t => Thesis.Tate.centered (Thesis.thetaStar g) b t * φ.zetaTwist s t)
          (Idele.classSlice F) := by
    intro g hg φ b s hs
    have hi0 := (φ.unfolded_test hg hs).1
    have hp0 : Idele.Periodic (fun t => Thesis.thetaStar g t * φ.zetaTwist s t) := by
      intro t x
      dsimp only
      rw [Thesis.periodic_thetaStar, map_mul, φ.zetaTwist_diag, mul_one]
    have hi1 : Integrable (fun t => Thesis.thetaStar g (b * t) * φ.zetaTwist s t)
        (Idele.classSlice F) := by
      have hsh := (hp0.shift b).1.mpr hi0
      have heq : (fun t => Thesis.thetaStar g (b * t) * φ.zetaTwist s t) =
          fun t => (φ.zetaTwist s b⁻¹) * (Thesis.thetaStar g (b * t) * φ.zetaTwist s (b * t)) := by
        funext t
        rw [map_mul (φ.zetaTwist s) b t, mul_left_comm (Thesis.thetaStar g (b * t)),
          ← mul_assoc (φ.zetaTwist s b⁻¹), ← map_mul (φ.zetaTwist s),
          inv_mul_cancel, map_one, one_mul]
      rw [heq]
      exact hsh.const_mul _
    have hi2 : Integrable (fun t => Thesis.thetaStar g (b * (b * t)) * φ.zetaTwist s t)
        (Idele.classSlice F) := by
      have hsh := (hp0.shift (b * b)).1.mpr hi0
      have heq : (fun t => Thesis.thetaStar g (b * (b * t)) * φ.zetaTwist s t) =
          fun t => (φ.zetaTwist s (b * b)⁻¹) *
            (Thesis.thetaStar g ((b * b) * t) * φ.zetaTwist s ((b * b) * t)) := by
        funext t
        rw [← mul_assoc b b t, map_mul (φ.zetaTwist s) (b * b) t,
          mul_left_comm (Thesis.thetaStar g (b * b * t)),
          ← mul_assoc (φ.zetaTwist s (b * b)⁻¹), ← map_mul (φ.zetaTwist s),
          inv_mul_cancel, map_one, one_mul]
      rw [heq]
      exact hsh.const_mul _
    have hexpand : (fun t => Thesis.Tate.centered (Thesis.thetaStar g) b t * φ.zetaTwist s t) =
        fun t => (Thesis.thetaStar g t * φ.zetaTwist s t -
          Thesis.thetaStar g (b * t) * φ.zetaTwist s t) -
          (Idele.moduleCharacter b : ℂ) *
            (Thesis.thetaStar g (b * t) * φ.zetaTwist s t -
              Thesis.thetaStar g (b * (b * t)) * φ.zetaTwist s t) := by
      funext t
      dsimp only [Thesis.Tate.centered, Thesis.Tate.diff]
      ring
    rw [hexpand]
    exact (hi0.sub hi1).sub ((hi1.sub hi2).const_mul _)
  have i₁ := int_pos f hf ψ a (s := (r : ℂ)) (by simpa using hr1)
  have hpair := (hf.thetaStar_pair).centered a
  have hcenter_twist : ∀ s : ℂ,
      (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist s t) =
      (fun t => Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) a⁻¹ t⁻¹ *
        (ψ⁻¹).zetaTwist (1 - s) t⁻¹) := by
    intro s; funext t
    have hp := hpair t
    simp only [add_zero] at hp
    rw [ψ.zetaTwist_invert s t, hp]
    ring
  have i₂ : Integrable
      (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist (-r : ℂ) t)
      (Idele.classSlice F) := by
    rw [hcenter_twist (-r : ℂ),
      (periodic_centered_twist (Thesis.hat f) (ψ⁻¹) a⁻¹ (1 - (-r : ℂ))).invert.1]
    exact int_pos (Thesis.hat f) hf.hat (ψ⁻¹) a⁻¹ (by simp; linarith)
  refine (i₁.norm.add i₂.norm).mono' ?_ (.of_forall fun t => ?_)
  · have he : (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t) =
        fun t => ((Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist (r : ℂ) t) *
          ψ.zetaTwist (r : ℂ) t⁻¹) * ψ.zetaTwist u t := by
      funext t
      rw [mul_assoc (Thesis.Tate.centered (Thesis.thetaStar f) a t),
        ← map_mul (ψ.zetaTwist (r : ℂ)), mul_inv_cancel, map_one, mul_one]
    rw [he]
    exact (i₁.1.mul ((ψ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
      (ψ.continuous_zetaTwist u).aestronglyMeasurable
  · simp only [Pi.add_apply, norm_mul, ψ.norm_zetaTwist, Complex.neg_re, Complex.ofReal_re,
      ← mul_add]
    have ht := Idele.moduleCharacter_pos t
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_total 1 (Idele.moduleCharacter t) with h | h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)

lemma analyticAt_zetaCentered {f : Thesis.Tests F} (hf : Thesis.Test f)
    (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    AnalyticAt ℂ (zetaCentered f ψ a) u := by
  unfold zetaCentered
  simp_rw [zetaTwist_apply, ← mul_assoc]
  refine Thesis.analyticAt_power_integral _ Idele.continuous_moduleCharacter.measurable
    Idele.moduleCharacter_pos (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ t)
    (fun s => ?_) u
  simp_rw [mul_assoc, ← zetaTwist_apply]
  exact integrable_zetaCentered hf ψ a s

lemma zetaCentered_fe {f : Thesis.Tests F} (hf : Thesis.Test f)
    (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    zetaCentered f ψ a u = zetaCentered (Thesis.hat f) (ψ⁻¹) a⁻¹ (1 - u) := by
  have hpair := (hf.thetaStar_pair).centered a
  have htwist :
      (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t) =
      (fun t => Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) a⁻¹ t⁻¹ *
        (ψ⁻¹).zetaTwist (1 - u) t⁻¹) := by
    funext t
    have hp := hpair t
    simp only [add_zero] at hp
    rw [ψ.zetaTwist_invert u t, hp]
    ring
  unfold zetaCentered
  rw [htwist]
  exact (periodic_centered_twist (Thesis.hat f) (ψ⁻¹) a⁻¹ (1 - u)).invert.2

lemma zetaCentered_eq_unfolded {f : Thesis.Tests F} (hf : Thesis.Test f)
    (ψ : SphericalGrossenchar F) (a : Idele F) {u : ℂ} (hu : 1 < u.re) :
    zetaCentered f ψ a u =
      ψ.denom a u * ∫ t, Thesis.thetaStar f t * ψ.zetaTwist u t ∂Idele.classSlice F := by
  have hi0 := (ψ.unfolded_test hf hu).1
  have hp0 : Idele.Periodic (fun t => Thesis.thetaStar f t * ψ.zetaTwist u t) := by
    intro t x
    dsimp only
    rw [Thesis.periodic_thetaStar, map_mul, ψ.zetaTwist_diag, mul_one]
  have hshift_eq : ∀ b : Idele F,
      Integrable (fun t => Thesis.thetaStar f (b * t) * ψ.zetaTwist u t) (Idele.classSlice F) ∧
      (∫ t, Thesis.thetaStar f (b * t) * ψ.zetaTwist u t ∂Idele.classSlice F) =
        ψ.zetaTwist u b⁻¹ * ∫ t, Thesis.thetaStar f t * ψ.zetaTwist u t ∂Idele.classSlice F := by
    intro b
    have hsh := hp0.shift b
    have heq : (fun t => Thesis.thetaStar f (b * t) * ψ.zetaTwist u t) =
        fun t => (ψ.zetaTwist u b⁻¹) * (Thesis.thetaStar f (b * t) * ψ.zetaTwist u (b * t)) := by
      funext t
      rw [map_mul (ψ.zetaTwist u) b t, mul_left_comm (Thesis.thetaStar f (b * t)),
        ← mul_assoc (ψ.zetaTwist u b⁻¹), ← map_mul (ψ.zetaTwist u),
        inv_mul_cancel, map_one, one_mul]
    rw [heq]
    exact ⟨(hsh.1.mpr hi0).const_mul _, (integral_const_mul _ _).trans (by rw [hsh.2])⟩
  obtain ⟨hi1, he1⟩ := hshift_eq a
  obtain ⟨hi2, he2⟩ := hshift_eq (a * a)
  let g0 : Idele F → ℂ := fun t => Thesis.thetaStar f t * ψ.zetaTwist u t
  let g1 : Idele F → ℂ := fun t => Thesis.thetaStar f (a * t) * ψ.zetaTwist u t
  let g2 : Idele F → ℂ := fun t => Thesis.thetaStar f ((a * a) * t) * ψ.zetaTwist u t
  have hi01 : Integrable (fun t => g0 t - g1 t) (Idele.classSlice F) := hi0.sub hi1
  have hi12 : Integrable (fun t => g1 t - g2 t) (Idele.classSlice F) := hi1.sub hi2
  have hexpand : (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t) =
      fun t => (g0 t - g1 t) - (Idele.moduleCharacter a : ℂ) * (g1 t - g2 t) := by
    funext t
    dsimp only [Thesis.Tate.centered, Thesis.Tate.diff, g0, g1, g2]
    rw [mul_assoc a a t]
    ring
  unfold zetaCentered
  rw [hexpand, integral_sub hi01 (hi12.const_mul _),
    integral_const_mul, integral_sub hi0 hi1, integral_sub hi1 hi2, he1, he2]
  have hmc : (Idele.moduleCharacter a⁻¹ : ℂ) ≠ 0 :=
    by exact_mod_cast (Idele.moduleCharacter_pos a⁻¹).ne'
  have hshift_u1 : 1 - ψ.zetaTwist (u - 1) a⁻¹ =
      1 - (Idele.moduleCharacter a : ℂ) * ψ.zetaTwist u a⁻¹ := by
    rw [zetaTwist_apply, zetaTwist_apply, Complex.cpow_sub _ _ hmc, Complex.cpow_one,
      map_inv Idele.moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
    ring
  rw [denom, hshift_u1, mul_inv, map_mul (ψ.zetaTwist u)]
  ring

/-- Raw meromorphic zeta quotient `zetaCentered(ψ.standard, ψ, a) / denom(ψ, a)`. -/
def rawZ (ψ : SphericalGrossenchar F) (a : Idele F) : ℂ → ℂ :=
  fun u => zetaCentered ψ.standard ψ a u / ψ.denom a u

/-- Completed meromorphic zeta function `Z(ψ)` in normal form on `ℂ`. -/
def completedZ (ψ : SphericalGrossenchar F) : ℂ → ℂ :=
  toMeromorphicNFOn (ψ.rawZ (Thesis.Tate.exists_mc_ne F).choose) univ

lemma completedZ_nf (ψ : SphericalGrossenchar F) : MeromorphicNFOn ψ.completedZ univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

lemma rawZ_mero (ψ : SphericalGrossenchar F) (a : Idele F) : MeromorphicOn (ψ.rawZ a) univ :=
  fun u _ => (analyticAt_zetaCentered ψ.test_standard ψ a u).meromorphicAt.div
    (ψ.analyticAt_denom a u).meromorphicAt

lemma rawZ_eq_unfolded (ψ : SphericalGrossenchar F) {a : Idele F}
    (ha : Idele.moduleCharacter a ≠ 1) {u : ℂ} (hu : 1 < u.re) :
    ψ.rawZ a u =
      ∫ t, Thesis.thetaStar ψ.standard t * ψ.zetaTwist u t ∂Idele.classSlice F := by
  rw [rawZ, zetaCentered_eq_unfolded ψ.test_standard ψ a hu,
    mul_div_cancel_left₀ _ (denom_ne_of_re ha (by linarith) (by linarith))]

lemma completedZ_eq_rawZ (ψ : SphericalGrossenchar F) {a : Idele F}
    (ha : Idele.moduleCharacter a ≠ 1) (u : ℂ) :
    ψ.completedZ =ᶠ[𝓝[≠] u] ψ.rawZ a := by
  let b := (Thesis.Tate.exists_mc_ne F).choose
  have hb : Idele.moduleCharacter b ≠ 1 := (Thesis.Tate.exists_mc_ne F).choose_spec
  refine ((ψ.rawZ_mero b).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ u)).trans
    (Thesis.mero_eq (x := 2) (ψ.rawZ_mero b) (ψ.rawZ_mero a) ?_ u)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num)))] with s hs
  exact (ψ.rawZ_eq_unfolded hb hs).trans (ψ.rawZ_eq_unfolded ha hs).symm

lemma completedZ_analyticAt (ψ : SphericalGrossenchar F) (u : ℂ)
    (hu : ψ = 1 → u ≠ 0 ∧ u ≠ 1) :
    AnalyticAt ℂ ψ.completedZ u := by
  obtain ⟨a, ha, hn⟩ := ψ.exists_denom_ne u hu
  exact Thesis.mero_analytic (ψ.completedZ_nf (mem_univ u))
    ((analyticAt_zetaCentered ψ.test_standard ψ a u).div (ψ.analyticAt_denom a u) hn)
    (ψ.completedZ_eq_rawZ ha u)

/-- Meromorphic `L`-function `L(ψ, u)` in normal form on `ℂ`. -/
def L (ψ : SphericalGrossenchar F) : ℂ → ℂ :=
  toMeromorphicNFOn (fun u => ψ.invArch u * ψ.completedZ u) univ

lemma L_meromorphicNFOn (ψ : SphericalGrossenchar F) : MeromorphicNFOn ψ.L univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

lemma L_eq_nhdsNE (ψ : SphericalGrossenchar F) (u : ℂ) :
    ψ.L =ᶠ[𝓝[≠] u] fun s => ψ.invArch s * ψ.completedZ s :=
  (MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (fun s _ => (ψ.analyticAt_invArch s).meromorphicAt.mul
      (ψ.completedZ_nf (mem_univ s)).meromorphicAt) (mem_univ u))

lemma L_hasProd (ψ : SphericalGrossenchar F) {u : ℂ} (hu : 1 < u.re) :
    HasProd (fun w : FinPlace F => (ψ.eulerDen w u)⁻¹) (ψ.L u) := by
  obtain ⟨l, _, hl⟩ := ψ.euler_hasProd_exists hu
  obtain ⟨a, ha⟩ := Thesis.Tate.exists_mc_ne F
  have hu0 : 0 < u.re := zero_lt_one.trans hu
  have hZ_eq : ψ.completedZ u =
      ∫ t, Thesis.thetaStar ψ.standard t * ψ.zetaTwist u t ∂Idele.classSlice F := by
    have hn : MeromorphicNFAt (ψ.rawZ a) u :=
      ((analyticAt_zetaCentered ψ.test_standard ψ a u).div (ψ.analyticAt_denom a u)
        (denom_ne_of_re ha (by linarith) (by linarith))).meromorphicNFAt
    exact (Thesis.mero_eval (ψ.completedZ_nf (mem_univ u)) hn
      (ψ.completedZ_eq_rawZ ha u)).trans (ψ.rawZ_eq_unfolded ha hu)
  have hprod_Z : HasProd (fun v : Place F => ψ.localZeta v (ψ.standard v) u) (ψ.completedZ u) := by
    rw [hZ_eq]
    exact (ψ.unfolded_test ψ.test_standard hu).2
  have hprod_fin : HasProd (fun w : FinPlace F => ψ.localZeta (.fin w) (ψ.standard (.fin w)) u) l := by
    simpa only [ψ.localZeta_standard_fin _ hu0] using hl
  have hZ_val : ψ.completedZ u =
      (∏ w : InfinitePlace F, ψ.gammaFactor w u) * l := by
    simpa only [ψ.localZeta_standard_inf _ hu0] using
      hprod_Z.unique (Thesis.hasProd_places _ hprod_fin)
  have hL_eval : ψ.L u = ψ.invArch u * ψ.completedZ u :=
    Thesis.mero_eval (ψ.L_meromorphicNFOn (mem_univ u))
      ((meromorphicNFAt_mul_iff_right (ψ.analyticAt_invArch u) (ψ.invArch_ne_zero hu0)).mpr
        (ψ.completedZ_nf (mem_univ u))) (ψ.L_eq_nhdsNE u)
  have hl_eq : ψ.L u = l := by
    rw [hL_eval, hZ_val, ← mul_assoc, invArch, ← prod_mul_distrib]
    have h1 : ∏ w : InfinitePlace F, (ψ.gammaFactor w u)⁻¹ * ψ.gammaFactor w u = 1 :=
      prod_eq_one fun w _ => inv_mul_cancel₀ (ψ.gammaFactor_ne_zero w hu0)
    rw [h1, one_mul]
  rwa [hl_eq]

/-- For the trivial character `ψ = 1`, `ψ.L` agrees identically on `ℂ` with `(1 : CFT.Hecke F).L ∅`. -/
lemma L_one_eq : (1 : SphericalGrossenchar F).L = (1 : CFT.Hecke F).L ∅ := by
  have hIsL : (1 : CFT.Hecke F).IsL ∅ (1 : SphericalGrossenchar F).L := by
    refine ⟨(1 : SphericalGrossenchar F).L_meromorphicNFOn, fun u hu => ?_⟩
    simpa only [Finset.notMem_empty, ↓reduceIte, eulerDen_one] using
      (1 : SphericalGrossenchar F).L_hasProd hu
  exact hIsL.canonical.symm

/-- Every nontrivial normalized spherical Grossencharacter `ψ ≠ 1` has an entire `L`-function on
all of `ℂ`, while `ψ = 1` is analytic away from `u = 1`. -/
lemma L_analyticAt (ψ : SphericalGrossenchar F) (u : ℂ) (hu : ψ = 1 → u ≠ 1) :
    AnalyticAt ℂ ψ.L u := by
  by_cases h1 : ψ = 1
  · subst h1
    rw [L_one_eq]
    exact (1 : CFT.Hecke F).L_analytic_proof ∅ u (fun _ => hu rfl)
  · have hZ := ψ.completedZ_analyticAt u (fun h => (h1 h).elim)
    exact Thesis.mero_analytic (ψ.L_meromorphicNFOn (mem_univ u))
      ((ψ.analyticAt_invArch u).mul hZ) (ψ.L_eq_nhdsNE u)

lemma differentiable_L_of_ne_one {ψ : SphericalGrossenchar F} (hψ : ψ ≠ 1) :
    Differentiable ℂ ψ.L :=
  fun u => (ψ.L_analyticAt u (fun h => (hψ h).elim)).differentiableAt

lemma L_eq_zetaCentered_of_ne_one {ψ : SphericalGrossenchar F} (hψ : ψ ≠ 1)
    {a : Idele F} (ha : Idele.moduleCharacter a ≠ 1)
    {u : ℂ} (hd : ψ.denom a u ≠ 0) :
    ψ.L u = ψ.invArch u * (zetaCentered ψ.standard ψ a u / ψ.denom a u) := by
  have hraw : AnalyticAt ℂ (ψ.rawZ a) u :=
    (analyticAt_zetaCentered ψ.test_standard ψ a u).div (ψ.analyticAt_denom a u) hd
  have hZ : ψ.completedZ u = ψ.rawZ a u :=
    Thesis.mero_eval (ψ.completedZ_nf (mem_univ u)) hraw.meromorphicNFAt
      (ψ.completedZ_eq_rawZ ha u)
  have hL : ψ.L u = ψ.invArch u * ψ.completedZ u :=
    Thesis.mero_eval (ψ.L_meromorphicNFOn (mem_univ u))
      (((ψ.analyticAt_invArch u).mul (ψ.completedZ_analyticAt u (fun h => (hψ h).elim))).meromorphicNFAt)
      (ψ.L_eq_nhdsNE u)
  rw [hL, hZ, rawZ]

lemma L_eq_zetaCentered {ψ : SphericalGrossenchar F}
    {a : Idele F} (ha : Idele.moduleCharacter a ≠ 1)
    {u : ℂ} (hu : ψ = 1 → u ≠ 0 ∧ u ≠ 1) (hd : ψ.denom a u ≠ 0) :
    ψ.L u = ψ.invArch u * (zetaCentered ψ.standard ψ a u / ψ.denom a u) := by
  have hraw : AnalyticAt ℂ (ψ.rawZ a) u :=
    (analyticAt_zetaCentered ψ.test_standard ψ a u).div (ψ.analyticAt_denom a u) hd
  have hZ : ψ.completedZ u = ψ.rawZ a u :=
    Thesis.mero_eval (ψ.completedZ_nf (mem_univ u)) hraw.meromorphicNFAt
      (ψ.completedZ_eq_rawZ ha u)
  have hL : ψ.L u = ψ.invArch u * ψ.completedZ u :=
    Thesis.mero_eval (ψ.L_meromorphicNFOn (mem_univ u))
      (((ψ.analyticAt_invArch u).mul (ψ.completedZ_analyticAt u hu)).meromorphicNFAt)
      (ψ.L_eq_nhdsNE u)
  rw [hL, hZ, rawZ]

/-! ### Pole-removed trivial `L`-function, positive residue, and right-half-plane bounds -/

/-- Entire pole-removed continuation `(u - 1) * L(1, u)` in normal form on `ℂ`. -/
def poleRemovedL1 (F : Type*) [Field F] [NumberField F] : ℂ → ℂ :=
  toMeromorphicNFOn (fun u : ℂ => (u - 1) * (1 : SphericalGrossenchar F).L u) univ

lemma poleRemovedL1_meromorphicNFOn : MeromorphicNFOn (poleRemovedL1 F) univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

private lemma rawPoleRemovedL1_meromorphicOn :
    MeromorphicOn (fun u : ℂ => (u - 1) * (1 : SphericalGrossenchar F).L u) univ :=
  fun u _ => ((analyticAt_id.sub analyticAt_const).meromorphicAt).mul
    (((1 : SphericalGrossenchar F).L_meromorphicNFOn (mem_univ u)).meromorphicAt)

private lemma meromorphicOrderAt_L_one :
    meromorphicOrderAt ((1 : SphericalGrossenchar F).L) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  rw [L_one_eq, CFT.Hecke.L_order_proof (1 : CFT.Hecke F) ∅, ite_eq_left rfl]

private lemma meromorphicOrderAt_poleRemovedL1_one :
    meromorphicOrderAt (poleRemovedL1 F) 1 = 0 := by
  have ha : AnalyticAt ℂ (fun u : ℂ => u - 1) 1 := analyticAt_id.sub analyticAt_const
  have hmL : MeromorphicAt ((1 : SphericalGrossenchar F).L) 1 :=
    ((1 : SphericalGrossenchar F).L_meromorphicNFOn (mem_univ 1)).meromorphicAt
  rw [poleRemovedL1, meromorphicOrderAt_toMeromorphicNFOn rawPoleRemovedL1_meromorphicOn (mem_univ 1),
    show (fun u : ℂ => (u - 1) * (1 : SphericalGrossenchar F).L u) =
      (fun u : ℂ => u - 1) * (1 : SphericalGrossenchar F).L from rfl,
    meromorphicOrderAt_mul ha.meromorphicAt hmL,
    meromorphicOrderAt_id_sub_const, meromorphicOrderAt_L_one]
  norm_num

lemma differentiable_poleRemovedL1 : Differentiable ℂ (poleRemovedL1 F) := by
  intro u
  refine ((poleRemovedL1_meromorphicNFOn (F := F) (mem_univ u)).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
  by_cases hu : u = 1
  · rw [hu, meromorphicOrderAt_poleRemovedL1_one]
  · rw [poleRemovedL1, meromorphicOrderAt_toMeromorphicNFOn rawPoleRemovedL1_meromorphicOn (mem_univ u)]
    have ha : AnalyticAt ℂ (fun s : ℂ => (s - 1) * (1 : SphericalGrossenchar F).L s) u :=
      (analyticAt_id.sub analyticAt_const).mul ((1 : SphericalGrossenchar F).L_analyticAt u (fun _ => hu))
    exact ha.meromorphicOrderAt_nonneg

lemma poleRemovedL1_one_ne_zero : poleRemovedL1 F 1 ≠ 0 :=
  (poleRemovedL1_meromorphicNFOn (F := F) (mem_univ 1)).meromorphicOrderAt_eq_zero_iff.mp
    meromorphicOrderAt_poleRemovedL1_one

lemma poleRemovedL1_eq_of_ne_one {u : ℂ} (hu : u ≠ 1) :
    poleRemovedL1 F u = (u - 1) * (1 : SphericalGrossenchar F).L u := by
  have ha : AnalyticAt ℂ (fun s : ℂ => (s - 1) * (1 : SphericalGrossenchar F).L s) u :=
    (analyticAt_id.sub analyticAt_const).mul ((1 : SphericalGrossenchar F).L_analyticAt u (fun _ => hu))
  rw [poleRemovedL1, toMeromorphicNFOn_eq_toMeromorphicNFAt rawPoleRemovedL1_meromorphicOn (mem_univ u),
    toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]

lemma L_one_real_pos {x : ℝ} (hx : 1 < x) :
    ((1 : SphericalGrossenchar F).L (x : ℂ)).im = 0 ∧
      0 < ((1 : SphericalGrossenchar F).L (x : ℂ)).re := by
  have hre : 1 < (x : ℂ).re := by simpa using hx
  have hp := (1 : SphericalGrossenchar F).L_hasProd hre
  have hfac : ∀ w : FinPlace F,
      ((1 : SphericalGrossenchar F).eulerDen w (x : ℂ))⁻¹ =
        (((1 - (w.asIdeal.absNorm : ℝ) ^ (-x))⁻¹ : ℝ) : ℂ) := by
    intro w
    have hq : 0 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (one_lt_absNorm_finPlace w))
    rw [eulerDen, euler_one, one_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow hq.le, Complex.ofReal_natCast, Complex.ofReal_neg]
  have hfac_pos : ∀ w : FinPlace F, 0 < (1 - (w.asIdeal.absNorm : ℝ) ^ (-x))⁻¹ := by
    intro w
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by exact_mod_cast one_lt_absNorm_finPlace w
    exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)))
  have him_zero : ∀ S : Finset (FinPlace F),
      (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w (x : ℂ))⁻¹).im = 0 := by
    intro S
    simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_im]
  have hre_nonneg : ∀ S : Finset (FinPlace F),
      0 ≤ (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w (x : ℂ))⁻¹).re := by
    intro S
    simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
    exact prod_nonneg fun w _ => (hfac_pos w).le
  have him : ((1 : SphericalGrossenchar F).L (x : ℂ)).im = 0 := by
    have ht : Tendsto (fun S : Finset (FinPlace F) =>
        (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w (x : ℂ))⁻¹).im) atTop
        (𝓝 (((1 : SphericalGrossenchar F).L (x : ℂ)).im)) :=
      (Complex.continuous_im.tendsto _).comp hp
    simp_rw [him_zero] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds)
  have hre_ge : 0 ≤ ((1 : SphericalGrossenchar F).L (x : ℂ)).re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hp) (Eventually.of_forall hre_nonneg)
  have hne : (1 : SphericalGrossenchar F).L (x : ℂ) ≠ 0 := by
    rw [L_one_eq]
    exact CFT.Hecke.L_ne_proof (1 : CFT.Hecke F) ∅ (x : ℂ) hre
  refine ⟨him, lt_of_le_of_ne hre_ge fun h0 => hne ?_⟩
  exact Complex.ext h0.symm him

/-- Positive real residue `Res_{u = 1} L(1_F, u) > 0` of the spherical trivial character on `F`. -/
def residueL1 (F : Type*) [Field F] [NumberField F] : ℝ :=
  (poleRemovedL1 F 1).re

lemma poleRemovedL1_one : poleRemovedL1 F 1 = (residueL1 F : ℂ) := by
  let xn : ℕ → ℝ := fun n => 1 + ((n : ℝ) + 1)⁻¹
  have hxn_gt : ∀ n : ℕ, 1 < xn n := fun n => by
    dsimp [xn]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hxn_tendsto : Tendsto (fun n : ℕ => (xn n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto xn atTop (𝓝 (1 : ℝ)) := by
      simpa [xn] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
  have hval_tendsto : Tendsto (fun n : ℕ => poleRemovedL1 F (xn n : ℂ)) atTop
      (𝓝 (poleRemovedL1 F 1)) :=
    ((differentiable_poleRemovedL1 (F := F)).continuous.tendsto 1).comp hxn_tendsto
  have him_n : ∀ n : ℕ, (poleRemovedL1 F (xn n : ℂ)).im = 0 := by
    intro n
    have hne : (xn n : ℂ) ≠ 1 := by exact_mod_cast (hxn_gt n).ne'
    rw [poleRemovedL1_eq_of_ne_one hne]
    have hL := L_one_real_pos (F := F) (hxn_gt n)
    have hsub : ((xn n : ℂ) - 1).im = 0 := by simp
    rw [Complex.mul_im, hL.1, hsub, mul_zero, zero_mul, add_zero]
  have him1 : (poleRemovedL1 F 1).im = 0 := by
    have ht : Tendsto (fun n : ℕ => (poleRemovedL1 F (xn n : ℂ)).im) atTop
        (𝓝 (poleRemovedL1 F 1).im) :=
      (Complex.continuous_im.tendsto _).comp hval_tendsto
    simp_rw [him_n] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact Complex.ext rfl him1

lemma residueL1_pos : 0 < residueL1 F := by
  let xn : ℕ → ℝ := fun n => 1 + ((n : ℝ) + 1)⁻¹
  have hxn_gt : ∀ n : ℕ, 1 < xn n := fun n => by
    dsimp [xn]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hxn_tendsto : Tendsto (fun n : ℕ => (xn n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto xn atTop (𝓝 (1 : ℝ)) := by
      simpa [xn] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
  have hval_tendsto : Tendsto (fun n : ℕ => (poleRemovedL1 F (xn n : ℂ)).re) atTop
      (𝓝 (residueL1 F)) :=
    (Complex.continuous_re.tendsto _).comp
      (((differentiable_poleRemovedL1 (F := F)).continuous.tendsto 1).comp hxn_tendsto)
  have hre_nonneg : ∀ n : ℕ, 0 ≤ (poleRemovedL1 F (xn n : ℂ)).re := by
    intro n
    have hne : (xn n : ℂ) ≠ 1 := by exact_mod_cast (hxn_gt n).ne'
    rw [poleRemovedL1_eq_of_ne_one hne]
    have hL := L_one_real_pos (F := F) (hxn_gt n)
    rw [Complex.mul_re, hL.1, mul_zero, sub_zero]
    have hsub : 0 < ((xn n : ℂ) - 1).re := by
      simpa using sub_pos.mpr (hxn_gt n)
    exact mul_nonneg hsub.le hL.2.le
  have hge : 0 ≤ residueL1 F := ge_of_tendsto hval_tendsto (Eventually.of_forall hre_nonneg)
  refine lt_of_le_of_ne hge fun h0 => poleRemovedL1_one_ne_zero (F := F) ?_
  rw [poleRemovedL1_one, ← h0, Complex.ofReal_zero]

/-- Uniform Euler-product bound on `Re(u) ≥ σ > 1`: `‖ψ.L u‖ ≤ L(1_F, σ).re` for all `ψ`. -/
lemma norm_L_le_of_re_ge (ψ : SphericalGrossenchar F) {σ : ℝ} (hσ : 1 < σ)
    {u : ℂ} (hu : σ ≤ u.re) :
    ‖ψ.L u‖ ≤ ((1 : SphericalGrossenchar F).L (σ : ℂ)).re := by
  have hu1 : 1 < u.re := lt_of_lt_of_le hσ hu
  have hp_ψ := (continuous_norm.tendsto _).comp (ψ.L_hasProd hu1)
  have hp_1 := (Complex.continuous_re.tendsto _).comp
    ((1 : SphericalGrossenchar F).L_hasProd (by simpa using hσ : 1 < (σ : ℂ).re))
  refine le_of_tendsto_of_tendsto hp_ψ hp_1 (Eventually.of_forall fun S => ?_)
  dsimp only [Function.comp_def]
  have h1_prod : (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w (σ : ℂ))⁻¹).re =
      ∏ w ∈ S, (1 - (w.asIdeal.absNorm : ℝ) ^ (-σ))⁻¹ := by
    have hfac : ∀ w : FinPlace F,
        ((1 : SphericalGrossenchar F).eulerDen w (σ : ℂ))⁻¹ =
          (((1 - (w.asIdeal.absNorm : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
      intro w
      have hq : 0 < (w.asIdeal.absNorm : ℝ) := by
        exact_mod_cast (zero_lt_one.trans (one_lt_absNorm_finPlace w))
      rw [eulerDen, euler_one, one_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_cpow hq.le, Complex.ofReal_natCast, Complex.ofReal_neg]
    simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [h1_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
  rw [norm_inv]
  have hq1 : 1 < (w.asIdeal.absNorm : ℝ) := by exact_mod_cast one_lt_absNorm_finPlace w
  have hpow_le : (w.asIdeal.absNorm : ℝ) ^ (-u.re) ≤ (w.asIdeal.absNorm : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le (neg_le_neg hu)
  have hpow_lt : (w.asIdeal.absNorm : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have hpos : 0 < 1 - (w.asIdeal.absNorm : ℝ) ^ (-σ) := sub_pos.mpr hpow_lt
  refine inv_anti₀ hpos ?_
  have htri : 1 - ‖ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u)‖ ≤ ‖ψ.eulerDen w u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u))
    simpa [eulerDen] using this
  linarith [ψ.norm_euler_term_le w u]

/-! ### Zero-Stirling left-boundary and vertical-strip Phragmén–Lindelöf convexity bounds -/

private lemma finite_standard_fin_of_ker_ge
    {H₀ : Subgroup (Idele F)}
    (hOpen : ∀ w : FinPlace F,
      IsOpen ((H₀.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)))
    (w : FinPlace F) :
    {g : (Place.fin w).Completion → ℂ |
      ∃ ψ : SphericalGrossenchar F, H₀ ≤ ψ.toHom.ker ∧ ψ.standard (.fin w) = g}.Finite := by
  let Kw : Subgroup (Place.fin w).Completionˣ := (Place.fin w).subgroup
  have hKw_comp : IsCompact (Kw : Set (Place.fin w).Completionˣ) :=
    (Place.fin w).isCompact_subgroup (Place.not_isInf_fin w)
  have : CompactSpace Kw := isCompact_iff_compactSpace.mp hKw_comp
  let Nw : Subgroup Kw := (H₀.comap (Idele.single (.fin w))).subgroupOf Kw
  have hNw_open : IsOpen (Nw : Set Kw) := (hOpen w).preimage continuous_subtype_val
  have hdisc : DiscreteTopology (Kw ⧸ Nw) :=
    discreteTopology_iff_isOpen_singleton.mpr fun q => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change IsOpen (QuotientGroup.mk ⁻¹' {(QuotientGroup.mk x : Kw ⧸ Nw)})
      have heq : QuotientGroup.mk ⁻¹' {(QuotientGroup.mk x : Kw ⧸ Nw)} =
          (fun y : Kw => x⁻¹ * y) ⁻¹' (Nw : Set Kw) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, SetLike.mem_coe]
        exact ⟨fun h => by simpa using Nw.inv_mem h, fun h => by simpa using Nw.inv_mem h⟩
      rw [heq]
      exact hNw_open.preimage (continuous_const.mul continuous_id)
  have : CompactSpace (Kw ⧸ Nw) := Quotient.compactSpace
  have hfinQ : Finite (Kw ⧸ Nw) := @finite_of_compact_of_discrete _ _ ‹CompactSpace _› hdisc
  let _ : Fintype (Kw ⧸ Nw) := Fintype.ofFinite (Kw ⧸ Nw)
  let m : ℕ := Fintype.card (Kw ⧸ Nw)
  have hm : 0 < m := Fintype.card_pos
  have hroots : {z : ℂ | z ^ m = 1}.Finite := by
    have hpoly_ne : (Polynomial.X ^ m - 1 : Polynomial ℂ) ≠ 0 := by
      simpa using Polynomial.X_pow_sub_C_ne_zero hm (1 : ℂ)
    refine (Finset.finite_toSet ((Polynomial.X ^ m - 1 : Polynomial ℂ).roots.toFinset)).subset ?_
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr hz
  have hmaps : {f : (Kw ⧸ Nw) → ℂ | ∀ q : Kw ⧸ Nw, f q ∈ {z : ℂ | z ^ m = 1}}.Finite :=
    Set.Finite.pi' fun _ => hroots
  let mkStd : ((Kw ⧸ Nw) → ℂ) → ((Place.fin w).Completion → ℂ) := fun φ =>
    if (∀ q : Kw ⧸ Nw, φ q = 1) then (Place.fin w).basic
    else fun y =>
      if hy : ‖y‖ = 1 then
        (φ (QuotientGroup.mk ⟨Thesis.unitOf y,
          (Place.mem_subgroup_fin w _).mpr (by
            have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
            simpa [Thesis.unitOf, hy0] using hy)⟩))⁻¹
      else 0
  refine (hmaps.image mkStd).subset ?_
  rintro _ ⟨ψ, hker, rfl⟩
  let φ : (Kw ⧸ Nw) →* ℂ :=
    QuotientGroup.lift Nw ((ψ.finComp w).comp Kw.subtype) fun k hk => hker hk
  refine ⟨φ, ?_, ?_⟩
  · intro q
    change (φ q) ^ m = 1
    rw [← map_pow, pow_card_eq_one, map_one]
  · have hunr_iff : (∀ q : Kw ⧸ Nw, φ q = 1) ↔ ψ.Unramified w := by
      constructor
      · intro h x hx
        exact h (QuotientGroup.mk ⟨x, hx⟩)
      · intro h q
        obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
        exact h x hx
    dsimp only [mkStd, standard]
    by_cases hunr : ψ.Unramified w
    · rw [ite_eq_left (hunr_iff.mpr hunr), ite_eq_left hunr]
    · rw [ite_eq_right (mt hunr_iff.mp hunr), ite_eq_right hunr]
      funext y
      dsimp only [unitTestFin]
      by_cases hy : ‖y‖ = 1
      · rw [dite_eq_left hy, ite_eq_left hy]; rfl
      · rw [dite_eq_right hy, ite_eq_right hy]

private lemma gammaℝ_ne_zero_neg_half (τ : ℝ) :
    Complex.Gammaℝ ((-1 / 2 : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 := by
  rw [Ne, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  have hre := congrArg Complex.re hn
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self, add_zero,
    Complex.neg_re] at hre
  have hre' : (-1 / 2 : ℝ) = -(2 * (n : ℝ)) := by simpa using hre
  rcases n with _ | n
  · norm_num at hre'
  · push_cast at hre'; linarith

private lemma norm_gamma_ratio_neg_half (ψ : SphericalGrossenchar F) (w : InfinitePlace F)
    {z : ℂ} (hz : z.re = -1 / 2) :
    ‖(ψ⁻¹).gammaFactor w (1 - z) * (ψ.gammaFactor w z)⁻¹‖ ≤
      (2 + |z.im| + ψ.archNorm) ^ (Place.inf w).deg := by
  let τ : ℝ := z.im + ψ.archFreq w
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)
  have hs_eq : z + Complex.I * (ψ.archFreq w : ℂ) = s := by
    apply Complex.ext
    · simp [s, hz]
    · simp [s, τ]
  have hdual_eq : (1 - z) + Complex.I * ((ψ⁻¹).archFreq w : ℂ) = conj (s + 2) := by
    apply Complex.ext
    · simp [s, hz, map_ofNat]; norm_num
    · simp [s, τ, map_ofNat]; ring
  have hs_ne : s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [s] at hre
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [s] at hre
  have hGs_ne : Complex.Gammaℝ s ≠ 0 := by
    simpa [s] using gammaℝ_ne_zero_neg_half τ
  have hnorm_s : ‖s‖ ≤ 2 + |z.im| + ψ.archNorm := by
    have hs_cast : s = (-1 / 2 : ℂ) + Complex.I * (τ : ℂ) := by dsimp [s]; norm_num
    rw [hs_cast]
    have h1 : ‖(-1 / 2 : ℂ) + Complex.I * (τ : ℂ)‖ ≤ ‖(-1 / 2 : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ :=
      norm_add_le _ _
    have h2 : ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have h3 : ‖Complex.I * (τ : ℂ)‖ = |τ| := by simp
    have h4 : |τ| ≤ |z.im| + ψ.archNorm :=
      (abs_add_le _ _).trans (add_le_add_right (ψ.abs_archFreq_le_archNorm w) _)
    linarith
  have hnorm_s1 : ‖s + 1‖ ≤ 2 + |z.im| + ψ.archNorm := by
    have h1eq : s + 1 = (1 / 2 : ℂ) + Complex.I * (τ : ℂ) := by
      dsimp only [s]; push_cast; ring
    rw [h1eq]
    have h1 : ‖(1 / 2 : ℂ) + Complex.I * (τ : ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ :=
      norm_add_le _ _
    have h2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have h3 : ‖Complex.I * (τ : ℂ)‖ = |τ| := by simp
    have h4 : |τ| ≤ |z.im| + ψ.archNorm :=
      (abs_add_le _ _).trans (add_le_add_right (ψ.abs_archFreq_le_archNorm w) _)
    linarith
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hbase_nonneg : 0 ≤ 2 + |z.im| + ψ.archNorm := by
    linarith [abs_nonneg z.im, ψ.archNorm_nonneg]
  unfold gammaFactor CFT.Hecke.gammaFactor
  rw [hs_eq, hdual_eq]
  rcases w.isReal_or_isComplex with hw | hw
  · have hdeg : (Place.inf w).deg = 1 := by
      rw [Place.deg_inf]; exact InfinitePlace.mult_isReal ⟨w, hw⟩
    rw [ite_eq_left hw, ite_eq_left hw, CFT.Hecke.parityBit_one, Nat.cast_zero, add_zero, add_zero,
      Complex.Gammaℝ_conj, Complex.Gammaℝ_add_two hs_ne, hdeg, pow_one,
      norm_mul, Complex.norm_conj, norm_inv]
    have hcalc : ‖Complex.Gammaℝ s * s / 2 / (Real.pi : ℂ)‖ * ‖Complex.Gammaℝ s‖⁻¹ =
        ‖s‖ / (2 * Real.pi) := by
      rw [div_div, norm_div, norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le,
        div_mul_eq_mul_div, mul_right_comm _ _ ‖Complex.Gammaℝ s‖⁻¹,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hGs_ne), one_mul]
    rw [hcalc]
    exact (div_le_self (norm_nonneg s) h2pi_ge).trans hnorm_s
  · have hnotR : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
    have hdeg : (Place.inf w).deg = 2 := by
      rw [Place.deg_inf]; exact InfinitePlace.mult_isComplex ⟨w, hw⟩
    have hGs1_ne : Complex.Gammaℝ (s + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s]; norm_num)
    have hGC_ne : Complex.Gammaℂ s ≠ 0 := by
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      exact mul_ne_zero hGs_ne hGs1_ne
    have hs2 : s + 2 = (s + 1) + 1 := by ring
    rw [ite_eq_right hnotR, ite_eq_right hnotR, Complex.Gammaℂ_conj, hs2,
      Complex.Gammaℂ_add_one hs1_ne, Complex.Gammaℂ_add_one hs_ne, hdeg, sq,
      norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_of_nonneg Real.pi_pos.le]
    have hpi_ne : ‖(Real.pi : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast Real.pi_ne_zero)
    have hGC_norm_ne : ‖Complex.Gammaℂ s‖ ≠ 0 := norm_ne_zero_iff.mpr hGC_ne
    have hcalc : (Real.pi * ‖Complex.Gammaℂ s * s / 2 / (Real.pi : ℂ) * (s + 1) / 2 / (Real.pi : ℂ)‖) *
        (Real.pi * ‖Complex.Gammaℂ s‖)⁻¹ = (‖s‖ / (2 * Real.pi)) * (‖s + 1‖ / (2 * Real.pi)) := by
      simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
      have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hcalc]
    exact mul_le_mul ((div_le_self (norm_nonneg s) h2pi_ge).trans hnorm_s)
      ((div_le_self (norm_nonneg (s + 1)) h2pi_ge).trans hnorm_s1)
      (div_nonneg (norm_nonneg _) (by positivity)) hbase_nonneg

set_option maxHeartbeats 800000 in
/-- Uniform left-boundary bound on `Re(z) = -1/2` over all characters `ψ` (including `ψ = 1`)
trivial on an open-at-finite-places subgroup `H₀ ≤ Idele F` containing almost all unit groups. -/
lemma exists_norm_L_neg_half_le
    {H₀ : Subgroup (Idele F)}
    (hOpen : ∀ w : FinPlace F,
      IsOpen ((H₀.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)))
    (hCof : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).subgroup ≤ H₀.comap (Idele.single (.fin w))) :
    ∃ C_left : ℝ, 0 < C_left ∧
      ∀ (ψ : SphericalGrossenchar F), H₀ ≤ ψ.toHom.ker →
        ∀ {z : ℂ}, z.re = -1 / 2 →
          ‖ψ.L z‖ ≤ C_left * (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) := by
  have hev_hat : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).fourier (Place.fin w).basic = (Place.fin w).basic := by
    have h := Place.eventually_iff_fin.mp (1 : CFT.Hecke F).test_standard.hat.basic
    refine h.mono fun w hw => ?_
    simpa [CFT.Hecke.standard, CFT.Hecke.unramified_one, Thesis.hat] using hw
  obtain ⟨S_bad, hS_bad⟩ := Thesis.outside_finset (hCof.and hev_hat)
  have hex_Cw : ∀ w : FinPlace F, ∃ Cw : ℝ, 1 ≤ Cw ∧
      ∀ (ψ : SphericalGrossenchar F), H₀ ≤ ψ.toHom.ker →
        ∀ {z : ℂ}, z.re = -1 / 2 →
          ‖(ψ⁻¹).localZeta (.fin w) ((Thesis.hat ψ.standard) (.fin w)) (1 - z)‖ ≤ Cw := by
    intro w
    have hfin := finite_standard_fin_of_ker_ge hOpen w
    let T : Finset ((Place.fin w).Completion → ℂ) := hfin.toFinset
    let boundOf (g : (Place.fin w).Completion → ℂ) : ℝ :=
      ∫ x : (Place.fin w).Completionˣ,
        ‖(Place.fin w).fourier g x‖ * (Place.fin w).moduleCharacter x ^ (3 / 2 : ℝ)
        ∂(Place.fin w).dmul
    refine ⟨1 + ∑ g ∈ T, |boundOf g|, by
      linarith [sum_nonneg fun (g : (Place.fin w).Completion → ℂ) (_ : g ∈ T) => abs_nonneg (boundOf g)],
      fun ψ hker z hz => ?_⟩
    have hmem : ψ.standard (.fin w) ∈ T :=
      hfin.mem_toFinset.mpr ⟨ψ, hker, rfl⟩
    have hre32 : (1 - z).re = (3 / 2 : ℝ) := by simp [hz]; norm_num
    have hint : Integrable
        (fun x : (Place.fin w).Completionˣ =>
          ‖(Place.fin w).fourier (ψ.standard (.fin w)) x‖ *
            (Place.fin w).moduleCharacter x ^ (3 / 2 : ℝ))
        (Place.fin w).dmul := by
      have ht : (Place.fin w).Test ((Place.fin w).fourier (ψ.standard (.fin w))) :=
        (ψ.test_standard.hat.each (.fin w))
      have h1 := ht.integrable_mul_power (by norm_num : (0 : ℝ) < 3 / 2)
      exact h1
    have hle1 : ‖(ψ⁻¹).localZeta (.fin w) ((Thesis.hat ψ.standard) (.fin w)) (1 - z)‖ ≤
        boundOf (ψ.standard (.fin w)) := by
      unfold localZeta boundOf
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae ((ψ⁻¹).localZeta_integrable
        (ψ.test_standard.hat.each (.fin w)) (by rw [hre32]; norm_num)).norm hint
        (Eventually.of_forall fun x => ?_)
      dsimp only [Thesis.hat]
      rw [norm_mul, (ψ⁻¹).norm_localTwist, hre32]
    have hle2 : boundOf (ψ.standard (.fin w)) ≤ ∑ g ∈ T, |boundOf g| :=
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun g => |boundOf g|) (fun _ _ => abs_nonneg _) hmem)
    linarith
  choose Cw hCw1 hCw_bound using hex_Cw
  let L32 : ℝ := ((1 : SphericalGrossenchar F).L ((3 / 2 : ℝ) : ℂ)).re
  have hL32_pos : 0 < L32 := (L_one_real_pos (F := F) (by norm_num : (1 : ℝ) < 3 / 2)).2
  let C_left : ℝ := (∏ w ∈ S_bad, Cw w) * L32
  have hC_pos : 0 < C_left :=
    mul_pos (prod_pos fun w _ => zero_lt_one.trans_le (hCw1 w)) hL32_pos
  refine ⟨C_left, hC_pos, fun ψ hker z hz => ?_⟩
  obtain ⟨a₀, ha₀⟩ := Thesis.Tate.exists_mc_ne F
  have hz_ne : ψ = 1 → z ≠ 0 ∧ z ≠ 1 := fun _ =>
    ⟨fun h0 => by have := congrArg Complex.re h0; norm_num [hz] at this,
     fun h1 => by have := congrArg Complex.re h1; norm_num [hz] at this⟩
  have hden_ne : ψ.denom a₀ z ≠ 0 :=
    denom_ne_of_re ha₀ (by linarith) (by linarith)
  have hre1z : 1 < (1 - z).re := by simp [hz]; norm_num
  have hfe : zetaCentered ψ.standard ψ a₀ z / ψ.denom a₀ z =
      ∫ t, Thesis.thetaStar (Thesis.hat ψ.standard) t * (ψ⁻¹).zetaTwist (1 - z) t
        ∂Idele.classSlice F := by
    rw [zetaCentered_fe ψ.test_standard ψ a₀ z,
      zetaCentered_eq_unfolded ψ.test_standard.hat (ψ⁻¹) a₀⁻¹ hre1z,
      denom_dual, mul_div_cancel_left₀ _ hden_ne]
  have hL_eq : ψ.L z =
      ψ.invArch z * ∫ t, Thesis.thetaStar (Thesis.hat ψ.standard) t *
        (ψ⁻¹).zetaTwist (1 - z) t ∂Idele.classSlice F := by
    rw [L_eq_zetaCentered ha₀ hz_ne hden_ne, hfe]
  have hunf := ((ψ⁻¹).unfolded_test ψ.test_standard.hat hre1z).2
  let f_fin : FinPlace F → ℂ := fun w =>
    (ψ⁻¹).localZeta (.fin w) ((Thesis.hat ψ.standard) (.fin w)) (1 - z)
  have hfin_hasProd_exists : ∃ l_fin : ℂ, HasProd f_fin l_fin := by
    obtain ⟨l₁, _, hl₁⟩ := (ψ⁻¹).euler_hasProd_exists hre1z
    let corr : FinPlace F → ℂ := fun w =>
      if w ∈ S_bad then f_fin w * (ψ⁻¹).eulerDen w (1 - z) else 1
    have hcorr : HasProd corr (∏ w ∈ S_bad, (f_fin w * (ψ⁻¹).eulerDen w (1 - z))) := by
      have heq_prod : (∏ w ∈ S_bad, corr w) =
          ∏ w ∈ S_bad, (f_fin w * (ψ⁻¹).eulerDen w (1 - z)) :=
        prod_congr rfl fun w hw => ite_eq_left hw
      rw [← heq_prod]
      exact hasProd_prod_of_ne_finset_one fun w hw => ite_eq_right hw
    refine ⟨l₁ * ∏ w ∈ S_bad, (f_fin w * (ψ⁻¹).eulerDen w (1 - z)), ?_⟩
    convert hl₁.mul hcorr using 1
    funext w
    dsimp only [corr]
    by_cases hw : w ∈ S_bad
    · rw [ite_eq_left hw, mul_comm (f_fin w), ← mul_assoc,
        inv_mul_cancel₀ ((ψ⁻¹).eulerDen_ne_zero w (by linarith)), one_mul]
    · rw [ite_eq_right hw, mul_one]
      obtain ⟨hker_w, hfour_w⟩ := hS_bad w hw
      have hunr_w : ψ.Unramified w := unramified_of_subgroup_le_ker hker hker_w
      have hunr_inv : (ψ⁻¹).Unramified w := (ψ.unramified_inv w).mpr hunr_w
      have hhat_eq : (Thesis.hat ψ.standard) (.fin w) = (Place.fin w).basic := by
        change (Place.fin w).fourier (if ψ.Unramified w then (Place.fin w).basic else _) = _
        rw [ite_eq_left hunr_w, hfour_w]
      dsimp only [f_fin]
      rw [hhat_eq, (ψ⁻¹).localZeta_basic w hunr_inv (zero_lt_one.trans hre1z)]
  obtain ⟨l_fin, hl_fin⟩ := hfin_hasProd_exists
  have hprod_split :
      (∫ t, Thesis.thetaStar (Thesis.hat ψ.standard) t *
        (ψ⁻¹).zetaTwist (1 - z) t ∂Idele.classSlice F) =
      (∏ w : InfinitePlace F, (ψ⁻¹).gammaFactor w (1 - z)) * l_fin := by
    have hp2 := Thesis.hasProd_places
      (fun v : Place F => (ψ⁻¹).localZeta v ((Thesis.hat ψ.standard) v) (1 - z)) hl_fin
    have hinf_eq : ∀ w : InfinitePlace F,
        (ψ⁻¹).localZeta (.inf w) ((Thesis.hat ψ.standard) (.inf w)) (1 - z) =
          (ψ⁻¹).gammaFactor w (1 - z) := by
      intro w
      rw [hat_standard_inf]
      change (ψ⁻¹).localZeta (.inf w) ((ψ⁻¹).standard (.inf w)) (1 - z) = _
      exact (ψ⁻¹).localZeta_standard_inf w (zero_lt_one.trans hre1z)
    simpa only [hinf_eq] using hunf.unique hp2
  rw [hL_eq, hprod_split, ← mul_assoc, invArch, ← prod_mul_distrib, norm_mul, norm_prod]
  have harch_bound :
      (∏ w : InfinitePlace F, ‖(ψ.gammaFactor w z)⁻¹ * (ψ⁻¹).gammaFactor w (1 - z)‖) ≤
        (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) := by
    have h1 : (∏ w : InfinitePlace F, ‖(ψ.gammaFactor w z)⁻¹ * (ψ⁻¹).gammaFactor w (1 - z)‖) ≤
        ∏ w : InfinitePlace F, (2 + |z.im| + ψ.archNorm) ^ (Place.inf w).deg := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
      rw [mul_comm]
      exact norm_gamma_ratio_neg_half ψ w hz
    have hsum_deg : ∑ w : InfinitePlace F, (Place.inf w).deg = Module.finrank ℚ F := by
      simp_rw [Place.deg_inf]
      exact NumberField.InfinitePlace.sum_mult_eq
    rwa [prod_pow_eq_pow_sum, hsum_deg] at h1
  have hfin_bound : ‖l_fin‖ ≤ C_left := by
    have hp_norm := (continuous_norm.tendsto _).comp hl_fin
    have hp_L32 := (Complex.continuous_re.tendsto _).comp
      ((1 : SphericalGrossenchar F).L_hasProd (by norm_num : 1 < (((3 / 2 : ℝ) : ℂ)).re))
    have hp_rhs : Tendsto
        (fun S : Finset (FinPlace F) =>
          (∏ w ∈ S_bad, Cw w) *
            (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w ((3 / 2 : ℝ) : ℂ))⁻¹).re)
        atTop (𝓝 C_left) :=
      tendsto_const_nhds.mul hp_L32
    refine le_of_tendsto_of_tendsto hp_norm hp_rhs (Eventually.of_forall fun S => ?_)
    dsimp only [Function.comp_def]
    have h1_prod : (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w ((3 / 2 : ℝ) : ℂ))⁻¹).re =
        ∏ w ∈ S, (1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
      have hfac : ∀ w : FinPlace F,
          ((1 : SphericalGrossenchar F).eulerDen w ((3 / 2 : ℝ) : ℂ))⁻¹ =
            (((1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ : ℝ) : ℂ) := by
        intro w
        have hq : 0 < (w.asIdeal.absNorm : ℝ) := by
          exact_mod_cast (zero_lt_one.trans (one_lt_absNorm_finPlace w))
        rw [eulerDen, euler_one, one_mul, Complex.ofReal_inv, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_cpow hq.le, Complex.ofReal_natCast,
          Complex.ofReal_neg]
      simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
    rw [h1_prod, norm_prod]
    let g_good (w : FinPlace F) : ℝ := (1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹
    have hg_good_ge1 : ∀ w : FinPlace F, 1 ≤ g_good w := fun w => by
      have hq : 1 < (w.asIdeal.absNorm : ℝ) := by exact_mod_cast one_lt_absNorm_finPlace w
      exact one_le_inv_iff₀.mpr ⟨sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)),
        sub_le_self _ (by positivity)⟩
    calc
      (∏ w ∈ S, ‖f_fin w‖) ≤ ∏ w ∈ S, ((if w ∈ S_bad then Cw w else 1) * g_good w) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
        by_cases hw : w ∈ S_bad
        · rw [ite_eq_left hw]
          exact (hCw_bound w ψ hker hz).trans
            (le_mul_of_one_le_right (zero_le_one.trans (hCw1 w)) (hg_good_ge1 w))
        · rw [ite_eq_right hw, one_mul]
          obtain ⟨hker_w, hfour_w⟩ := hS_bad w hw
          have hunr_w : ψ.Unramified w := unramified_of_subgroup_le_ker hker hker_w
          have hunr_inv : (ψ⁻¹).Unramified w := (ψ.unramified_inv w).mpr hunr_w
          have hhat_eq : (Thesis.hat ψ.standard) (.fin w) = (Place.fin w).basic := by
            change (Place.fin w).fourier (if ψ.Unramified w then (Place.fin w).basic else _) = _
            rw [ite_eq_left hunr_w, hfour_w]
          dsimp only [f_fin]
          rw [hhat_eq, (ψ⁻¹).localZeta_basic w hunr_inv (zero_lt_one.trans hre1z), norm_inv]
          have hq : 1 < (w.asIdeal.absNorm : ℝ) := by exact_mod_cast one_lt_absNorm_finPlace w
          have hre32 : -(1 - z).re = -(3 / 2 : ℝ) := by simp [hz]; norm_num
          have hpos : 0 < 1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)) :=
            sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num))
          refine inv_anti₀ hpos ?_
          have htri := norm_sub_norm_le (1 : ℂ) ((ψ⁻¹).euler w * (w.asIdeal.absNorm : ℂ) ^ (-(1 - z)))
          rw [norm_one] at htri
          have hterm := (ψ⁻¹).norm_euler_term_le w (1 - z)
          rw [hre32] at hterm
          simpa [eulerDen] using (by linarith : 1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            ‖1 - (ψ⁻¹).euler w * (w.asIdeal.absNorm : ℂ) ^ (-(1 - z))‖)
      _ = (∏ w ∈ S, if w ∈ S_bad then Cw w else 1) * (∏ w ∈ S, g_good w) := prod_mul_distrib
      _ ≤ (∏ w ∈ S_bad, Cw w) * (∏ w ∈ S, g_good w) := by
        refine mul_le_mul_of_nonneg_right ?_
          (prod_nonneg fun w _ => zero_le_one.trans (hg_good_ge1 w))
        rw [← prod_filter (fun w => w ∈ S_bad)]
        let T_sub : Finset (FinPlace F) := S.filter (fun w => w ∈ S_bad)
        have hsub : T_sub ⊆ S_bad := fun w hw => (Finset.mem_filter.mp hw).2
        have hsplit : ∏ w ∈ S_bad, Cw w = (∏ w ∈ T_sub, Cw w) * (∏ w ∈ S_bad \ T_sub, Cw w) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
        rw [hsplit]
        exact le_mul_of_one_le_right
          (Finset.prod_nonneg (s := T_sub) fun w _ => zero_le_one.trans (hCw1 w))
          (by
            simpa only [Finset.prod_const_one] using
              (Finset.prod_le_prod₀ (s := S_bad \ T_sub) (f := fun _ => (1 : ℝ)) (g := Cw)
                (fun _ _ => zero_le_one) (fun w _ => hCw1 w)))
  calc
    (∏ w : InfinitePlace F, ‖(ψ.gammaFactor w z)⁻¹ * (ψ⁻¹).gammaFactor w (1 - z)‖) * ‖l_fin‖
      ≤ ((2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F)) * C_left :=
      mul_le_mul harch_bound hfin_bound (norm_nonneg _)
        (pow_nonneg (by linarith [abs_nonneg z.im, ψ.archNorm_nonneg]) _)
    _ = C_left * (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) := mul_comm _ _

/-! ### Qualitative strip growth and Phragmén–Lindelöf vertical-strip convexity -/

private lemma norm_gamma_bounded_strip {ζ : ℂ} (h1 : 1 ≤ ζ.re) (h4 : ζ.re ≤ 4) :
    ‖Complex.Gamma ζ‖ ≤ Real.Gamma 1 + Real.Gamma 4 := by
  rw [Complex.Gamma_eq_integral (zero_lt_one.trans_le h1), Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ x ∈ Ioi (0 : ℝ),
      ‖(((-x).exp : ℝ) : ℂ) * (x : ℂ) ^ (ζ - 1)‖ ≤
        (-x).exp * x ^ ((1 : ℝ) - 1) + (-x).exp * x ^ ((4 : ℝ) - 1) := by
    intro x hx
    have hx_pos : 0 < x := hx
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases le_total x 1 with hx1 | hx1
    · exact le_add_of_le_of_nonneg
        (by simpa using Real.rpow_le_one hx_pos.le hx1 (by linarith))
        (Real.rpow_nonneg hx_pos.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hx_pos.le _)
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hi_g1 : Integrable (fun x : ℝ => Real.exp (-x) * x ^ ((1 : ℝ) - 1))
      (Measure.restrict volume (Ioi (0 : ℝ))) :=
    Real.GammaIntegral_convergent zero_lt_one
  have hi_g4 : Integrable (fun x : ℝ => Real.exp (-x) * x ^ ((4 : ℝ) - 1))
      (Measure.restrict volume (Ioi (0 : ℝ))) :=
    Real.GammaIntegral_convergent (by norm_num)
  refine (setIntegral_mono_on (Complex.GammaIntegral_convergent (zero_lt_one.trans_le h1)).norm
    (hi_g1.add hi_g4) measurableSet_Ioi hle).trans ?_
  change (∫ x in Ioi (0 : ℝ),
      (Real.exp (-x) * x ^ ((1 : ℝ) - 1)) + (Real.exp (-x) * x ^ ((4 : ℝ) - 1))) ≤ _
  rw [integral_add hi_g1 hi_g4,
    ← Real.Gamma_eq_integral zero_lt_one, ← Real.Gamma_eq_integral (by norm_num)]

private lemma norm_gammaℝ_inv_strip_le {s : ℂ}
    (hlo : (-1 / 2 : ℝ) ≤ s.re) (hhi : s.re ≤ 3) (him : 1 ≤ |s.im|) :
    ‖(Complex.Gammaℝ s)⁻¹‖ ≤
      (2 * Real.pi) ^ 2 * (Real.Gamma 1 + Real.Gamma 4) *
        Real.exp (2 * Real.pi + Real.pi * |s.im|) := by
  have him_ne : s.im ≠ 0 := fun h0 => by simp [h0] at him; linarith
  have hGs_ne : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp [him_ne] at this
  have hG2s_ne : Complex.Gammaℝ (2 - s) ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp [him_ne] at this
  have hrefl := Complex.Gammaℝ_one_sub_mul_Gammaℝ_one_add (s - 1)
  have h1sub : 1 - (s - 1) = 2 - s := by ring
  have h1add : 1 + (s - 1) = s := by ring
  rw [h1sub, h1add] at hrefl
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * (s - 1) / 2) ≠ 0 := by
    intro h0
    have hprod_ne := mul_ne_zero hG2s_ne hGs_ne
    rw [hrefl, h0, inv_zero] at hprod_ne
    exact hprod_ne rfl
  have hinv_eq : (Complex.Gammaℝ s)⁻¹ =
      Complex.Gammaℝ (2 - s) * Complex.cos ((Real.pi : ℂ) * (s - 1) / 2) := by
    apply inv_eq_of_mul_eq_one_right
    calc
      Complex.Gammaℝ s * (Complex.Gammaℝ (2 - s) * Complex.cos ((Real.pi : ℂ) * (s - 1) / 2)) =
          (Complex.Gammaℝ (2 - s) * Complex.Gammaℝ s) *
            Complex.cos ((Real.pi : ℂ) * (s - 1) / 2) := by ring
      _ = (Complex.cos ((Real.pi : ℂ) * (s - 1) / 2))⁻¹ *
            Complex.cos ((Real.pi : ℂ) * (s - 1) / 2) := by rw [hrefl]
      _ = 1 := inv_mul_cancel₀ hcos_ne
  have h2s_ne : 2 - s ≠ 0 := fun h0 => him_ne (by
    have := congrArg Complex.im h0; simp at this; linarith)
  have h4s_ne : 4 - s ≠ 0 := fun h0 => him_ne (by
    have := congrArg Complex.im h0; simp at this; linarith)
  have hshift1 := Complex.Gammaℝ_add_two h2s_ne
  have hshift2 := Complex.Gammaℝ_add_two h4s_ne
  have h2add : (2 - s) + 2 = 4 - s := by ring
  have h4add : (4 - s) + 2 = 6 - s := by ring
  rw [h2add] at hshift1
  rw [h4add] at hshift2
  have hG2s_bound : ‖Complex.Gammaℝ (2 - s)‖ ≤
      (2 * Real.pi) ^ 2 * (Real.Gamma 1 + Real.Gamma 4) := by
    have h2_ge : 1 ≤ ‖2 - s‖ := him.trans (by simpa using Complex.abs_im_le_norm (2 - s))
    have h4_ge : 1 ≤ ‖4 - s‖ := him.trans (by simpa using Complex.abs_im_le_norm (4 - s))
    have hG4_le : ‖Complex.Gammaℝ (4 - s)‖ ≤ 2 * Real.pi * ‖Complex.Gammaℝ (6 - s)‖ := by
      have hn := congrArg norm hshift2
      rw [div_div, norm_div, norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le] at hn
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h1 : ‖Complex.Gammaℝ (4 - s)‖ * ‖4 - s‖ = 2 * Real.pi * ‖Complex.Gammaℝ (6 - s)‖ := by
        linarith [(div_eq_iff h2pi_pos.ne').mp hn.symm]
      calc
        ‖Complex.Gammaℝ (4 - s)‖ ≤ ‖Complex.Gammaℝ (4 - s)‖ * ‖4 - s‖ :=
          le_mul_of_one_le_right (norm_nonneg _) h4_ge
        _ = 2 * Real.pi * ‖Complex.Gammaℝ (6 - s)‖ := h1
    have hG2_le : ‖Complex.Gammaℝ (2 - s)‖ ≤ 2 * Real.pi * ‖Complex.Gammaℝ (4 - s)‖ := by
      have hn := congrArg norm hshift1
      rw [div_div, norm_div, norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le] at hn
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h1 : ‖Complex.Gammaℝ (2 - s)‖ * ‖2 - s‖ = 2 * Real.pi * ‖Complex.Gammaℝ (4 - s)‖ := by
        linarith [(div_eq_iff h2pi_pos.ne').mp hn.symm]
      calc
        ‖Complex.Gammaℝ (2 - s)‖ ≤ ‖Complex.Gammaℝ (2 - s)‖ * ‖2 - s‖ :=
          le_mul_of_one_le_right (norm_nonneg _) h2_ge
        _ = 2 * Real.pi * ‖Complex.Gammaℝ (4 - s)‖ := h1
    have hG6_le : ‖Complex.Gammaℝ (6 - s)‖ ≤ Real.Gamma 1 + Real.Gamma 4 := by
      rw [Complex.Gammaℝ_def, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hpow_le : Real.pi ^ ((-(6 - s) / 2).re) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
        simp; linarith
      have hgam_le : ‖Complex.Gamma ((6 - s) / 2)‖ ≤ Real.Gamma 1 + Real.Gamma 4 :=
        norm_gamma_bounded_strip (by simp; linarith) (by simp; linarith)
      calc
        Real.pi ^ ((-(6 - s) / 2).re) * ‖Complex.Gamma ((6 - s) / 2)‖ ≤
            1 * (Real.Gamma 1 + Real.Gamma 4) :=
          mul_le_mul hpow_le hgam_le (norm_nonneg _) zero_le_one
        _ = Real.Gamma 1 + Real.Gamma 4 := one_mul _
    nlinarith [Real.pi_pos]
  have hcos_bound : ‖Complex.cos ((Real.pi : ℂ) * (s - 1) / 2)‖ ≤
      Real.exp (2 * Real.pi + Real.pi * |s.im|) := by
    have hcos_exp : ∀ w : ℂ, ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := fun w => by
      rw [Complex.cos, norm_div, Complex.norm_ofNat]
      have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
      have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
      linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))]
    refine (hcos_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_div, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have hnorm_s1 : ‖s - 1‖ ≤ 4 + |s.im| := by
      have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have h2 : |(s - 1).re| ≤ 4 := by
        rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
      have h3 : |(s - 1).im| = |s.im| := by simp
      linarith
    nlinarith [Real.pi_pos]
  rw [hinv_eq, norm_mul]
  exact mul_le_mul hG2s_bound hcos_bound (norm_nonneg _)
    (mul_nonneg (by positivity) (by positivity))

private lemma exists_norm_invArch_strip_le (ψ : SphericalGrossenchar F) :
    ∃ C_arch B_arch : ℝ, 0 < C_arch ∧ 0 < B_arch ∧
      ∀ {z : ℂ}, (-1 / 2 : ℝ) ≤ z.re → z.re ≤ 2 → ψ.archNorm + 2 ≤ |z.im| →
        ‖ψ.invArch z‖ ≤ C_arch * Real.exp (B_arch * |z.im|) := by
  let A₀ : ℝ := (2 * Real.pi) ^ 2 * (Real.Gamma 1 + Real.Gamma 4)
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    have hG1 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos zero_lt_one
    have hG4 : 0 < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  let C_w : ℝ := max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) *
    Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm)
  have hCw_pos : 0 < C_w := by positivity
  let n_inf : ℕ := Fintype.card (InfinitePlace F)
  refine ⟨C_w ^ n_inf, (n_inf : ℝ) * (2 * Real.pi) + 1, pow_pos hCw_pos _, by positivity,
    fun {z} hlo hhi him => ?_⟩
  unfold invArch
  rw [norm_prod]
  have hfactor : ∀ w : InfinitePlace F,
      ‖(ψ.gammaFactor w z)⁻¹‖ ≤ C_w * Real.exp (2 * Real.pi * |z.im|) := by
    intro w
    let s : ℂ := z + Complex.I * (ψ.archFreq w : ℂ)
    have hs_re : s.re = z.re := by simp [s]
    have hs_im_ge : 1 ≤ |s.im| := by
      have h1 : |z.im| - |ψ.archFreq w| ≤ |z.im + ψ.archFreq w| := by
        have := abs_add_le (z.im + ψ.archFreq w) (-ψ.archFreq w)
        simpa using this
      have h2 := ψ.abs_archFreq_le_archNorm w
      have h3 : s.im = z.im + ψ.archFreq w := by simp [s]
      rw [h3]; linarith
    have hs_im_le : |s.im| ≤ |z.im| + ψ.archNorm := by
      have h3 : s.im = z.im + ψ.archFreq w := by simp [s]
      rw [h3]
      exact (abs_add_le _ _).trans (add_le_add_right (ψ.abs_archFreq_le_archNorm w) _)
    unfold gammaFactor CFT.Hecke.gammaFactor
    change ‖(if w.IsReal then Complex.Gammaℝ (s + ↑((1 : CFT.Hecke F).parityBit w))
      else ↑Real.pi * Complex.Gammaℂ s)⁻¹‖ ≤ _
    rcases w.isReal_or_isComplex with hw | hw
    · rw [ite_eq_left hw, CFT.Hecke.parityBit_one, Nat.cast_zero, add_zero]
      have hb := norm_gammaℝ_inv_strip_le (s := s) (by linarith) (by linarith) hs_im_ge
      refine hb.trans ?_
      have hA_le : A₀ ≤ max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hexp_le : Real.exp (2 * Real.pi + Real.pi * |s.im|) ≤
          Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm) * Real.exp (2 * Real.pi * |z.im|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [Real.pi_pos, abs_nonneg z.im, ψ.archNorm_nonneg]
      calc
        A₀ * Real.exp (2 * Real.pi + Real.pi * |s.im|) ≤
            max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) *
              (Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm) * Real.exp (2 * Real.pi * |z.im|)) :=
          mul_le_mul hA_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = C_w * Real.exp (2 * Real.pi * |z.im|) := by ring
    · have hnotR : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
      rw [ite_eq_right hnotR, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, mul_inv,
        norm_mul, norm_mul, norm_inv, Complex.norm_of_nonneg Real.pi_pos.le]
      have hb1 := norm_gammaℝ_inv_strip_le (s := s) (by linarith) (by linarith) hs_im_ge
      have hb2 := norm_gammaℝ_inv_strip_le (s := s + 1)
        (by simp [hs_re]; linarith) (by simp [hs_re]; linarith) (by simpa using hs_im_ge)
      have hs1_im : |(s + 1).im| = |s.im| := by simp
      rw [hs1_im] at hb2
      have hprod_b : (Real.pi)⁻¹ * (‖(Complex.Gammaℝ s)⁻¹‖ * ‖(Complex.Gammaℝ (s + 1))⁻¹‖) ≤
          ((Real.pi)⁻¹ * A₀ ^ 2) * Real.exp (4 * Real.pi + 2 * Real.pi * |s.im|) := by
        have hm := mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr Real.pi_pos.le)
        refine hmul.trans_eq ?_
        have : A₀ * Real.exp (2 * Real.pi + Real.pi * |s.im|) *
            (A₀ * Real.exp (2 * Real.pi + Real.pi * |s.im|)) =
            A₀ ^ 2 * (Real.exp (2 * Real.pi + Real.pi * |s.im|) *
              Real.exp (2 * Real.pi + Real.pi * |s.im|)) := by ring
        rw [this, ← Real.exp_add]
        ring_nf
      refine hprod_b.trans ?_
      have hA_le : (Real.pi)⁻¹ * A₀ ^ 2 ≤ max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hexp_le : Real.exp (4 * Real.pi + 2 * Real.pi * |s.im|) ≤
          Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm) * Real.exp (2 * Real.pi * |z.im|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [Real.pi_pos]
      calc
        ((Real.pi)⁻¹ * A₀ ^ 2) * Real.exp (4 * Real.pi + 2 * Real.pi * |s.im|) ≤
            max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) *
              (Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm) * Real.exp (2 * Real.pi * |z.im|)) :=
          mul_le_mul hA_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = C_w * Real.exp (2 * Real.pi * |z.im|) := by ring
  calc
    (∏ w : InfinitePlace F, ‖(ψ.gammaFactor w z)⁻¹‖) ≤
        ∏ _w : InfinitePlace F, (C_w * Real.exp (2 * Real.pi * |z.im|)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => hfactor w
    _ = C_w ^ n_inf * (Real.exp (2 * Real.pi * |z.im|)) ^ n_inf := by
      rw [prod_const, card_univ, mul_pow]
    _ = C_w ^ n_inf * Real.exp ((n_inf : ℝ) * (2 * Real.pi) * |z.im|) := by
      rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ C_w ^ n_inf * Real.exp (((n_inf : ℝ) * (2 * Real.pi) + 1) * |z.im|) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hCw_pos.le _)
      nlinarith [abs_nonneg z.im]

private lemma exists_norm_zetaCentered_strip_le {f : Thesis.Tests F} (hf : Thesis.Test f) :
    ∃ C_zc : ℝ, 0 < C_zc ∧
      ∀ (ψ : SphericalGrossenchar F) {b : Idele F},
        1 ≤ Idele.moduleCharacter b → Idele.moduleCharacter b ≤ Real.exp 1 →
          ∀ {z : ℂ}, (-3 : ℝ) ≤ z.re → z.re ≤ 3 →
            ‖zetaCentered f ψ b z‖ ≤ C_zc := by
  have hint_pos : ∀ {g : Thesis.Tests F}, Thesis.Test g → ∀ {r : ℝ}, 1 < r →
      Integrable (fun t : Idele F => ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r)
        (Idele.classSlice F) := by
    intro g hg r hr
    have h1 := ((1 : SphericalGrossenchar F).unfolded_test hg (u := (r : ℂ)) (by simpa using hr)).1.norm
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, (1 : SphericalGrossenchar F).norm_zetaTwist, Complex.ofReal_re]
  have hshift_int : ∀ {g : Thesis.Tests F}, Thesis.Test g → ∀ {r : ℝ}, 1 < r → ∀ d : Idele F,
      Integrable (fun t : Idele F => ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r)
        (Idele.classSlice F) ∧
      (∫ t : Idele F, ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r
        ∂Idele.classSlice F) =
        Idele.moduleCharacter d ^ (-r) *
          ∫ t : Idele F, ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r
            ∂Idele.classSlice F := by
    intro g hg r hr d
    let F_c : Idele F → ℂ :=
      fun t => ((‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r : ℝ) : ℂ)
    have hp : Idele.Periodic F_c := by
      intro t x
      dsimp only [F_c]
      rw [Thesis.periodic_thetaStar, map_mul, Idele.moduleCharacter_diag, mul_one]
    have hsh := hp.shift d
    have hF0_int : Integrable F_c (Idele.classSlice F) :=
      (hint_pos hg hr).ofReal
    have hFd_int_c : Integrable (fun t => F_c (d * t)) (Idele.classSlice F) :=
      hsh.1.mpr hF0_int
    have hFd_int : Integrable
        (fun t : Idele F => ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter (d * t) ^ r)
        (Idele.classSlice F) := by
      have := hFd_int_c.re
      simpa [F_c] using this
    have hFd_eq :
        (∫ t : Idele F, ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter (d * t) ^ r
          ∂Idele.classSlice F) =
        ∫ t : Idele F, ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r
          ∂Idele.classSlice F := by
      have hre1 := Complex.reCLM.integral_comp_comm hFd_int_c
      have hre2 := Complex.reCLM.integral_comp_comm hF0_int
      have hce : Complex.reCLM (∫ t : Idele F, F_c (d * t) ∂Idele.classSlice F) =
          Complex.reCLM (∫ t : Idele F, F_c t ∂Idele.classSlice F) :=
        congrArg Complex.reCLM hsh.2
      rw [← hre1, ← hre2] at hce
      simpa [F_c] using hce
    have heq : (fun t : Idele F => ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r) =
        fun t => Idele.moduleCharacter d ^ (-r) *
          (‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter (d * t) ^ r) := by
      funext t
      rw [map_mul, Real.mul_rpow (Idele.moduleCharacter_pos d).le (Idele.moduleCharacter_pos t).le,
        mul_left_comm ‖Thesis.thetaStar g (d * t)‖, ← mul_assoc (Idele.moduleCharacter d ^ (-r)),
        ← Real.rpow_add (Idele.moduleCharacter_pos d), neg_add_cancel, Real.rpow_zero, one_mul]
    rw [heq]
    exact ⟨hFd_int.const_mul _, (integral_const_mul _ _).trans (by rw [hFd_eq])⟩
  have hcentered_r : ∀ {g : Thesis.Tests F}, Thesis.Test g → ∀ {r : ℝ}, 1 < r →
      ∀ (d : Idele F),
        Integrable (fun t : Idele F =>
          ‖Thesis.Tate.centered (Thesis.thetaStar g) d t‖ * Idele.moduleCharacter t ^ r)
          (Idele.classSlice F) ∧
        (∫ t : Idele F,
          ‖Thesis.Tate.centered (Thesis.thetaStar g) d t‖ * Idele.moduleCharacter t ^ r
          ∂Idele.classSlice F) ≤
          (1 + Idele.moduleCharacter d ^ (-r) +
            Idele.moduleCharacter d * Idele.moduleCharacter d ^ (-r) +
            Idele.moduleCharacter d * Idele.moduleCharacter d ^ (-(2 * r))) *
            ∫ t : Idele F, ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r
              ∂Idele.classSlice F := by
    intro g hg r hr d
    have hi0 := hint_pos hg hr
    obtain ⟨hi1, he1⟩ := hshift_int hg hr d
    obtain ⟨hi2, he2⟩ := hshift_int hg hr (d * d)
    have hdd : Idele.moduleCharacter (d * d) ^ (-r) = Idele.moduleCharacter d ^ (-(2 * r)) := by
      rw [map_mul, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul (Idele.moduleCharacter_pos d).le]
      push_cast; ring_nf
    rw [hdd] at he2
    let maj : Idele F → ℝ := fun t =>
      ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r +
      ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r +
      Idele.moduleCharacter d * (‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r) +
      Idele.moduleCharacter d * (‖Thesis.thetaStar g ((d * d) * t)‖ * Idele.moduleCharacter t ^ r)
    have hmaj_int : Integrable maj (Idele.classSlice F) :=
      ((hi0.add hi1).add (hi1.const_mul _)).add (hi2.const_mul _)
    have hpt : ∀ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar g) d t‖ * Idele.moduleCharacter t ^ r ≤ maj t := by
      intro t
      have ht_pos : 0 ≤ Idele.moduleCharacter t ^ r :=
        Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      dsimp only [Thesis.Tate.centered, Thesis.Tate.diff, maj]
      rw [mul_assoc d d t]
      have hn1 := norm_sub_le (Thesis.thetaStar g t - Thesis.thetaStar g (d * t))
        ((Idele.moduleCharacter d : ℂ) *
          (Thesis.thetaStar g (d * t) - Thesis.thetaStar g (d * (d * t))))
      have hn2 := norm_sub_le (Thesis.thetaStar g t) (Thesis.thetaStar g (d * t))
      have hn3 := norm_sub_le (Thesis.thetaStar g (d * t)) (Thesis.thetaStar g (d * (d * t)))
      rw [norm_mul, Complex.norm_of_nonneg (Idele.moduleCharacter_pos d).le] at hn1
      have htot : ‖Thesis.thetaStar g t - 1 * Thesis.thetaStar g (d * t) -
          (Idele.moduleCharacter d : ℂ) *
            (Thesis.thetaStar g (d * t) - 1 * Thesis.thetaStar g (d * (d * t)))‖ ≤
          ‖Thesis.thetaStar g t‖ + ‖Thesis.thetaStar g (d * t)‖ +
            Idele.moduleCharacter d * ‖Thesis.thetaStar g (d * t)‖ +
            Idele.moduleCharacter d * ‖Thesis.thetaStar g (d * (d * t))‖ := by
        simp only [one_mul]
        nlinarith [(Idele.moduleCharacter_pos d).le]
      nlinarith
    have hc_int : Integrable
        (fun t : Idele F =>
          ‖Thesis.Tate.centered (Thesis.thetaStar g) d t‖ * Idele.moduleCharacter t ^ r)
        (Idele.classSlice F) := by
      have hi_c := integrable_zetaCentered hg (1 : SphericalGrossenchar F) d (r : ℂ)
      refine hi_c.norm.congr (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [norm_mul, (1 : SphericalGrossenchar F).norm_zetaTwist, Complex.ofReal_re]
    refine ⟨hc_int, (integral_mono hc_int hmaj_int hpt).trans ?_⟩
    let q0 : Idele F → ℝ := fun t => ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r
    let q1 : Idele F → ℝ := fun t => ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r
    let q2 : Idele F → ℝ := fun t => ‖Thesis.thetaStar g ((d * d) * t)‖ * Idele.moduleCharacter t ^ r
    have hm1 : Integrable (fun t => q0 t + q1 t) (Idele.classSlice F) := hi0.add hi1
    have hm2 : Integrable (fun t => Idele.moduleCharacter d * q1 t) (Idele.classSlice F) :=
      hi1.const_mul _
    have hm12 : Integrable (fun t => (q0 t + q1 t) + Idele.moduleCharacter d * q1 t)
        (Idele.classSlice F) := hm1.add hm2
    have hm3 : Integrable (fun t => Idele.moduleCharacter d * q2 t) (Idele.classSlice F) :=
      hi2.const_mul _
    have hint_eq : ∫ t, maj t ∂Idele.classSlice F =
        (∫ t, q0 t ∂Idele.classSlice F) +
        (∫ t, q1 t ∂Idele.classSlice F) +
        Idele.moduleCharacter d * (∫ t, q1 t ∂Idele.classSlice F) +
        Idele.moduleCharacter d * (∫ t, q2 t ∂Idele.classSlice F) := by
      change (∫ t, ((q0 t + q1 t) + Idele.moduleCharacter d * q1 t) +
        Idele.moduleCharacter d * q2 t ∂Idele.classSlice F) = _
      rw [integral_add hm12 hm3, integral_add hm1 hm2, integral_add hi0 hi1,
        integral_const_mul, integral_const_mul]
    rw [hint_eq]
    dsimp only [q0, q1, q2] at he1 he2 ⊢
    rw [he1, he2]
    linarith
  let M3 : ℝ := ∫ t : Idele F, ‖Thesis.thetaStar f t‖ * Idele.moduleCharacter t ^ (3 : ℝ)
    ∂Idele.classSlice F
  let M4 : ℝ := ∫ t : Idele F, ‖Thesis.thetaStar (Thesis.hat f) t‖ * Idele.moduleCharacter t ^ (4 : ℝ)
    ∂Idele.classSlice F
  have hM3_nn : 0 ≤ M3 := integral_nonneg fun t =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _)
  have hM4_nn : 0 ≤ M4 := integral_nonneg fun t =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _)
  let C_zc : ℝ := 1 + 4 * M3 + 4 * Real.exp 8 * M4
  refine ⟨C_zc, by positivity, fun ψ {b} hb1 hbe {z} hzlo hzhi => ?_⟩
  have hr3 : (1 : ℝ) < 3 := by norm_num
  have hr4 : (1 : ℝ) < 4 := by norm_num
  obtain ⟨hi_pos_b, hle_pos_b⟩ := hcentered_r hf hr3 b
  obtain ⟨hi_hat_binv, hle_hat_binv⟩ := hcentered_r hf.hat hr4 b⁻¹
  have hpair := (hf.thetaStar_pair).centered b
  have hneg_eq :
      (fun t : Idele F =>
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (-(3 : ℝ))) =
      fun t : Idele F =>
        ‖Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) b⁻¹ t⁻¹‖ *
          Idele.moduleCharacter t⁻¹ ^ (4 : ℝ) := by
    funext t
    have hp := hpair t
    simp only [add_zero] at hp
    rw [hp, norm_mul, norm_inv, Complex.norm_of_nonneg (Idele.moduleCharacter_pos t).le,
      map_inv Idele.moduleCharacter,
      Real.inv_rpow (Idele.moduleCharacter_pos t).le,
      show (4 : ℝ) = 1 + 3 by norm_num,
      Real.rpow_add (Idele.moduleCharacter_pos t), Real.rpow_one, mul_inv_rev,
      Real.rpow_neg (Idele.moduleCharacter_pos t).le]
    ring
  let G_hat_c : Idele F → ℂ := fun t =>
    ((‖Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) b⁻¹ t‖ *
      Idele.moduleCharacter t ^ (4 : ℝ) : ℝ) : ℂ)
  have hp_hat : Idele.Periodic G_hat_c := by
    intro t x
    dsimp only [G_hat_c]
    have hper := periodic_centered_twist (Thesis.hat f) (1 : SphericalGrossenchar F) b⁻¹ (4 : ℂ) t x
    have hn := congrArg (fun w : ℂ => (‖w‖ : ℂ)) hper
    simpa [norm_mul, (1 : SphericalGrossenchar F).norm_zetaTwist] using hn
  have hi_neg_b : Integrable
      (fun t : Idele F =>
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (-(3 : ℝ)))
      (Idele.classSlice F) := by
    rw [hneg_eq]
    have hc_inv : Integrable (fun t => G_hat_c (t⁻¹)) (Idele.classSlice F) :=
      hp_hat.invert.1.mpr hi_hat_binv.ofReal
    refine (Complex.reCLM.integrable_comp hc_inv).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Function.comp_def, G_hat_c]
    rw [Complex.reCLM_apply, Complex.ofReal_re]
  have hint_neg_eq :
      (∫ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (-(3 : ℝ))
        ∂Idele.classSlice F) =
      ∫ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) b⁻¹ t‖ *
          Idele.moduleCharacter t ^ (4 : ℝ) ∂Idele.classSlice F := by
    rw [hneg_eq]
    have hG0_int : Integrable G_hat_c (Idele.classSlice F) := hi_hat_binv.ofReal
    have hc_inv : Integrable (fun t => G_hat_c (t⁻¹)) (Idele.classSlice F) :=
      hp_hat.invert.1.mpr hG0_int
    have hre1 := Complex.reCLM.integral_comp_comm hc_inv
    have hre2 := Complex.reCLM.integral_comp_comm hG0_int
    have hce : Complex.reCLM (∫ t : Idele F, G_hat_c (t⁻¹) ∂Idele.classSlice F) =
        Complex.reCLM (∫ t : Idele F, G_hat_c t ∂Idele.classSlice F) :=
      congrArg Complex.reCLM hp_hat.invert.2
    rw [← hre1, ← hre2] at hce
    simpa only [Function.comp_def, G_hat_c, Complex.reCLM_apply, Complex.ofReal_re] using hce
  have hle_int : ‖zetaCentered f ψ b z‖ ≤
      (∫ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (3 : ℝ)
        ∂Idele.classSlice F) +
      (∫ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (-(3 : ℝ))
        ∂Idele.classSlice F) := by
    unfold zetaCentered
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_add hi_pos_b hi_neg_b]
    refine integral_mono (integrable_zetaCentered hf ψ b z).norm (hi_pos_b.add hi_neg_b) fun t => ?_
    dsimp only
    rw [norm_mul, ψ.norm_zetaTwist, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have htp : 0 ≤ Idele.moduleCharacter t := (Idele.moduleCharacter_pos t).le
    rcases le_total 1 (Idele.moduleCharacter t) with ht | ht
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le ht hzhi)
        (Real.rpow_nonneg htp _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg htp _)
        (Real.rpow_le_rpow_of_exponent_ge (Idele.moduleCharacter_pos t) ht hzlo)
  have hcoef1 : 1 + Idele.moduleCharacter b ^ (-(3 : ℝ)) +
      Idele.moduleCharacter b * Idele.moduleCharacter b ^ (-(3 : ℝ)) +
      Idele.moduleCharacter b * Idele.moduleCharacter b ^ (-(2 * (3 : ℝ))) ≤ 4 := by
    have h1 : Idele.moduleCharacter b ^ (-(3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
    have h2 : Idele.moduleCharacter b * Idele.moduleCharacter b ^ (-(3 : ℝ)) ≤ 1 := by
      nth_rw 1 [← Real.rpow_one (Idele.moduleCharacter b)]
      rw [← Real.rpow_add (zero_lt_one.trans_le hb1)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
    have h3 : Idele.moduleCharacter b * Idele.moduleCharacter b ^ (-(2 * (3 : ℝ))) ≤ 1 := by
      nth_rw 1 [← Real.rpow_one (Idele.moduleCharacter b)]
      rw [← Real.rpow_add (zero_lt_one.trans_le hb1)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
    linarith
  have hcoef2 : 1 + Idele.moduleCharacter b⁻¹ ^ (-(4 : ℝ)) +
      Idele.moduleCharacter b⁻¹ * Idele.moduleCharacter b⁻¹ ^ (-(4 : ℝ)) +
      Idele.moduleCharacter b⁻¹ * Idele.moduleCharacter b⁻¹ ^ (-(2 * (4 : ℝ))) ≤
      4 * Real.exp 8 := by
    have hbp : 0 < Idele.moduleCharacter b := zero_lt_one.trans_le hb1
    have hexp_ge : ∀ α : ℝ, 0 ≤ α → α ≤ 8 → Idele.moduleCharacter b ^ α ≤ Real.exp 8 := by
      intro α hα0 hα8
      calc
        Idele.moduleCharacter b ^ α ≤ (Real.exp 1) ^ α :=
          Real.rpow_le_rpow hbp.le hbe hα0
        _ = Real.exp α := by rw [← Real.exp_mul, one_mul]
        _ ≤ Real.exp 8 := Real.exp_le_exp.mpr hα8
    have h1 : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
    have h2 : Idele.moduleCharacter b⁻¹ ^ (-(4 : ℝ)) ≤ Real.exp 8 := by
      rw [map_inv, Real.inv_rpow hbp.le, Real.rpow_neg hbp.le, inv_inv]
      exact hexp_ge 4 (by norm_num) (by norm_num)
    have h3 : Idele.moduleCharacter b⁻¹ * Idele.moduleCharacter b⁻¹ ^ (-(4 : ℝ)) ≤ Real.exp 8 := by
      nth_rw 1 [← Real.rpow_one (Idele.moduleCharacter b⁻¹)]
      rw [← Real.rpow_add (Idele.moduleCharacter_pos b⁻¹),
        map_inv, Real.inv_rpow hbp.le, show (1 : ℝ) + -4 = -3 by norm_num,
        Real.rpow_neg hbp.le, inv_inv]
      exact hexp_ge 3 (by norm_num) (by norm_num)
    have h4 : Idele.moduleCharacter b⁻¹ * Idele.moduleCharacter b⁻¹ ^ (-(2 * (4 : ℝ))) ≤
        Real.exp 8 := by
      nth_rw 1 [← Real.rpow_one (Idele.moduleCharacter b⁻¹)]
      rw [← Real.rpow_add (Idele.moduleCharacter_pos b⁻¹),
        map_inv, Real.inv_rpow hbp.le, show (1 : ℝ) + -(2 * 4) = -7 by norm_num,
        Real.rpow_neg hbp.le, inv_inv]
      exact hexp_ge 7 (by norm_num) (by norm_num)
    linarith
  rw [hint_neg_eq] at hle_int
  have hb_M3 : (∫ t : Idele F,
      ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (3 : ℝ)
      ∂Idele.classSlice F) ≤ 4 * M3 :=
    hle_pos_b.trans (mul_le_mul_of_nonneg_right hcoef1 hM3_nn)
  have hb_M4 : (∫ t : Idele F,
      ‖Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) b⁻¹ t‖ *
        Idele.moduleCharacter t ^ (4 : ℝ) ∂Idele.classSlice F) ≤ 4 * Real.exp 8 * M4 :=
    hle_hat_binv.trans (mul_le_mul_of_nonneg_right hcoef2 hM4_nn)
  dsimp only [C_zc]
  linarith

private lemma exists_single_inf_denom_ge_one (ψ : SphericalGrossenchar F)
    {z : ℂ} (him : ψ.archNorm + 4 ≤ |z.im|) :
    ∃ b : Idele F, Idele.moduleCharacter b ≠ 1 ∧
      1 ≤ Idele.moduleCharacter b ∧ Idele.moduleCharacter b ≤ Real.exp 1 ∧
      1 ≤ ‖ψ.denom b z‖ := by
  let w₀ : InfinitePlace F := Classical.arbitrary _
  let τ : ℝ := z.im + ψ.archFreq w₀
  have hτ_ge : 4 ≤ |τ| := by
    have h1 : |z.im| - |ψ.archFreq w₀| ≤ |z.im + ψ.archFreq w₀| := by
      have := abs_add_le (z.im + ψ.archFreq w₀) (-ψ.archFreq w₀)
      simpa using this
    linarith [ψ.abs_archFreq_le_archNorm w₀]
  have hτ_pos : 0 < |τ| := by linarith
  have hτ_ne : τ ≠ 0 := abs_pos.mp hτ_pos
  let c : ℝ := Real.pi / (2 * |τ|)
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity)]
    linarith [Real.pi_lt_four]
  obtain ⟨zu, hzu⟩ := posRealUnit_moduleCharacter w₀ c
  let b : Idele F := Idele.single (.inf w₀) zu
  have hmc_b : Idele.moduleCharacter b = Real.exp c := by
    rw [Idele.moduleCharacter_single, hzu]
  have hmc_ne : Idele.moduleCharacter b ≠ 1 := by
    rw [hmc_b]; exact (Real.one_lt_exp_iff.mpr hc_pos).ne'
  refine ⟨b, hmc_ne, by rw [hmc_b]; exact Real.one_le_exp hc_pos.le,
    by rw [hmc_b]; exact Real.exp_le_exp.mpr hc_le1, ?_⟩
  have hfac_ge1 : ∀ s : ℂ, s.im = z.im → 1 ≤ ‖1 - ψ.zetaTwist s b⁻¹‖ := by
    intro s hs_im
    have hmc_z : ((Place.inf w₀).moduleCharacter zu : ℂ) ≠ 0 := by
      rw [hzu]; exact_mod_cast (Real.exp_pos c).ne'
    have htw : ψ.zetaTwist s b⁻¹ =
        Complex.exp (-(c : ℂ) * (s + Complex.I * (ψ.archFreq w₀ : ℂ))) := by
      rw [map_inv, zetaTwist_apply, ψ.apply_single_inf', Idele.moduleCharacter_single,
        ← Complex.cpow_add _ _ hmc_z, add_comm, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero hmc_z,
        ← Complex.ofReal_log ((Place.inf w₀).moduleCharacter_pos zu).le,
        hzu, Real.log_exp]
      congr 1; ring
    have hre_zero : (ψ.zetaTwist s b⁻¹).re = 0 := by
      rw [htw, Complex.exp_re]
      have him_arg : (-(c : ℂ) * (s + Complex.I * (ψ.archFreq w₀ : ℂ))).im = -(c * τ) := by
        simp [τ, hs_im]
      rw [him_arg, Real.cos_neg]
      rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
      · have : c * τ = -(Real.pi / 2) := by
          dsimp [c]; rw [abs_of_neg hneg]; field_simp
        rw [this, Real.cos_neg, Real.cos_pi_div_two]; simp
      · have : c * τ = Real.pi / 2 := by
          dsimp [c]; rw [abs_of_pos hpos]; field_simp
        rw [this, Real.cos_pi_div_two]; simp
    have h1 : (1 : ℝ) = (1 - ψ.zetaTwist s b⁻¹).re := by
      rw [Complex.sub_re, Complex.one_re, hre_zero, sub_zero]
    exact h1.le.trans (Complex.re_le_norm _)
  rw [denom, norm_mul]
  exact one_le_mul_of_one_le_of_one_le (hfac_ge1 z rfl) (hfac_ge1 (z - 1) (by simp))

set_option maxHeartbeats 800000 in
/-- Zero-Stirling Phragmén–Lindelöf vertical-strip convexity bound for nontrivial spherical
Grossencharacters `ψ ≠ 1` with finite-unit kernel containing `H₀`. -/
theorem uniform_vertical_strip_convexity
    {H₀ : Subgroup (Idele F)}
    (hOpen : ∀ w : FinPlace F,
      IsOpen ((H₀.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)))
    (hCof : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).subgroup ≤ H₀.comap (Idele.single (.fin w)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ψ : SphericalGrossenchar F), ψ ≠ 1 → H₀ ≤ ψ.toHom.ker →
        ∀ {u : ℂ}, (-1 / 2 : ℝ) ≤ u.re → u.re ≤ 1 + ε →
          ‖ψ.L u‖ ≤ C * (2 + |u.im| + ψ.archNorm) ^
            ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε)) := by
  obtain ⟨C_left, hC_left_pos, hC_left⟩ := exists_norm_L_neg_half_le hOpen hCof
  let C_right : ℝ := ((1 : SphericalGrossenchar F).L ((1 + ε : ℝ) : ℂ)).re
  have hC_right_pos : 0 < C_right :=
    (L_one_real_pos (F := F) (by linarith : 1 < 1 + ε)).2
  let d : ℝ := (Module.finrank ℚ F : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  let W : ℝ := 3 / 2 + ε
  have hW_pos : 0 < W := by dsimp [W]; linarith
  let C : ℝ := max (C_right * Real.exp (W ^ 2))
    (C_left * Real.exp (W ^ 2 + d ^ 2 / 4))
  have hC_pos : 0 < C := lt_max_of_lt_left (mul_pos hC_right_pos (Real.exp_pos _))
  refine ⟨C, hC_pos, fun ψ hψ hker {u} hulo huhi => ?_⟩
  let a : ℝ := -1 / 2
  let b : ℝ := 1 + ε
  have hba : b - a = W := by dsimp [a, b, W]; ring
  let M₀ : ℝ := 2 + |u.im| + ψ.archNorm
  have hM₀_ge2 : 2 ≤ M₀ := by dsimp [M₀]; linarith [abs_nonneg u.im, ψ.archNorm_nonneg]
  have hM₀_pos : 0 < M₀ := by linarith
  let lam : ℝ := d * Real.log M₀ / W
  have hlam_nn : 0 ≤ lam :=
    div_nonneg (mul_nonneg hd_nn (Real.log_nonneg (by linarith))) hW_pos.le
  let f : ℂ → ℂ := fun z =>
    ψ.L z * Complex.exp ((z - u) ^ 2) * Complex.exp ((lam : ℂ) * (z - (b : ℂ)))
  have hf_diff : Differentiable ℂ f :=
    ((ψ.differentiable_L_of_ne_one hψ).mul
      (((differentiable_id.sub_const u).pow 2).cexp)).mul
      (((differentiable_id.sub_const (b : ℂ)).const_mul (lam : ℂ)).cexp)
  have hB : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, by rw [hba]; exact div_pos Real.pi_pos hW_pos, 0, ?_⟩
    obtain ⟨C_arch, B_arch, hCa_pos, hBa_pos, hArch⟩ := exists_norm_invArch_strip_le ψ
    obtain ⟨C_zc, hCzc_pos, hZc⟩ := exists_norm_zetaCentered_strip_le ψ.test_standard
    let K_bound : ℝ := C_arch * C_zc *
      Real.exp (W ^ 2 + B_arch * |u.im| + B_arch ^ 2 / 4)
    refine Asymptotics.IsBigO.of_bound K_bound ?_
    have hev_im : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop,
        ψ.archNorm + 4 ≤ |z.im| :=
      Filter.preimage_mem_comap (Filter.Ici_mem_atTop (ψ.archNorm + 4))
    filter_upwards [Filter.mem_inf_of_left hev_im,
      Filter.mem_inf_of_right (Filter.mem_principal_self (Complex.re ⁻¹' Ioo a b))]
      with z him hstrip
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    have hz_lo : (-1 / 2 : ℝ) ≤ z.re := hstrip.1.le
    have hz_hi : z.re ≤ 1 + ε := hstrip.2.le
    obtain ⟨bz, hbz_ne, hbz1, hbze, hden_ge⟩ := exists_single_inf_denom_ge_one ψ him
    have hden_ne : ψ.denom bz z ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    have hL_val := ψ.L_eq_zetaCentered_of_ne_one hψ hbz_ne hden_ne
    have hL_le : ‖ψ.L z‖ ≤ C_arch * C_zc * Real.exp (B_arch * |z.im|) := by
      rw [hL_val, norm_mul, norm_div]
      have h1 : ‖ψ.invArch z‖ ≤ C_arch * Real.exp (B_arch * |z.im|) :=
        hArch hz_lo (by linarith) (by linarith)
      have h2 : ‖zetaCentered ψ.standard ψ bz z‖ / ‖ψ.denom bz z‖ ≤ C_zc :=
        (div_le_self (norm_nonneg _) hden_ge).trans
          (hZc ψ hbz1 hbze (by linarith) (by linarith))
      calc
        ‖ψ.invArch z‖ * (‖zetaCentered ψ.standard ψ bz z‖ / ‖ψ.denom bz z‖) ≤
            (C_arch * Real.exp (B_arch * |z.im|)) * C_zc :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = C_arch * C_zc * Real.exp (B_arch * |z.im|) := by ring
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      have : ((lam : ℂ) * (z - (b : ℂ))).re = lam * (z.re - b) := by simp
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hlam_nn (by dsimp [b]; linarith)
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq]
      have hdiff_le : |z.re - u.re| ≤ W := by
        rw [abs_le]; dsimp [W] at *; constructor <;> linarith
      have hsq_le : (z.re - u.re) ^ 2 ≤ W ^ 2 := by
        nlinarith [abs_le.mp hdiff_le, hW_pos]
      linarith
    dsimp only [f]
    rw [norm_mul, norm_mul]
    calc
      ‖ψ.L z‖ * ‖Complex.exp ((z - u) ^ 2)‖ * ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ ≤
          (C_arch * C_zc * Real.exp (B_arch * |z.im|)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * 1 := by
        refine mul_le_mul (mul_le_mul hL_le hexp_gauss (norm_nonneg _) (by positivity))
          hexp_lam (norm_nonneg _) (by positivity)
      _ = C_arch * C_zc * Real.exp (B_arch * |z.im| + (W ^ 2 - (z.im - u.im) ^ 2)) := by
        rw [mul_one, mul_assoc (C_arch * C_zc), ← Real.exp_add]
      _ ≤ K_bound := by
        dsimp only [K_bound]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have htri : |z.im| ≤ |z.im - u.im| + |u.im| := by
          simpa using abs_add_le (z.im - u.im) u.im
        have hsq_nn : 0 ≤ (|z.im - u.im| - B_arch / 2) ^ 2 := sq_nonneg _
        have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
        nlinarith
  have hle_a : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ C := by
    intro z hza
    dsimp only [f]
    rw [norm_mul, norm_mul]
    have hL := hC_left ψ hker hza
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ = M₀ ^ (-d) := by
      rw [Complex.norm_exp]
      have hre : ((lam : ℂ) * (z - (b : ℂ))).re = -d * Real.log M₀ := by
        have h1 : ((lam : ℂ) * (z - (b : ℂ))).re = lam * (z.re - b) := by simp
        rw [h1, hza, show a - b = -W by dsimp [a, b, W]; ring]
        dsimp [lam]
        field_simp [hW_pos.ne']
      rw [hre, Real.rpow_def_of_pos hM₀_pos]
      congr 1; ring
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq, hza]
      have hdiff_le : |a - u.re| ≤ W := by
        rw [abs_le]; dsimp [a, W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos]
    have hbase_ratio : (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) * M₀ ^ (-d) ≤
        Real.exp (d * |z.im - u.im|) := by
      rw [← Real.rpow_natCast (2 + |z.im| + ψ.archNorm)]
      change (2 + |z.im| + ψ.archNorm) ^ d * M₀ ^ (-d) ≤ _
      rw [Real.rpow_neg hM₀_pos.le, ← div_eq_mul_inv,
        ← Real.div_rpow (by linarith [abs_nonneg z.im, ψ.archNorm_nonneg]) hM₀_pos.le]
      have hquot : (2 + |z.im| + ψ.archNorm) / M₀ ≤ 1 + |z.im - u.im| := by
        rw [div_le_iff₀ hM₀_pos]
        have htri : |z.im| ≤ |u.im| + |z.im - u.im| := by
          have := abs_add_le u.im (z.im - u.im); simpa using this
        dsimp [M₀] at *
        nlinarith [abs_nonneg (z.im - u.im)]
      calc
        ((2 + |z.im| + ψ.archNorm) / M₀) ^ d ≤ (1 + |z.im - u.im|) ^ d :=
          Real.rpow_le_rpow
            (div_nonneg (by linarith [abs_nonneg z.im, ψ.archNorm_nonneg]) hM₀_pos.le)
            hquot hd_nn
        _ ≤ (Real.exp |z.im - u.im|) ^ d :=
          Real.rpow_le_rpow (by linarith [abs_nonneg (z.im - u.im)])
            (by linarith [Real.add_one_le_exp |z.im - u.im|]) hd_nn
        _ = Real.exp (d * |z.im - u.im|) := by
          rw [← Real.exp_mul, mul_comm]
    rw [hexp_lam]
    calc
      ‖ψ.L z‖ * ‖Complex.exp ((z - u) ^ 2)‖ * M₀ ^ (-d) ≤
          (C_left * (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * M₀ ^ (-d) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul hL hexp_gauss (norm_nonneg _)
            (mul_nonneg hC_left_pos.le
              (pow_nonneg (by linarith [abs_nonneg z.im, ψ.archNorm_nonneg]) _)))
          (Real.rpow_nonneg hM₀_pos.le _)
      _ = C_left * (((2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) * M₀ ^ (-d)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2)) := by ring
      _ ≤ C_left * (Real.exp (d * |z.im - u.im|) * Real.exp (W ^ 2 - (z.im - u.im) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbase_ratio (Real.exp_pos _).le) hC_left_pos.le
      _ = C_left * Real.exp (d * |z.im - u.im| + (W ^ 2 - (z.im - u.im) ^ 2)) := by
        rw [← Real.exp_add]
      _ ≤ C_left * Real.exp (W ^ 2 + d ^ 2 / 4) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_left_pos.le
        have hsq_nn : 0 ≤ (|z.im - u.im| - d / 2) ^ 2 := sq_nonneg _
        have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
        nlinarith
      _ ≤ C := le_max_right _ _
  have hle_b : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ C := by
    intro z hzb
    dsimp only [f]
    rw [norm_mul, norm_mul]
    have hL : ‖ψ.L z‖ ≤ C_right :=
      ψ.norm_L_le_of_re_ge (by linarith [show b = 1 + ε from rfl]) (by rw [hzb])
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have : ((lam : ℂ) * (z - (b : ℂ))).re = 0 := by simp [hzb]
      rw [this, Real.exp_zero]
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤ Real.exp (W ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq, hzb]
      have hdiff_le : |b - u.re| ≤ W := by
        rw [abs_le]; dsimp [b, W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos, sq_nonneg (z.im - u.im)]
    rw [hexp_lam, mul_one]
    exact (mul_le_mul hL hexp_gauss (norm_nonneg _) hC_right_pos.le).trans (le_max_left _ _)
  have hfu : ‖f u‖ ≤ C :=
    PhragmenLindelof.vertical_strip hf_diff.diffContOnCl hB hle_a hle_b hulo huhi
  have hfu_eq : ‖f u‖ = ‖ψ.L u‖ * M₀ ^ (-(d * (1 + ε - u.re) / W)) := by
    dsimp only [f]
    rw [sub_self, zero_pow two_ne_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp]
    have hre : ((lam : ℂ) * (u - (b : ℂ))).re = -(d * (1 + ε - u.re) / W) * Real.log M₀ := by
      have h1 : ((lam : ℂ) * (u - (b : ℂ))).re = lam * (u.re - b) := by simp
      rw [h1]
      dsimp [lam, b]
      ring
    rw [hre, Real.rpow_def_of_pos hM₀_pos]
    congr 2; ring
  rw [hfu_eq] at hfu
  have hrpow_pos : 0 < M₀ ^ (d * (1 + ε - u.re) / W) := Real.rpow_pos_of_pos hM₀_pos _
  have hmul := mul_le_mul_of_nonneg_right hfu hrpow_pos.le
  rw [mul_assoc, ← Real.rpow_add hM₀_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact hmul

set_option maxHeartbeats 800000 in
/-- Zero-Stirling Phragmén–Lindelöf vertical-strip convexity bound for the entire pole-removed
Dedekind zeta function `poleRemovedL1 F`. -/
theorem poleRemovedL1_vertical_strip_convexity {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {u : ℂ}, (-1 / 2 : ℝ) ≤ u.re → u.re ≤ 1 + ε →
        ‖poleRemovedL1 F u‖ ≤ C₁ * (2 + |u.im|) *
          (2 + |u.im|) ^ ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε)) := by
  let H_triv : Subgroup (Idele F) := ⊤
  have hOpen_top : ∀ w : FinPlace F,
      IsOpen ((H_triv.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)) :=
    fun _ => by change IsOpen (Set.univ : Set _); exact isOpen_univ
  have hCof_top : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).subgroup ≤ H_triv.comap (Idele.single (.fin w)) :=
    Eventually.of_forall fun _ _ _ => trivial
  obtain ⟨C_left, hC_left_pos, hC_left⟩ := exists_norm_L_neg_half_le hOpen_top hCof_top
  let C_right : ℝ := ((1 : SphericalGrossenchar F).L ((1 + ε : ℝ) : ℂ)).re
  have hC_right_pos : 0 < C_right :=
    (L_one_real_pos (F := F) (by linarith : 1 < 1 + ε)).2
  let d : ℝ := (Module.finrank ℚ F : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  let W : ℝ := 3 / 2 + ε
  have hW_pos : 0 < W := by dsimp [W]; linarith
  let C₁ : ℝ := max (C_right * Real.exp (W ^ 2 + 1 / 4))
    (C_left * Real.exp (W ^ 2 + (d + 1) ^ 2 / 4))
  have hC₁_pos : 0 < C₁ := lt_max_of_lt_left (mul_pos hC_right_pos (Real.exp_pos _))
  refine ⟨C₁, hC₁_pos, fun {u} hulo huhi => ?_⟩
  let a : ℝ := -1 / 2
  let b : ℝ := 1 + ε
  have hba : b - a = W := by dsimp [a, b, W]; ring
  have harch1 : (1 : SphericalGrossenchar F).archNorm = 0 := by
    unfold archNorm
    apply le_antisymm
    · exact sup'_le _ _ fun w _ => by simp
    · exact (1 : SphericalGrossenchar F).archNorm_nonneg
  let M₀ : ℝ := 2 + |u.im|
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [abs_nonneg u.im]
  let lam : ℝ := d * Real.log M₀ / W
  have hlam_nn : 0 ≤ lam :=
    div_nonneg (mul_nonneg hd_nn (Real.log_nonneg (by dsimp [M₀]; linarith [abs_nonneg u.im]))) hW_pos.le
  let f : ℂ → ℂ := fun z =>
    poleRemovedL1 F z * Complex.exp ((z - u) ^ 2) * Complex.exp ((lam : ℂ) * (z - (b : ℂ)))
  have hf_diff : Differentiable ℂ f :=
    ((differentiable_poleRemovedL1 (F := F)).mul
      (((differentiable_id.sub_const u).pow 2).cexp)).mul
      (((differentiable_id.sub_const (b : ℂ)).const_mul (lam : ℂ)).cexp)
  have hnorm_z_sub_one : ∀ {z : ℂ}, (-1 / 2 : ℝ) ≤ z.re → z.re ≤ 1 + ε →
      ‖z - 1‖ ≤ M₀ * Real.exp |z.im - u.im| := by
    intro z h1 h2
    have hn1 : ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im (z - 1)
    have hn2 : |(z - 1).re| ≤ 2 := by
      rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
    have hn3 : |(z - 1).im| = |z.im| := by simp
    have htri : |z.im| ≤ |u.im| + |z.im - u.im| := by
      have := abs_add_le u.im (z.im - u.im); simpa using this
    have h4 : ‖z - 1‖ ≤ M₀ * (1 + |z.im - u.im|) := by
      dsimp [M₀]; nlinarith [abs_nonneg (z.im - u.im), abs_nonneg u.im]
    exact h4.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp |z.im - u.im|]) hM₀_pos.le)
  have hB : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, by rw [hba]; exact div_pos Real.pi_pos hW_pos, 0, ?_⟩
    obtain ⟨C_arch, B_arch, hCa_pos, hBa_pos, hArch⟩ :=
      exists_norm_invArch_strip_le (1 : SphericalGrossenchar F)
    obtain ⟨C_zc, hCzc_pos, hZc⟩ :=
      exists_norm_zetaCentered_strip_le (1 : SphericalGrossenchar F).test_standard
    let B' : ℝ := B_arch + 1
    let K_bound : ℝ := C_arch * C_zc * M₀ *
      Real.exp (W ^ 2 + B' * |u.im| + B' ^ 2 / 4)
    refine Asymptotics.IsBigO.of_bound K_bound ?_
    have hev_im : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop,
        (1 : SphericalGrossenchar F).archNorm + 4 ≤ |z.im| :=
      Filter.preimage_mem_comap (Filter.Ici_mem_atTop ((1 : SphericalGrossenchar F).archNorm + 4))
    filter_upwards [Filter.mem_inf_of_left hev_im,
      Filter.mem_inf_of_right (Filter.mem_principal_self (Complex.re ⁻¹' Ioo a b))]
      with z him hstrip
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    have hz_lo : (-1 / 2 : ℝ) ≤ z.re := hstrip.1.le
    have hz_hi : z.re ≤ 1 + ε := hstrip.2.le
    have hz_ne1 : z ≠ 1 := fun h1 => by
      rw [h1, Complex.one_im, abs_zero, harch1, zero_add] at him; linarith
    have hz_ne0 : z ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_im, abs_zero, harch1, zero_add] at him; linarith
    obtain ⟨bz, hbz_ne, hbz1, hbze, hden_ge⟩ :=
      exists_single_inf_denom_ge_one (1 : SphericalGrossenchar F) him
    have hden_ne : (1 : SphericalGrossenchar F).denom bz z ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    have hL_val := (1 : SphericalGrossenchar F).L_eq_zetaCentered hbz_ne
      (fun _ => ⟨hz_ne0, hz_ne1⟩) hden_ne
    have hL_le : ‖(1 : SphericalGrossenchar F).L z‖ ≤ C_arch * C_zc * Real.exp (B_arch * |z.im|) := by
      rw [hL_val, norm_mul, norm_div]
      have h1 : ‖(1 : SphericalGrossenchar F).invArch z‖ ≤ C_arch * Real.exp (B_arch * |z.im|) :=
        hArch hz_lo (by linarith) (by linarith)
      have h2 : ‖zetaCentered (1 : SphericalGrossenchar F).standard 1 bz z‖ /
          ‖(1 : SphericalGrossenchar F).denom bz z‖ ≤ C_zc :=
        (div_le_self (norm_nonneg _) hden_ge).trans
          (hZc 1 hbz1 hbze (by linarith) (by linarith))
      calc
        ‖(1 : SphericalGrossenchar F).invArch z‖ *
          (‖zetaCentered (1 : SphericalGrossenchar F).standard 1 bz z‖ /
            ‖(1 : SphericalGrossenchar F).denom bz z‖) ≤
            (C_arch * Real.exp (B_arch * |z.im|)) * C_zc :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = C_arch * C_zc * Real.exp (B_arch * |z.im|) := by ring
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      have : ((lam : ℂ) * (z - (b : ℂ))).re = lam * (z.re - b) := by simp
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hlam_nn (by dsimp [b]; linarith)
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq]
      have hdiff_le : |z.re - u.re| ≤ W := by
        rw [abs_le]; dsimp [W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos]
    dsimp only [f]
    rw [poleRemovedL1_eq_of_ne_one hz_ne1, norm_mul, norm_mul, norm_mul]
    calc
      ‖z - 1‖ * ‖(1 : SphericalGrossenchar F).L z‖ *
        ‖Complex.exp ((z - u) ^ 2)‖ * ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ ≤
          (M₀ * Real.exp |z.im - u.im|) *
            (C_arch * C_zc * Real.exp (B_arch * |z.im|)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * 1 := by
        refine mul_le_mul
          (mul_le_mul
            (mul_le_mul (hnorm_z_sub_one hz_lo hz_hi) hL_le (norm_nonneg _) (by positivity))
            hexp_gauss (norm_nonneg _) (by positivity))
          hexp_lam (norm_nonneg _) (by positivity)
      _ = C_arch * C_zc * M₀ *
          Real.exp (|z.im - u.im| + B_arch * |z.im| + (W ^ 2 - (z.im - u.im) ^ 2)) := by
        have : (M₀ * Real.exp |z.im - u.im|) *
            (C_arch * C_zc * Real.exp (B_arch * |z.im|)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * 1 =
            C_arch * C_zc * M₀ *
              (Real.exp |z.im - u.im| * Real.exp (B_arch * |z.im|) *
                Real.exp (W ^ 2 - (z.im - u.im) ^ 2)) := by ring
        rw [this, ← Real.exp_add, ← Real.exp_add]
      _ ≤ K_bound := by
        dsimp only [K_bound, B']
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have htri : |z.im| ≤ |z.im - u.im| + |u.im| := by
          simpa using abs_add_le (z.im - u.im) u.im
        have hsq_nn : 0 ≤ (|z.im - u.im| - (B_arch + 1) / 2) ^ 2 := sq_nonneg _
        have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
        nlinarith [abs_nonneg u.im]
  have hle_a : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ C₁ * M₀ := by
    intro z hza
    have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1] at hza; norm_num [a] at hza
    dsimp only [f]
    rw [poleRemovedL1_eq_of_ne_one hz_ne1, norm_mul, norm_mul, norm_mul]
    have hL := hC_left 1 (fun _ _ => rfl) hza
    rw [harch1, add_zero] at hL
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ = M₀ ^ (-d) := by
      rw [Complex.norm_exp]
      have hre : ((lam : ℂ) * (z - (b : ℂ))).re = -d * Real.log M₀ := by
        have h1 : ((lam : ℂ) * (z - (b : ℂ))).re = lam * (z.re - b) := by simp
        rw [h1, hza, show a - b = -W by dsimp [a, b, W]; ring]
        dsimp [lam]; field_simp [hW_pos.ne']
      rw [hre, Real.rpow_def_of_pos hM₀_pos]; congr 1; ring
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq, hza]
      have hdiff_le : |a - u.re| ≤ W := by
        rw [abs_le]; dsimp [a, W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos]
    have hbase_ratio : (2 + |z.im|) ^ (Module.finrank ℚ F) * M₀ ^ (-d) ≤
        Real.exp (d * |z.im - u.im|) := by
      rw [← Real.rpow_natCast (2 + |z.im|)]
      change (2 + |z.im|) ^ d * M₀ ^ (-d) ≤ _
      rw [Real.rpow_neg hM₀_pos.le, ← div_eq_mul_inv,
        ← Real.div_rpow (by linarith [abs_nonneg z.im]) hM₀_pos.le]
      have hquot : (2 + |z.im|) / M₀ ≤ 1 + |z.im - u.im| := by
        rw [div_le_iff₀ hM₀_pos]
        have htri : |z.im| ≤ |u.im| + |z.im - u.im| := by
          have := abs_add_le u.im (z.im - u.im); simpa using this
        dsimp [M₀] at *; nlinarith [abs_nonneg (z.im - u.im), abs_nonneg u.im]
      calc
        ((2 + |z.im|) / M₀) ^ d ≤ (1 + |z.im - u.im|) ^ d :=
          Real.rpow_le_rpow (div_nonneg (by linarith [abs_nonneg z.im]) hM₀_pos.le) hquot hd_nn
        _ ≤ (Real.exp |z.im - u.im|) ^ d :=
          Real.rpow_le_rpow (by linarith [abs_nonneg (z.im - u.im)])
            (by linarith [Real.add_one_le_exp |z.im - u.im|]) hd_nn
        _ = Real.exp (d * |z.im - u.im|) := by rw [← Real.exp_mul, mul_comm]
    rw [hexp_lam]
    calc
      ‖z - 1‖ * ‖(1 : SphericalGrossenchar F).L z‖ * ‖Complex.exp ((z - u) ^ 2)‖ * M₀ ^ (-d) ≤
          (M₀ * Real.exp |z.im - u.im|) * (C_left * (2 + |z.im|) ^ (Module.finrank ℚ F)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * M₀ ^ (-d) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul (hnorm_z_sub_one (by rw [hza]) (by rw [hza]; dsimp [a]; linarith))
              hL (norm_nonneg _) (mul_nonneg hM₀_pos.le (Real.exp_pos _).le))
            hexp_gauss (norm_nonneg _)
            (mul_nonneg (mul_nonneg hM₀_pos.le (Real.exp_pos _).le)
              (mul_nonneg hC_left_pos.le (pow_nonneg (by linarith [abs_nonneg z.im]) _))))
          (Real.rpow_nonneg hM₀_pos.le _)
      _ = C_left * M₀ * (((2 + |z.im|) ^ (Module.finrank ℚ F) * M₀ ^ (-d)) *
            (Real.exp |z.im - u.im| * Real.exp (W ^ 2 - (z.im - u.im) ^ 2))) := by ring
      _ ≤ C_left * M₀ * (Real.exp (d * |z.im - u.im|) *
            (Real.exp |z.im - u.im| * Real.exp (W ^ 2 - (z.im - u.im) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbase_ratio (by positivity))
          (mul_nonneg hC_left_pos.le hM₀_pos.le)
      _ = C_left * M₀ * Real.exp ((d + 1) * |z.im - u.im| + (W ^ 2 - (z.im - u.im) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ C_left * Real.exp (W ^ 2 + (d + 1) ^ 2 / 4) * M₀ := by
        have hexp_le : Real.exp ((d + 1) * |z.im - u.im| + (W ^ 2 - (z.im - u.im) ^ 2)) ≤
            Real.exp (W ^ 2 + (d + 1) ^ 2 / 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq_nn : 0 ≤ (|z.im - u.im| - (d + 1) / 2) ^ 2 := sq_nonneg _
          have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
          nlinarith
        calc
          C_left * M₀ * Real.exp ((d + 1) * |z.im - u.im| + (W ^ 2 - (z.im - u.im) ^ 2)) ≤
              C_left * M₀ * Real.exp (W ^ 2 + (d + 1) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC_left_pos.le hM₀_pos.le)
          _ = C_left * Real.exp (W ^ 2 + (d + 1) ^ 2 / 4) * M₀ := by ring
      _ ≤ C₁ * M₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀_pos.le
  have hle_b : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ C₁ * M₀ := by
    intro z hzb
    have hz_ne1 : z ≠ 1 := fun h1 => by
      have : z.re = 1 := by rw [h1, Complex.one_re]
      linarith [show b = 1 + ε from rfl]
    dsimp only [f]
    rw [poleRemovedL1_eq_of_ne_one hz_ne1, norm_mul, norm_mul, norm_mul]
    have hL : ‖(1 : SphericalGrossenchar F).L z‖ ≤ C_right :=
      (1 : SphericalGrossenchar F).norm_L_le_of_re_ge
        (by linarith [show b = 1 + ε from rfl]) (by rw [hzb])
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have : ((lam : ℂ) * (z - (b : ℂ))).re = 0 := by simp [hzb]
      rw [this, Real.exp_zero]
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq, hzb]
      have hdiff_le : |b - u.re| ≤ W := by
        rw [abs_le]; dsimp [b, W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos]
    rw [hexp_lam, mul_one]
    calc
      ‖z - 1‖ * ‖(1 : SphericalGrossenchar F).L z‖ * ‖Complex.exp ((z - u) ^ 2)‖ ≤
          (M₀ * Real.exp |z.im - u.im|) * C_right * Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
        refine mul_le_mul
          (mul_le_mul
            (hnorm_z_sub_one (by rw [hzb]; linarith [show b = 1 + ε from rfl]) (by rw [hzb]))
            hL (norm_nonneg _) (mul_nonneg hM₀_pos.le (Real.exp_pos _).le))
          hexp_gauss (norm_nonneg _)
          (mul_nonneg (mul_nonneg hM₀_pos.le (Real.exp_pos _).le) hC_right_pos.le)
      _ = C_right * (Real.exp |z.im - u.im| * Real.exp (W ^ 2 - (z.im - u.im) ^ 2)) * M₀ := by ring
      _ ≤ C_right * Real.exp (W ^ 2 + 1 / 4) * M₀ := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_right_pos.le) hM₀_pos.le
        have hsq_nn : 0 ≤ (|z.im - u.im| - 1 / 2) ^ 2 := sq_nonneg _
        have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
        nlinarith
      _ ≤ C₁ * M₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀_pos.le
  have hfu : ‖f u‖ ≤ C₁ * M₀ :=
    PhragmenLindelof.vertical_strip hf_diff.diffContOnCl hB hle_a hle_b hulo huhi
  have hfu_eq : ‖f u‖ = ‖poleRemovedL1 F u‖ * M₀ ^ (-(d * (1 + ε - u.re) / W)) := by
    dsimp only [f]
    rw [sub_self, zero_pow two_ne_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp]
    have hre : ((lam : ℂ) * (u - (b : ℂ))).re = -(d * (1 + ε - u.re) / W) * Real.log M₀ := by
      have h1 : ((lam : ℂ) * (u - (b : ℂ))).re = lam * (u.re - b) := by simp
      rw [h1]; dsimp [lam, b]; ring
    rw [hre, Real.rpow_def_of_pos hM₀_pos]; congr 2; ring
  rw [hfu_eq] at hfu
  have hrpow_pos : 0 < M₀ ^ (d * (1 + ε - u.re) / W) := Real.rpow_pos_of_pos hM₀_pos _
  have hmul := mul_le_mul_of_nonneg_right hfu hrpow_pos.le
  rw [mul_assoc, ← Real.rpow_add hM₀_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact hmul

/-- Unified vertical-strip convexity bound holding simultaneously for ALL characters `ψ` with
`H₀ ≤ ψ.toHom.ker` (both nontrivial `ψ ≠ 1` and trivial `ψ = 1` outside the `η`-ball around `1`). -/
theorem uniform_L_vertical_strip_convexity
    {H₀ : Subgroup (Idele F)}
    (hOpen : ∀ w : FinPlace F,
      IsOpen ((H₀.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)))
    (hCof : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).subgroup ≤ H₀.comap (Idele.single (.fin w)))
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ψ : SphericalGrossenchar F), H₀ ≤ ψ.toHom.ker →
        ∀ {u : ℂ}, (-1 / 2 : ℝ) ≤ u.re → u.re ≤ 1 + ε →
          (ψ = 1 → η ≤ ‖u - 1‖) →
          ‖ψ.L u‖ ≤ C * (2 + |u.im| + ψ.archNorm) ^
            ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε)) := by
  obtain ⟨C_nt, hCnt_pos, hCnt⟩ := uniform_vertical_strip_convexity hOpen hCof hε0 hε1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := poleRemovedL1_vertical_strip_convexity (F := F) hε0 hε1
  refine ⟨max C_nt (C₁ * (2 / η + 1)), lt_max_of_lt_left hCnt_pos,
    fun ψ hker {u} hulo huhi hdist => ?_⟩
  by_cases h1 : ψ = 1
  · subst h1
    have hη_le : η ≤ ‖u - 1‖ := hdist rfl
    have hu_ne1 : u ≠ 1 := sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith))
    have hp := hC₁ hulo huhi
    rw [poleRemovedL1_eq_of_ne_one hu_ne1, norm_mul] at hp
    have harch0 : (1 : SphericalGrossenchar F).archNorm = 0 := by
      unfold archNorm
      exact le_antisymm (sup'_le _ _ fun _ _ => by simp)
        (1 : SphericalGrossenchar F).archNorm_nonneg
    rw [harch0, add_zero]
    have hratio : 2 + |u.im| ≤ (2 / η + 1) * ‖u - 1‖ := by
      have him_le : |u.im| ≤ ‖u - 1‖ := by simpa using Complex.abs_im_le_norm (u - 1)
      have h2_le : 2 ≤ (2 / η) * ‖u - 1‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη0]; linarith
      linarith
    have hnorm_pos : 0 < ‖u - 1‖ := lt_of_lt_of_le hη0 hη_le
    have hdiv : ‖(1 : SphericalGrossenchar F).L u‖ ≤
        (C₁ * (2 / η + 1)) * (2 + |u.im|) ^
          ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε)) := by
      rw [← mul_le_mul_iff_right₀ hnorm_pos]
      calc
        ‖u - 1‖ * ‖(1 : SphericalGrossenchar F).L u‖ ≤
            C₁ * (2 + |u.im|) * (2 + |u.im|) ^
              ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε)) := hp
        _ ≤ C₁ * ((2 / η + 1) * ‖u - 1‖) * (2 + |u.im|) ^
              ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio hC₁_pos.le)
            (Real.rpow_nonneg (by linarith [abs_nonneg u.im]) _)
        _ = ‖u - 1‖ * ((C₁ * (2 / η + 1)) * (2 + |u.im|) ^
              ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε))) := by ring
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by linarith [abs_nonneg u.im]) _))
  · exact (hCnt ψ h1 hker hulo huhi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith [abs_nonneg u.im, ψ.archNorm_nonneg]) _))

end SphericalGrossenchar
end SphericalGrossencharBase

section OrbitGrossencharPullback

set_option linter.unusedSectionVars false

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E]

/-- Equivalence between infinite places of `L` above `u : InfinitePlace F` and `Place.Above`
over `Place.inf u`. -/
def infAboveEquiv {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
    (i : F →+* L) (u : InfinitePlace F) :
    {w : InfinitePlace L // w.comap i = u} ≃ Place.Above i (.inf u) :=
  Equiv.ofBijective (fun w => ⟨.inf w.1, by rw [Place.comap_inf, w.2]⟩)
    ⟨fun _ _ h => Subtype.ext (Place.inf.inj (congrArg Subtype.val h)), by
      rintro ⟨z | z, h⟩
      · exact ⟨⟨z, Place.inf.inj h⟩, rfl⟩
      · cases h⟩

instance {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
    (i : F →+* L) (u : InfinitePlace F) :
    Fintype {w : InfinitePlace L // w.comap i = u} :=
  Fintype.ofEquiv _ (infAboveEquiv i u).symm

/-- Pullback `χ ∘ Φ_o` of a spherical Grossencharacter `χ` on `E` along the Galois orbit idele
transfer `ideleTransfer o : Idele (orbitField K E o) →* Idele E`. -/
def pullbackOrbitChar {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (χ : SphericalGrossenchar E) : SphericalGrossenchar (orbitField K E o) where
  toHom := χ.toHom.comp (ideleTransfer o)
  continuous_toHom := χ.continuous.comp (continuous_ideleTransfer o)
  norm_eq_one α := χ.norm_apply (ideleTransfer o α)
  map_diag x := by
    change χ (ideleTransfer o (Idele.diag x)) = 1
    obtain ⟨y, hy⟩ := ideleTransfer_diag o x
    rw [hy, χ.apply_diag]
  archFreq u :=
    ∑ q : Gal(E/K) ⧸ orbitStab o, (orbitCosetWeight o q : ℝ) *
      ∑ w : {w : InfinitePlace E // w.comap (algebraMap (orbitField K E o) E) = u},
        (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) *
          χ.archFreq ((Quotient.out q) • w.1)
  sum_deg_archFreq := by
    let i := algebraMap (orbitField K E o) E
    have hswap :
        ∑ u : InfinitePlace (orbitField K E o), ((Place.inf u).deg : ℝ) *
          (∑ q : Gal(E/K) ⧸ orbitStab o, (orbitCosetWeight o q : ℝ) *
            ∑ w : {w : InfinitePlace E // w.comap i = u},
              (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) *
                χ.archFreq ((Quotient.out q) • w.1)) =
        ∑ q : Gal(E/K) ⧸ orbitStab o, (orbitCosetWeight o q : ℝ) *
          ∑ u : InfinitePlace (orbitField K E o),
            ∑ w : {w : InfinitePlace E // w.comap i = u},
              ((Place.inf w.1).deg : ℝ) * χ.archFreq ((Quotient.out q) • w.1) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      refine sum_congr rfl fun u _ => ?_
      refine sum_congr rfl fun w _ => ?_
      have hu_ne : ((Place.inf u).deg : ℝ) ≠ 0 :=
        by exact_mod_cast (Place.inf u).deg_pos.ne'
      field_simp [hu_ne]
    rw [hswap]
    refine sum_eq_zero fun q _ => ?_
    let r : Gal(E/K) := Quotient.out q
    let fibEquiv : (Σ u : InfinitePlace (orbitField K E o), {w : InfinitePlace E // w.comap i = u}) ≃
        InfinitePlace E :=
      { toFun := fun ⟨_, w⟩ => w.1
        invFun := fun w => ⟨w.comap i, ⟨w, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, hw⟩⟩ => by subst hw; rfl
        right_inv := fun _ => rfl }
    have hfib : (∑ u : InfinitePlace (orbitField K E o),
          ∑ w : {w : InfinitePlace E // w.comap i = u},
            ((Place.inf w.1).deg : ℝ) * χ.archFreq (r • w.1)) =
        ∑ w : InfinitePlace E, ((Place.inf w).deg : ℝ) * χ.archFreq (r • w) := by
      rw [Finset.sum_sigma' univ (fun _ => univ), Finset.univ_sigma_univ]
      exact Fintype.sum_equiv fibEquiv _ _ fun _ => rfl
    have hperm : (∑ w : InfinitePlace E, ((Place.inf w).deg : ℝ) * χ.archFreq (r • w)) =
        ∑ w : InfinitePlace E, ((Place.inf w).deg : ℝ) * χ.archFreq w := by
      refine Fintype.sum_equiv (MulAction.toPerm r) _ _ fun w => ?_
      have hdeg_smul : (Place.inf (r • w)).deg = (Place.inf w).deg := by
        rw [← Place.smul_inf, Place.deg_smul]
      rw [MulAction.toPerm_apply, hdeg_smul]
    rw [hfib, hperm, χ.sum_deg_archFreq, mul_zero]
  apply_single_inf u z := by
    let i := algebraMap (orbitField K E o) E
    change χ (ideleTransfer o (Idele.single (.inf u) z)) = _
    unfold ideleTransfer
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_prod]
    have hmc_pos : 0 < (Place.inf u).moduleCharacter z := (Place.inf u).moduleCharacter_pos z
    have hmc_ne : ((Place.inf u).moduleCharacter z : ℂ) ≠ 0 := by exact_mod_cast hmc_pos.ne'
    have hterm : ∀ q : Gal(E/K) ⧸ orbitStab o,
        χ (ideleCosetTerm o q (Idele.single (.inf u) z)) =
          ((Place.inf u).moduleCharacter z : ℂ) ^
            (Complex.I * (((orbitCosetWeight o q : ℝ) *
              ∑ w : {w : InfinitePlace E // w.comap i = u},
                (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) *
                  χ.archFreq ((Quotient.out q) • w.1) : ℝ) : ℂ)) := by
      intro q
      let r : Gal(E/K) := Quotient.out q
      have hcoset_r : ideleCosetTerm o q (Idele.single (.inf u) z) =
          (r • Idele.map i (Idele.single (.inf u) z)) ^ orbitCosetWeight o q := by
        have hq : (r : Gal(E/K) ⧸ orbitStab o) = q := Quotient.out_eq q
        conv_lhs => rw [← hq]
        rw [ideleCosetTerm_mk, ← orbitCosetWeight_mk, hq]
      rw [hcoset_r, map_pow, Idele.map_single,
        show r • (∏ v : Place.Above i (.inf u), Idele.single v.1 (Place.mapUnits v.2 z)) =
          ∏ v : Place.Above i (.inf u), r • Idele.single v.1 (Place.mapUnits v.2 z) from
          map_prod (MulDistribMulAction.toMonoidHom (Idele E) r) _ _,
        map_prod, ← Finset.prod_pow]
      rw [← (infAboveEquiv i u).prod_comp]
      have hw_factor : ∀ w : {w : InfinitePlace E // w.comap i = u},
          (χ (r • Idele.single ((infAboveEquiv i u w).1)
            (Place.mapUnits (infAboveEquiv i u w).2 z))) ^ orbitCosetWeight o q =
            ((Place.inf u).moduleCharacter z : ℂ) ^
              (Complex.I * (((orbitCosetWeight o q : ℝ) *
                ((((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) *
                  χ.archFreq (r • w.1)) : ℝ) : ℂ)) := by
        intro w
        have hw_comap : (Place.inf w.1).comap i = Place.inf u := by
          rw [Place.comap_inf, w.2]
        change (χ (r • Idele.single (.inf w.1) (Place.mapUnits hw_comap z))) ^
          orbitCosetWeight o q = _
        rw [Idele.smul_single]
        let z0 : (r • Place.inf w.1).Completionˣ :=
          Place.mapUnits (Place.comap_smul_self r (.inf w.1))
            (Place.mapUnits hw_comap z)
        have hnorm_z0 : ‖(z0 : (r • Place.inf w.1).Completion)‖ =
            ‖(z : (Place.inf u).Completion)‖ := by
          dsimp only [z0]
          rw [Place.norm_mapUnits, Place.norm_mapUnits]
        let z' : (Place.inf (r • w.1)).Completionˣ := z0
        change (χ (Idele.single (.inf (r • w.1)) z')) ^ orbitCosetWeight o q = _
        rw [χ.apply_single_inf']
        have hmc_z' : (Place.inf (r • w.1)).moduleCharacter z' =
            ((Place.inf u).moduleCharacter z) ^
              (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) := by
          rw [Place.moduleCharacter_def, Place.moduleCharacter_def]
          have hnorm_z' : ‖(z' : (Place.inf (r • w.1)).Completion)‖ =
              ‖(z : (Place.inf u).Completion)‖ := hnorm_z0
          have hdeg_r : (Place.inf (r • w.1)).deg = (Place.inf w.1).deg := by
            rw [← Place.smul_inf, Place.deg_smul]
          rw [hnorm_z', hdeg_r, ← Real.rpow_natCast ‖(z : (Place.inf u).Completion)‖,
            ← Real.rpow_natCast ‖(z : (Place.inf u).Completion)‖,
            ← Real.rpow_mul (norm_nonneg _)]
          have hu_ne : ((Place.inf u).deg : ℝ) ≠ 0 :=
            by exact_mod_cast (Place.inf u).deg_pos.ne'
          congr 1
          field_simp [hu_ne]
        rw [hmc_z', ← Complex.cpow_nat_mul,
          Complex.cpow_def_of_ne_zero (by
            exact_mod_cast (Real.rpow_pos_of_pos hmc_pos _).ne'),
          Complex.cpow_def_of_ne_zero hmc_ne,
          ← Complex.ofReal_log (Real.rpow_nonneg hmc_pos.le _),
          ← Complex.ofReal_log hmc_pos.le,
          Real.log_rpow hmc_pos]
        congr 1; push_cast; ring
      simp_rw [hw_factor]
      have hprod_cpow : ∀ (S : Finset {w : InfinitePlace E // w.comap i = u})
          (f : {w : InfinitePlace E // w.comap i = u} → ℝ),
          (∏ w ∈ S, ((Place.inf u).moduleCharacter z : ℂ) ^ (Complex.I * (f w : ℂ))) =
            ((Place.inf u).moduleCharacter z : ℂ) ^ (Complex.I * ((∑ w ∈ S, f w : ℝ) : ℂ)) := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | @insert w S hw ih =>
          rw [prod_insert hw, ih, ← Complex.cpow_add _ _ hmc_ne, sum_insert hw]
          congr 1; push_cast; ring
      rw [hprod_cpow, mul_sum]
    simp_rw [hterm]
    have hprod_q : ∀ (S : Finset (Gal(E/K) ⧸ orbitStab o))
        (f : (Gal(E/K) ⧸ orbitStab o) → ℝ),
        (∏ q ∈ S, ((Place.inf u).moduleCharacter z : ℂ) ^ (Complex.I * (f q : ℂ))) =
          ((Place.inf u).moduleCharacter z : ℂ) ^ (Complex.I * ((∑ q ∈ S, f q : ℝ) : ℂ)) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | @insert q S hq ih =>
        rw [prod_insert hq, ih, ← Complex.cpow_add _ _ hmc_ne, sum_insert hq]
        congr 1; push_cast; ring
    exact hprod_q univ _

@[simp] lemma pullbackOrbitChar_apply {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (χ : SphericalGrossenchar E) (α : Idele (orbitField K E o)) :
    pullbackOrbitChar o χ α = χ (ideleTransfer o α) := rfl

@[simp] lemma pullbackOrbitChar_one {m : ℕ} (o : WeightOrbit Gal(E/K) m) :
    pullbackOrbitChar o (1 : SphericalGrossenchar E) = 1 := by
  ext α; simp

/-- Quantitative linear bound `‖(χ ∘ Φ_o)_∞‖ ≤ m * [E : K] * ‖χ_∞‖` on the archimedean frequency
norm of `pullbackOrbitChar o χ`. -/
lemma archNorm_pullbackOrbitChar_le {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (χ : SphericalGrossenchar E) :
    (pullbackOrbitChar o χ).archNorm ≤
      (m * Module.finrank K E : ℝ) * χ.archNorm := by
  let F_o := orbitField K E o
  let i := algebraMap F_o E
  unfold SphericalGrossenchar.archNorm
  refine sup'_le _ _ fun u _ => ?_
  change |∑ q : Gal(E/K) ⧸ orbitStab o, (orbitCosetWeight o q : ℝ) *
      ∑ w : {w : InfinitePlace E // w.comap i = u},
        (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) *
          χ.archFreq ((Quotient.out q) • w.1)| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hdeg_sum : (∑ w : {w : InfinitePlace E // w.comap i = u},
      (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ))) ≤ (Module.finrank K E : ℝ) := by
    have heq_rel : (∑ w : {w : InfinitePlace E // w.comap i = u},
        (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ))) =
        ((∑ v : Place.Above i (.inf u), v.1.relDeg i : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← (infAboveEquiv i u).sum_comp]
      refine sum_congr rfl fun w _ => ?_
      change (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) =
        ((Place.inf w.1).relDeg i : ℝ)
      have hdeg := Place.deg_eq (show (Place.inf w.1).comap i = Place.inf u by
        rw [Place.comap_inf, w.2])
      have hu_ne : ((Place.inf u).deg : ℝ) ≠ 0 :=
        by exact_mod_cast (Place.inf u).deg_pos.ne'
      rw [div_eq_iff hu_ne, mul_comm]
      exact_mod_cast hdeg
    rw [heq_rel, Place.sum_relDeg F_o E (.inf u)]
    have hdvd : Module.finrank F_o E ≤ Module.finrank K E := by
      rw [← Module.finrank_mul_finrank K F_o E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact_mod_cast hdvd
  have hweight_sum : (∑ q : Gal(E/K) ⧸ orbitStab o, (orbitCosetWeight o q : ℝ)) ≤ (m : ℝ) := by
    rw [← Nat.cast_sum]
    have hle : ∑ q : Gal(E/K) ⧸ orbitStab o, orbitCosetWeight o q ≤
        ∑ g : Gal(E/K), (orbitRep o) g := by
      have hinj : Function.Injective (fun q : Gal(E/K) ⧸ orbitStab o => (Quotient.out q : Gal(E/K))) :=
        fun q₁ q₂ h => by
          have := congrArg (QuotientGroup.mk (s := orbitStab o)) h
          simpa [Quotient.out_eq] using this
      calc
        ∑ q : Gal(E/K) ⧸ orbitStab o, orbitCosetWeight o q =
            ∑ q : Gal(E/K) ⧸ orbitStab o, (orbitRep o) (Quotient.out q) :=
          sum_congr rfl fun q _ => orbitCosetWeight_mk o (Quotient.out q) ▸
            by simp [Quotient.out_eq]
        _ = ∑ g ∈ univ.image (fun q : Gal(E/K) ⧸ orbitStab o => Quotient.out q), (orbitRep o) g :=
          (sum_image fun _ _ _ _ h => hinj h).symm
        _ ≤ ∑ g : Gal(E/K), (orbitRep o) g :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [(orbitRep o).sum_coe] at hle
    exact_mod_cast hle
  calc
    (∑ q : Gal(E/K) ⧸ orbitStab o, |(orbitCosetWeight o q : ℝ) *
        ∑ w : {w : InfinitePlace E // w.comap i = u},
          (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) *
            χ.archFreq ((Quotient.out q) • w.1)|) ≤
      ∑ q : Gal(E/K) ⧸ orbitStab o, (orbitCosetWeight o q : ℝ) *
        ((Module.finrank K E : ℝ) * χ.archNorm) := by
      refine sum_le_sum fun q _ => ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        (∑ w : {w : InfinitePlace E // w.comap i = u},
            |(((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) *
              χ.archFreq ((Quotient.out q) • w.1)|) ≤
          ∑ w : {w : InfinitePlace E // w.comap i = u},
            (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ)) * χ.archNorm := by
          refine sum_le_sum fun w _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (χ.abs_archFreq_le_archNorm _) (by positivity)
        _ = (∑ w : {w : InfinitePlace E // w.comap i = u},
              (((Place.inf w.1).deg : ℝ) / ((Place.inf u).deg : ℝ))) * χ.archNorm :=
          (sum_mul _ _ _).symm
        _ ≤ (Module.finrank K E : ℝ) * χ.archNorm :=
          mul_le_mul_of_nonneg_right hdeg_sum χ.archNorm_nonneg
    _ = (∑ q : Gal(E/K) ⧸ orbitStab o, (orbitCosetWeight o q : ℝ)) *
          ((Module.finrank K E : ℝ) * χ.archNorm) := (sum_mul _ _ _).symm
    _ ≤ (m : ℝ) * ((Module.finrank K E : ℝ) * χ.archNorm) :=
      mul_le_mul_of_nonneg_right hweight_sum (mul_nonneg (Nat.cast_nonneg _) χ.archNorm_nonneg)
    _ = (m * Module.finrank K E : ℝ) * χ.archNorm := by ring

end OrbitGrossencharPullback

end TruthMines.NormFormCampanaManin


