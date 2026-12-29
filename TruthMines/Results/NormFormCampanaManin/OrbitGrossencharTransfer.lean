module

public import Mathlib.FieldTheory.Galois.Basic
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.Unramified
public import TruthMines.Results.NormFormCampanaManin.NormTorusHeight
public import TruthMines.Results.NormFormCampanaManin.OrbitExponent
public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Local

/-!
# Orbit intermediate fields, idele transfer, and spherical-character pullback

The norm-form boundary-weight orbits supply fixed intermediate fields and a weighted
idele transfer. This module retains their problem-specific transfer and degree-one
place comparison, as well as the pullback of the shared spherical characters along
that transfer. The general Tate theory is now in the corresponding Core subtree.
-/

open Finset Filter MeasureTheory Set NumberField
open scoped Classical Topology

@[expose] public section

noncomputable section

namespace TruthMines.Results.NormFormCampanaManin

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

end TruthMines.Results.NormFormCampanaManin
