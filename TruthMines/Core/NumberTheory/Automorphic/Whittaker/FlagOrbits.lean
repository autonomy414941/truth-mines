module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.BruhatFlag
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels

/-!
# Compact orbit lifts and the open Bruhat orbit
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

open Matrix Filter Topology Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion FlagGeometry DoubleCells
open Genericity


namespace FlagOrbits

section General
variable {F : Type*} [Field F] {n : ℕ}
local notation "U" => inversionUnipotent F (Fin.revPerm (n := n))
local notation "B" => upperBorel (F := F) n
local notation "X" => Flag n F
local notation "G" => Gn n F

instance upperUnipotentFlagAction : MulAction U X :=
  MulAction.compHom X (inversionUnipotent F (Fin.revPerm (n := n))).subtype

@[simp] theorem upperUnipotent_smul_leftFlag (u : U) (g : G) :
    u • leftFlag g = leftFlag (g * u.val⁻¹) := by
  change (↑(u.val * g⁻¹) : X) = ↑((g * u.val⁻¹)⁻¹)
  rw [_root_.mul_inv_rev,inv_inv]

variable (w : Equiv.Perm (Fin n))
local notation "C" => flagCell (F := F) w

theorem smul_mem_flagCell (u : U) {q : X} (hq : q ∈ C) : u • q ∈ C := by
  obtain ⟨g,rfl⟩ := leftFlag_surjective q
  rw [upperUnipotent_smul_leftFlag,leftFlag_mem_flagCell]
  have hu : u.val⁻¹ ∈ Gn.N n F := by
    rw [← longestInversion_eq_upperUnipotent (F := F)]
    exact (u⁻¹ : U).prop
  exact rightUnipotent_mul_mem_doubleBorelCell g w ⟨_,hu⟩ ((leftFlag_mem_flagCell g w).mp hq)

instance flagCellAction : MulAction U C where
  smul u q := ⟨u • q.val,smul_mem_flagCell w u q.property⟩
  one_smul q := Subtype.ext (one_smul U q.val)
  mul_smul u t q := Subtype.ext (mul_smul u t q.val)

def cellBase : C :=
  ⟨leftFlag (Gn.perm F w),by
    rw [flagCell_eq_image]
    exact ⟨1,by simp⟩⟩

theorem flagCell_action_transitive (q : C) : ∃ u : U, u • cellBase w = q := by
  obtain ⟨u,hu⟩ := (flagCell_eq_image (F := F) w).subset q.property
  have hu' : u.val⁻¹ ∈ inversionUnipotent F (Fin.revPerm (n := n)) := by
    rw [longestInversion_eq_upperUnipotent]
    exact (u⁻¹ : Gn.N n F).prop
  refine ⟨⟨u.val⁻¹,hu'⟩,Subtype.ext ?_⟩
  change (⟨u.val⁻¹,hu'⟩ : U) • leftFlag (Gn.perm F w) = q.val
  rw [upperUnipotent_smul_leftFlag,inv_inv]
  exact hu

variable [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]

instance flagCell_continuousSMul : ContinuousSMul U C where
  continuous_smul := by
    have h₁ : Continuous (fun z : U × C => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun z : U × C => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (h₁.smul h₂).subtype_mk _

instance flagCell_isPretransitive : MulAction.IsPretransitive U C where
  exists_smul_eq a b := by
    obtain ⟨u,hu⟩ := flagCell_action_transitive w a
    obtain ⟨t,ht⟩ := flagCell_action_transitive w b
    exact ⟨t*u⁻¹,by rw [← hu,← mul_smul,mul_assoc,inv_mul_cancel,mul_one,ht]⟩

omit [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] in
theorem longest_orbit_injective :
    Function.Injective (fun u : U =>
      leftFlag (Gn.perm F (Fin.revPerm (n := n)) * u.val⁻¹)) := by
  intro u t h
  have hm := leftFlag_eq.mp h
  have hconj : Gn.perm F Fin.revPerm * (u⁻¹*t : U).val *
      (Gn.perm F Fin.revPerm)⁻¹ ∈ B := by
    simpa only [_root_.mul_inv_rev,inv_inv,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc] using hm
  exact inv_mul_eq_one.mp (longest_stabilizer_trivial _ hconj)

theorem longest_flagCell_isOpen :
    IsOpen (flagCell (F := F) (Fin.revPerm (n := n))) := by
  apply leftFlag_isOpenQuotientMap.isQuotientMap.isCoinducing.isOpen_preimage.mp
  have he : leftFlag ⁻¹' flagCell (F := F) (Fin.revPerm (n := n)) =
      doubleBorelCell F Fin.revPerm := by
    ext g
    exact leftFlag_mem_flagCell g _
  rw [he]; exact longest_doubleBorelCell_isOpen

end General

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "U" => inversionUnipotent Fv (Fin.revPerm (n := n))
local notation "X" => Flag n Fv
local notation "Kv" => finitePlaceIntegralSubgroup n v

instance flag_compact : CompactSpace X := by
  let _ : CompactSpace Kv := isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact n v)
  have hcont : Continuous (fun k : Kv => leftFlag k.val) :=
    leftFlag_isOpenQuotientMap.continuous.comp continuous_subtype_val
  have hsurj : Function.Surjective (fun k : Kv => leftFlag k.val) := by
    intro q
    obtain ⟨g,rfl⟩ := leftFlag_surjective q
    obtain ⟨b,hb,k,hk,he⟩ := finitePlace_iwasawa n v g
    exact ⟨⟨k,hk⟩,(leftFlag_borel_mul ⟨b,hb⟩ k).symm.trans (congrArg leftFlag he.symm)⟩
  exact hsurj.compactSpace hcont

/-- Use the existing Baire open-mapping theorem for the actual cell action. -/
theorem orbitCell_isOpenMap (w : Equiv.Perm (Fin n)) :
    IsOpenMap (fun u : U => u • cellBase (F := Fv) w) := by
  let _ : LocallyCompactSpace ↥(flagCell (F := Fv) w) :=
    (flagCell_locallyClosed w).locallyCompactSpace
  exact isOpenMap_smul_of_sigmaCompact _

theorem exists_stage_of_compactCell (w : Equiv.Perm (Fin n))
    {D : Set ↥(flagCell (F := Fv) w)} (hD : IsCompact D) :
    ∃ m, ∀ q ∈ D, ∃ u : U, u ∈ unipotentLevel v m ∧ u • cellBase w = q := by
  let f := fun u : U => u • cellBase (F := Fv) w
  let images := fun m : ℕ => f '' ((unipotentLevel (n := n) v m).toSubgroup : Set U)
  have ho (m : ℕ) : IsOpen (images m) :=
    orbitCell_isOpenMap v w _ (unipotentLevel v m).isOpen
  have hcover : D ⊆ ⋃ m, images m := by
    intro q _
    obtain ⟨u,rfl⟩ := flagCell_action_transitive w q
    obtain ⟨m,hm⟩ := (eventually_mem_unipotentLevel v u).exists
    exact Set.mem_iUnion.mpr ⟨m,u,hm,rfl⟩
  have hmono : Monotone images := fun _ _ h => Set.image_mono (unipotentLevel_monotone v h)
  exact hD.elim_directed_cover images ho hcover hmono.directed_le

end FlagOrbits

end

section

open Set Topology Filter
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion FlagGeometry FlagOrbits

namespace FreeOpenOrbit

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "L" => Fin.revPerm (n := n)
local notation "U" => inversionUnipotent Fv L
local notation "X" => Flag n Fv

def longestOrbitHomeomorph : U ≃ₜ ↥(flagCell (F := Fv) L) := by
  have hinj : Function.Injective (fun u : U => u • cellBase (F := Fv) L) := by
    intro a b h
    apply longest_orbit_injective
    have h' := congrArg Subtype.val h
    change a • leftFlag (Gn.perm Fv L) = b • leftFlag (Gn.perm Fv L) at h'
    simpa only [upperUnipotent_smul_leftFlag] using h'
  let f := fun u : U => u • cellBase (F := Fv) L
  have hc : Continuous f := continuous_smul.comp (continuous_id.prodMk continuous_const)
  exact (Equiv.ofBijective f ⟨hinj,flagCell_action_transitive L⟩).toHomeomorphOfContinuousOpen
    hc (orbitCell_isOpenMap v L)

@[simp] theorem longestOrbitHomeomorph_val (u : U) :
    ((longestOrbitHomeomorph v u : ↥(flagCell (F := Fv) L)) : X) =
      leftFlag (Gn.perm Fv L * u.val⁻¹) := by
  change (u • leftFlag (Gn.perm Fv L)) = _
  exact upperUnipotent_smul_leftFlag u _

end FreeOpenOrbit

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
