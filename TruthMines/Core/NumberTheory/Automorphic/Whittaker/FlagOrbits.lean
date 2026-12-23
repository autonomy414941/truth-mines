module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Support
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

open Set

namespace CompactOrbit

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  [TopologicalSpace X] [T2Space X] [BaireSpace X] [ContinuousConstSMul G X]

def orbitLevel (x₀ : X) (U : Subgroup G) : Set X :=
  (fun g : G => g • x₀) '' (U : Set G)

omit [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [BaireSpace X] [ContinuousConstSMul G X] in
private theorem orbitLevel_mono (x₀ : X) {U V : Subgroup G} (h : U ≤ V) :
    orbitLevel x₀ U ⊆ orbitLevel x₀ V :=
  Set.image_mono h

omit [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [BaireSpace X] [ContinuousConstSMul G X] in
private theorem smul_mem_orbitLevel {x₀ y : X} {U : Subgroup G} {g : G}
    (hg : g ∈ U) (hy : y ∈ orbitLevel x₀ U) :
    g • y ∈ orbitLevel x₀ U := by
  rcases hy with ⟨h, hh, rfl⟩
  exact ⟨g * h, U.mul_mem hg hh, mul_smul g h x₀⟩

omit [TopologicalSpace G] [T2Space X] [BaireSpace X] in
private theorem isOpen_orbitLevel_of_interior {x₀ : X} {U V : Subgroup G}
    (hUV : U ≤ V) (hU : (interior (orbitLevel x₀ U)).Nonempty) :
    IsOpen (orbitLevel x₀ V) := by
  obtain ⟨y, hy⟩ := hU
  have hyV := orbitLevel_mono x₀ hUV (interior_subset hy)
  obtain ⟨h, hh, rfl⟩ := hyV
  refine isOpen_iff_mem_nhds.mpr ?_
  intro z hz
  obtain ⟨g, hg, rfl⟩ := hz
  let t : G := g * h⁻¹
  have ht : t ∈ V := V.mul_mem hg (V.inv_mem hh)
  let O := (fun x : X => t⁻¹ • x) ⁻¹' interior (orbitLevel x₀ U)
  have hO : IsOpen O := isOpen_interior.preimage (continuous_const_smul t⁻¹)
  have hzO : g • x₀ ∈ O := by
    change t⁻¹ • (g • x₀) ∈ interior (orbitLevel x₀ U)
    simpa [t, ← mul_smul] using hy
  have hOV : O ⊆ orbitLevel x₀ V := by
    intro z hz
    have htz : t⁻¹ • z ∈ orbitLevel x₀ V :=
      orbitLevel_mono x₀ hUV (interior_subset hz)
    simpa using smul_mem_orbitLevel ht htz
  exact Filter.mem_of_superset (hO.mem_nhds hzO) hOV

/-- A transitive Baire orbit of a group exhausted by an increasing sequence of
compact subgroups has a cofinal sequence of compact open orbit levels. -/
theorem exists_open_orbitLevels (x₀ : X) (U : ℕ → Subgroup G)
    (hmono : Monotone U) (hc : ∀ k, IsCompact (U k : Set G))
    (hU : ∀ g : G, ∃ k, g ∈ U k)
    (htrans : ∀ x : X, ∃ g : G, g • x₀ = x)
    (hcont : Continuous fun g : G => g • x₀) :
    ∃ k, ∀ l ≥ k, IsOpen (orbitLevel x₀ (U l)) := by
  let _ : Nonempty X := ⟨x₀⟩
  have hcover : (⋃ k, orbitLevel x₀ (U k)) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨g, rfl⟩ := htrans x
    obtain ⟨k, hk⟩ := hU g
    exact mem_iUnion.mpr ⟨k, g, hk, rfl⟩
  obtain ⟨k, hk⟩ := nonempty_interior_of_iUnion_of_closed
    (fun k => ((hc k).image hcont).isClosed) hcover
  exact ⟨k, fun l hkl => isOpen_orbitLevel_of_interior (hmono hkl) hk⟩

/-- In particular every compact subset of the orbit has a compact lift from
one level; there is no assumed quotient topology on the given orbit. -/
theorem compact_subset_orbitLevel (x₀ : X) (U : ℕ → Subgroup G)
    (hmono : Monotone U) (hc : ∀ k, IsCompact (U k : Set G))
    (hU : ∀ g : G, ∃ k, g ∈ U k)
    (htrans : ∀ x : X, ∃ g : G, g • x₀ = x)
    (hcont : Continuous fun g : G => g • x₀)
    {C : Set X} (hC : IsCompact C) :
    ∃ k, C ⊆ orbitLevel x₀ (U k) := by
  obtain ⟨k, hk⟩ := exists_open_orbitLevels x₀ U hmono hc hU htrans hcont
  have hcover : C ⊆ ⋃ l : ℕ, orbitLevel x₀ (U (k + l)) := by
    intro x hx
    obtain ⟨g, rfl⟩ := htrans x
    obtain ⟨l, hl⟩ := hU g
    exact mem_iUnion.mpr ⟨l, g, hmono (Nat.le_add_left l k) hl, rfl⟩
  have hdir : Directed (· ⊆ ·) fun l : ℕ => orbitLevel x₀ (U (k + l)) := by
    intro i j
    exact ⟨max i j, orbitLevel_mono x₀ (hmono (Nat.add_le_add_left (le_max_left _ _) _)),
      orbitLevel_mono x₀ (hmono (Nat.add_le_add_left (le_max_right _ _) _))⟩
  obtain ⟨l, hl⟩ := hC.elim_directed_cover _
    (fun l => hk _ (Nat.le_add_right k l)) hcover hdir
  exact ⟨k + l, hl⟩

end CompactOrbit

end

section

open Matrix Filter Topology Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion FlagGeometry DoubleCells
open Genericity CompactOrbit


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

instance flagCell_continuousConstSMul : ContinuousConstSMul U C where
  continuous_const_smul u := by
    have h : Continuous (fun q : X => u.val • q) := continuous_const_smul u.val
    exact (h.comp continuous_subtype_val).subtype_mk _

omit [T1Space F] in
theorem continuous_orbitCell : Continuous (fun u : U => u • cellBase (F := F) w) := by
  have h : Continuous (fun u : G => u • (cellBase (F := F) w).val) := continuous_smul.comp (continuous_id.prodMk continuous_const)
  exact (h.comp continuous_subtype_val).subtype_mk _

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

theorem exists_stage_of_compactCell (w : Equiv.Perm (Fin n))
    {D : Set ↥(flagCell (F := Fv) w)} (hD : IsCompact D) :
    ∃ m, ∀ q ∈ D, ∃ u : U, u ∈ unipotentLevel v m ∧ u • cellBase w = q := by
  let _ : LocallyCompactSpace ↥(flagCell (F := Fv) w) :=
    (flagCell_locallyClosed w).locallyCompactSpace
  have he (u : U) : ∃ m, u ∈ unipotentLevel v m :=
    (eventually_mem_unipotentLevel v u).exists
  exact compact_subset_orbitLevel (cellBase w) (fun m => (unipotentLevel v m).toSubgroup)
    (unipotentLevel_monotone v) (unipotentLevel_isCompact v) he
    (flagCell_action_transitive w) (continuous_orbitCell w) hD

end FlagOrbits

end

section

open Set Topology Filter
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion FlagGeometry FlagOrbits CompactOrbit

namespace FreeOpenOrbit

section Baire
variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  [TopologicalSpace X] [T2Space X] [BaireSpace X] [ContinuousConstSMul G X]

/-- A free and transitive orbit under a group exhausted by compact subgroups
carries the actual group topology. This is derived, not assumed. -/
def freeOrbitHomeomorph (x₀ : X) (U : ℕ → Subgroup G)
    (hmono : Monotone U) (hc : ∀ k, IsCompact (U k : Set G))
    (hU : ∀ g : G, ∃ k, g ∈ U k)
    (htrans : ∀ x : X, ∃ g : G, g • x₀ = x)
    (hinj : Function.Injective (fun g : G => g • x₀))
    (hcont : Continuous (fun g : G => g • x₀)) : G ≃ₜ X := by
  let f : G → X := fun g => g • x₀
  have hopen : IsOpenMap f := by
    obtain ⟨k,hk⟩ := exists_open_orbitLevels x₀ U hmono hc hU htrans hcont
    let B (j : ℕ) := f '' (U j : Set G)
    have hB (j) (hj : k ≤ j) : IsOpen (B j) := hk j hj
    intro S hS
    have him : f '' S = ⋃ l : ℕ, f '' (S ∩ (U (k+l) : Set G)) := by
      ext q
      constructor
      · rintro ⟨g,hg,rfl⟩
        obtain ⟨l,hl⟩ := hU g
        exact Set.mem_iUnion.mpr ⟨l,g,⟨hg,hmono (Nat.le_add_left l k) hl⟩,rfl⟩
      · intro hq
        obtain ⟨l,g,hg,rfl⟩ := Set.mem_iUnion.mp hq
        exact ⟨g,hg.1,rfl⟩
    rw [him]
    apply isOpen_iUnion
    intro l
    let j := k+l
    let _ : CompactSpace (U j) := isCompact_iff_compactSpace.mp (hc j)
    let restr : U j → B j := fun g => ⟨f g.val,⟨g.val,g.property,rfl⟩⟩
    have hsurj : Function.Surjective restr := by
      rintro ⟨q,g,hg,rfl⟩
      exact ⟨⟨g,hg⟩,rfl⟩
    have hrinj : Function.Injective restr := fun _ _ he =>
      Subtype.ext (hinj (congrArg Subtype.val he))
    let e : U j ≃ B j := Equiv.ofBijective restr ⟨hrinj,hsurj⟩
    have hce : Continuous e := (hcont.comp continuous_subtype_val).subtype_mk _
    let E : U j ≃ₜ B j := hce.homeoOfEquivCompactToT2
    have hE : IsOpen (E '' ((Subtype.val : U j → G) ⁻¹' S)) :=
      E.isOpenMap _ (hS.preimage continuous_subtype_val)
    have hIm : f '' (S ∩ (U j : Set G)) =
        (Subtype.val : B j → X) '' (E '' ((Subtype.val : U j → G) ⁻¹' S)) := by
      ext q
      constructor
      · rintro ⟨g,⟨hgs,hgu⟩,rfl⟩
        exact ⟨E ⟨g,hgu⟩,⟨⟨g,hgu⟩,hgs,rfl⟩,rfl⟩
      · rintro ⟨_,⟨⟨g,hgu⟩,hgs,rfl⟩,rfl⟩
        exact ⟨g,⟨hgs,hgu⟩,rfl⟩
    change IsOpen (f '' (S ∩ (U j : Set G)))
    rw [hIm]
    exact (hB j (Nat.le_add_right k l)).isOpenMap_subtype_val _ hE
  exact (Equiv.ofBijective f ⟨hinj,htrans⟩).toHomeomorphOfContinuousOpen hcont hopen

@[simp] theorem freeOrbitHomeomorph_apply (x₀ : X) (U : ℕ → Subgroup G)
    (hmono : Monotone U) (hc : ∀ k, IsCompact (U k : Set G))
    (hU : ∀ g : G, ∃ k, g ∈ U k)
    (htrans : ∀ x : X, ∃ g : G, g • x₀ = x)
    (hinj : Function.Injective (fun g : G => g • x₀))
    (hcont : Continuous (fun g : G => g • x₀)) (g : G) :
    freeOrbitHomeomorph x₀ U hmono hc hU htrans hinj hcont g = g • x₀ := rfl

end Baire

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "L" => Fin.revPerm (n := n)
local notation "U" => inversionUnipotent Fv L
local notation "X" => Flag n Fv

def longestOrbitHomeomorph : U ≃ₜ ↥(flagCell (F := Fv) L) := by
  let _ : LocallyCompactSpace ↥(flagCell (F := Fv) L) :=
    (flagCell_locallyClosed L).locallyCompactSpace
  have hinj : Function.Injective (fun u : U => u • cellBase (F := Fv) L) := by
    intro a b h
    apply longest_orbit_injective
    have h' := congrArg Subtype.val h
    change a • leftFlag (Gn.perm Fv L) = b • leftFlag (Gn.perm Fv L) at h'
    simpa only [upperUnipotent_smul_leftFlag] using h'
  exact freeOrbitHomeomorph (cellBase L) (fun m => (unipotentLevel v m).toSubgroup)
    (unipotentLevel_monotone v) (unipotentLevel_isCompact v)
    (fun u => (eventually_mem_unipotentLevel v u).exists)
    (flagCell_action_transitive L) hinj (continuous_orbitCell L)

@[simp] theorem longestOrbitHomeomorph_val (u : U) :
    ((longestOrbitHomeomorph v u : ↥(flagCell (F := Fv) L)) : X) =
      leftFlag (Gn.perm Fv L * u.val⁻¹) := by
  change (u • leftFlag (Gn.perm Fv L)) = _
  exact upperUnipotent_smul_leftFlag u _

end FreeOpenOrbit

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
