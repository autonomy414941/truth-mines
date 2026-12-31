/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.Burnside.ClassFunctions
public import TruthMines.Core.RepresentationTheory.FrobeniusKernel.InducedCharacter
public import Mathlib.GroupTheory.DoubleCoset

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Mackey's Subgroup Theorem, Intertwining Formula, Irreducibility Criterion, and Tensor Product Formula

This module develops Mackey theory for finite-dimensional complex representations and class
functions of finite groups, building on `Burnside.ClassFunctions` and
`FrobeniusKernel.InducedCharacter`:

* General representation utilities: `pullbackFDRep`, `piFDRep` (universe-polymorphic finite direct
  sums), Maschke equivariant projection (`exists_equivariant_proj_of_invariant`), character
  characterization of simplicity (`simple_iff_charInner_self_eq_one`), and character determination
  of isomorphism classes (`nonempty_iso_iff_character_eq`).
* Subgroup conjugation (`conjSubgroup`, `conjClassFun`, `conjFDRep`) and Mackey intersection
  subgroups (`mackeySubgroup`, `mackeyConjClassFun`, `mackeyConjFDRep`).
* **Mackey's Restriction-Induction Formula** at both the class-function level
  (`mackey_restriction_classFun`) and as an explicit isomorphism in `FDRep ℂ K`
  (`mackey_restriction_iso`; Serre §7.3 Prop. 22; Isaacs Problem 5.6; Curtis–Reiner Vol. I §10B).
* **Mackey's Intertwining Number Formula** (`mackey_intertwining_classFun`,
  `mackey_intertwining_finrank`).
* **Mackey's Irreducibility Criterion** (`mackey_irreducibility_criterion`,
  `mackey_irreducibility_criterion_disjoint`; Mackey 1951; Serre §7.4 Prop. 23).
* **Mackey's Tensor-Product Formula** (`mackey_tensor_classFun`, `mackey_tensor_iso`),
  via the projection formula (`indClassFun_mul_resClassFun`) and transitivity of induction
  (`indClassFun_trans`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Module
open scoped MonoidalCategory
open TruthMines.Core.RepresentationTheory.Burnside
open TruthMines.Core.RepresentationTheory.FrobeniusKernel

namespace TruthMines.Core.RepresentationTheory.MackeyClifford

/-! ## General Finite-Dimensional Representation Utilities -/

section RepUtils

variable {G H : Type*} [Group G] [Group H]

/-- Extract the underlying linear equivalence from an isomorphism in `FDRep ℂ G`. -/
def fdRepIsoToLinearEquiv {V W : FDRep ℂ G} (e : V ≅ W) : V ≃ₗ[ℂ] W where
  toFun := e.hom.hom.hom.hom
  invFun := e.inv.hom.hom.hom
  map_add' := map_add e.hom.hom.hom.hom
  map_smul' := map_smul e.hom.hom.hom.hom
  left_inv v := by
    have h := congrArg (fun (φ : V ⟶ V) => φ.hom.hom.hom v) e.hom_inv_id
    exact h
  right_inv w := by
    have h := congrArg (fun (φ : W ⟶ W) => φ.hom.hom.hom w) e.inv_hom_id
    exact h

/-- Equivariance of a morphism `f : V ⟶ W` in `FDRep ℂ G` applied to a vector. -/
theorem fdRepHom_comm_apply {V W : FDRep ℂ G} (f : V ⟶ W) (g : G) (v : V) :
    f.hom.hom.hom (V.ρ g v) = W.ρ g (f.hom.hom.hom v) := by
  have h := congrArg (fun (φ : V.V ⟶ W.V) => φ.hom.hom v) (f.comm g)
  simpa [FDRep.hom_hom_action_ρ] using h

/-- Pull back a finite-dimensional complex representation along a group homomorphism `f : G →* H`. -/
def pullbackFDRep (f : G →* H) (V : FDRep ℂ H) : FDRep ℂ G :=
  FDRep.of (V.ρ.comp f)

@[simp]
theorem character_pullbackFDRep (f : G →* H) (V : FDRep ℂ H) (g : G) :
    (pullbackFDRep f V).character g = V.character (f g) :=
  rfl

@[simp]
theorem finrank_pullbackFDRep (f : G →* H) (V : FDRep ℂ H) :
    Module.finrank ℂ (pullbackFDRep f V) = Module.finrank ℂ V :=
  rfl

/-- Pullback preserves isomorphisms of representations. -/
def pullbackFDRepIso (f : G →* H) {V W : FDRep ℂ H} (e : V ≅ W) :
    pullbackFDRep f V ≅ pullbackFDRep f W :=
  isoOfEquivariant (fdRepIsoToLinearEquiv (G := H) e) fun g => LinearMap.ext fun v =>
    fdRepHom_comm_apply e.hom (f g) v

/-- Pulling back a simple representation along a surjective homomorphism preserves simplicity. -/
theorem simple_pullbackFDRep_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (V : FDRep ℂ H) [Simple V] : Simple (pullbackFDRep f V) := by
  rw [simple_iff_forall_invariant_submodule]
  refine ⟨nontrivial_of_simple V, fun S hS => ?_⟩
  have hS' : ∀ h : H, ∀ v ∈ S, V.ρ h v ∈ S := by
    intro h v hv
    obtain ⟨g, rfl⟩ := hf h
    exact hS g v hv
  exact ((simple_iff_forall_invariant_submodule V).mp inferInstance).2 S hS'

/-- Linear equivalence identifying the product `∀ i : ι, F i` with `Fin d → ℂ`, enabling
universe-polymorphic finite direct sums in `FDRep ℂ G`. -/
def piEquivFin {ι : Type*} [Fintype ι] (F : ι → FDRep ℂ G) :
    (∀ i : ι, F i) ≃ₗ[ℂ] (Fin (Module.finrank ℂ (∀ i : ι, F i)) → ℂ) :=
  (Module.finBasis ℂ (∀ i : ι, F i)).equivFun

/-- Finite direct sum (product) of a family of representations `F : ι → FDRep ℂ G` over a finite
index type `ι` in any universe. -/
def piFDRep {ι : Type*} [Fintype ι] (F : ι → FDRep ℂ G) : FDRep ℂ G :=
  let e := piEquivFin F
  let ρPi : Representation ℂ G (∀ i : ι, F i) :=
    { toFun := fun g =>
        { toFun := fun v i => (F i).ρ g (v i)
          map_add' := fun v w => funext fun i => map_add ((F i).ρ g) (v i) (w i)
          map_smul' := fun c v => funext fun i => map_smul ((F i).ρ g) c (v i) }
      map_one' := LinearMap.ext fun v => funext fun i => by simp
      map_mul' := fun g₁ g₂ => LinearMap.ext fun v => funext fun i => by simp [map_mul] }
  FDRep.of
    { toFun := fun g => e.toLinearMap.comp ((ρPi g).comp e.symm.toLinearMap)
      map_one' := LinearMap.ext fun v => by simp [LinearMap.comp_apply, map_one]
      map_mul' := fun g₁ g₂ => LinearMap.ext fun v => by
        simp [LinearMap.comp_apply, map_mul] }

/-- The character of a finite direct sum of representations is the sum of their characters. -/
theorem character_piFDRep {ι : Type*} [Fintype ι] (F : ι → FDRep ℂ G) (g : G) :
    (piFDRep F).character g = ∑ i : ι, (F i).character g := by
  classical
  let e := piEquivFin F
  let ρg : (∀ i : ι, F i) →ₗ[ℂ] (∀ i : ι, F i) :=
    { toFun := fun v i => (F i).ρ g (v i)
      map_add' := fun v w => funext fun i => map_add ((F i).ρ g) (v i) (w i)
      map_smul' := fun c v => funext fun i => map_smul ((F i).ρ g) c (v i) }
  have htrace : (piFDRep F).character g = LinearMap.trace ℂ (∀ i : ι, F i) ρg := by
    change LinearMap.trace ℂ _ (e.toLinearMap.comp (ρg.comp e.symm.toLinearMap)) = _
    rw [← LinearMap.comp_assoc]
    simpa [LinearEquiv.conj_apply] using LinearMap.trace_conj' ρg e
  rw [htrace]
  let b : ∀ i : ι, Basis (Fin (Module.finrank ℂ (F i))) ℂ (F i) :=
    fun i => Module.finBasis ℂ (F i)
  let B : Basis (Σ i : ι, Fin (Module.finrank ℂ (F i))) ℂ (∀ i : ι, F i) :=
    Pi.basis b
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ j : Fin (Module.finrank ℂ (F i)),
      (LinearMap.toMatrix B B ρg) ⟨i, j⟩ ⟨i, j⟩ =
    LinearMap.trace ℂ (F i) ((F i).ρ g)
  rw [LinearMap.trace_eq_matrix_trace ℂ (b i), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, B, Pi.basis_apply, Pi.basis_repr]
  have hsingle : (ρg (Pi.single i (b i j))) i = (F i).ρ g (b i j) := by
    change (F i).ρ g ((Pi.single i (b i j) : ∀ i, F i) i) = (F i).ρ g (b i j)
    rw [Pi.single_eq_same]
  rw [hsingle]

/-- The subrepresentation of `V : FDRep ℂ G` on a `G`-invariant submodule `S ≤ V`. -/
def subFDRep (V : FDRep ℂ G) (S : Submodule ℂ V) (hS : ∀ g : G, ∀ v ∈ S, V.ρ g v ∈ S) :
    FDRep ℂ G :=
  FDRep.of
    { toFun := fun g => LinearMap.restrict (V.ρ g) (fun v hv => hS g v hv)
      map_one' := LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by simp [map_mul]) }

/-- **Maschke Equivariant Projection**: every `G`-invariant submodule `S` of a finite-dimensional
complex representation `V` of a finite group `G` is the range of a `G`-equivariant idempotent
endomorphism of `V`. -/
theorem exists_equivariant_proj_of_invariant [Finite G] (V : FDRep ℂ G)
    (S : Submodule ℂ V) (hS : ∀ g : G, ∀ v ∈ S, V.ρ g v ∈ S) :
    ∃ p : V ⟶ V,
      p ≫ p = p ∧
      LinearMap.range p.hom.hom.hom = S ∧
      ∀ s ∈ S, p.hom.hom.hom s = s := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨p₀, hp₀⟩ := S.exists_isCompl
  let proj₀ : V →ₗ[ℂ] V := S.subtype.comp (Submodule.projectionOnto S p₀ hp₀)
  have hproj₀_mem : ∀ v : V, proj₀ v ∈ S := fun v => (Submodule.projectionOnto S p₀ hp₀ v).2
  have hproj₀_self : ∀ s ∈ S, proj₀ s = s := fun s hs => by
    change (Submodule.projectionOnto S p₀ hp₀ (↑(⟨s, hs⟩ : S)) : V) = s
    rw [Submodule.projectionOnto_apply_left hp₀ ⟨s, hs⟩]
  let c : ℂ := (Nat.card G : ℂ)⁻¹
  let avg : V →ₗ[ℂ] V :=
    c • ∑ g : G, (V.ρ g).comp (proj₀.comp (V.ρ g⁻¹))
  have havg_apply : ∀ v : V, avg v = c • ∑ g : G, V.ρ g (proj₀ (V.ρ g⁻¹ v)) := by
    intro v
    simp [avg, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have havg_comm : ∀ x : G, avg.comp (V.ρ x) = (V.ρ x).comp avg := by
    intro x
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, havg_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun g => ?_
    have h1 : V.ρ g⁻¹ (V.ρ x v) = V.ρ (x⁻¹ * g)⁻¹ v := by
      have hm := congrArg (fun (T : Module.End ℂ V) => T v) (V.ρ.map_mul g⁻¹ x).symm
      change V.ρ g⁻¹ (V.ρ x v) = V.ρ (g⁻¹ * x) v at hm
      rw [hm]
      congr 1
      group
    have h2 : ∀ u : V, V.ρ g u = V.ρ x (V.ρ (x⁻¹ * g) u) := by
      intro u
      have hm := congrArg (fun (T : Module.End ℂ V) => T u) (V.ρ.map_mul x (x⁻¹ * g)).symm
      change V.ρ x (V.ρ (x⁻¹ * g) u) = V.ρ (x * (x⁻¹ * g)) u at hm
      rw [hm]
      congr 1
      group
    change V.ρ g (proj₀ (V.ρ g⁻¹ (V.ρ x v))) = V.ρ x (V.ρ (x⁻¹ * g) (proj₀ (V.ρ (x⁻¹ * g)⁻¹ v)))
    rw [h1, h2]
  have havg_mem : ∀ v : V, avg v ∈ S := by
    intro v
    rw [havg_apply]
    exact S.smul_mem c (S.sum_mem fun g _ => hS g _ (hproj₀_mem _))
  have havg_self : ∀ s ∈ S, avg s = s := by
    intro s hs
    rw [havg_apply]
    have hterm : ∀ g : G, V.ρ g (proj₀ (V.ρ g⁻¹ s)) = s := by
      intro g
      rw [hproj₀_self _ (hS g⁻¹ s hs)]
      have hm := congrArg (fun (T : Module.End ℂ V) => T s) (V.ρ.map_mul g g⁻¹).symm
      change V.ρ g (V.ρ g⁻¹ s) = V.ρ (g * g⁻¹) s at hm
      rw [hm, mul_inv_cancel, map_one, Module.End.one_apply]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'), one_smul]
  refine ⟨homOfEquivariant avg havg_comm, ?_, ?_, havg_self⟩
  · ext v
    change avg (avg v) = avg v
    exact havg_self (avg v) (havg_mem v)
  · ext v
    simp only [LinearMap.mem_range, homOfEquivariant_apply]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ havg_mem u, fun hv => ⟨v, havg_self v hv⟩⟩

/-- Every `G`-invariant submodule `S` of `V : FDRep ℂ G` (for finite `G`) admits a `G`-invariant
complement `T`, giving `V ≅ S ⊕ T`. -/
theorem exists_invariant_complement [Finite G] (V : FDRep ℂ G)
    (S : Submodule ℂ V) (hS : ∀ g : G, ∀ v ∈ S, V.ρ g v ∈ S) :
    ∃ (T : Submodule ℂ V) (hT : ∀ g : G, ∀ v ∈ T, V.ρ g v ∈ T),
      IsCompl S T ∧ Nonempty (V ≅ prodFDRep (subFDRep V S hS) (subFDRep V T hT)) := by
  obtain ⟨p, _, hrange, hself⟩ := exists_equivariant_proj_of_invariant V S hS
  let f : V →ₗ[ℂ] V := p.hom.hom.hom
  let T : Submodule ℂ V := LinearMap.ker f
  have hcomm : ∀ g : G, ∀ v : V, f (V.ρ g v) = V.ρ g (f v) := fdRepHom_comm_apply p
  have hT : ∀ g : G, ∀ v ∈ T, V.ρ g v ∈ T := by
    intro g v hv
    simp only [T, LinearMap.mem_ker] at hv ⊢
    rw [hcomm, hv, map_zero]
  have hf_mem : ∀ v : V, f v ∈ S := fun v => hrange ▸ LinearMap.mem_range_self f v
  have hf_idemp : ∀ v : V, f (f v) = f v := fun v => hself (f v) (hf_mem v)
  have hcompl : IsCompl S T := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro v ⟨hvS, hvT⟩
      have h1 : f v = v := hself v hvS
      have h2 : f v = 0 := LinearMap.mem_ker.mp hvT
      rw [← h1, h2]
    · rw [Submodule.eq_top_iff']
      intro v
      have hv_split : v = f v + (v - f v) := by abel
      rw [hv_split]
      refine Submodule.add_mem_sup (hf_mem v) ?_
      simp [T, LinearMap.mem_ker, hf_idemp]
  let e : V ≃ₗ[ℂ] (subFDRep V S hS × subFDRep V T hT) :=
    { toFun := fun v =>
        (⟨f v, hf_mem v⟩, ⟨v - f v, by simp [T, LinearMap.mem_ker, hf_idemp]⟩)
      invFun := fun vw => vw.1.1 + vw.2.1
      map_add' := fun v₁ v₂ => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact map_add f v₁ v₂
        · change v₁ + v₂ - f (v₁ + v₂) = (v₁ - f v₁) + (v₂ - f v₂)
          rw [map_add]
          abel
      map_smul' := fun c v => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact map_smul f c v
        · change c • v - f (c • v) = c • (v - f v)
          rw [map_smul, smul_sub]
      left_inv := fun v => by simp
      right_inv := fun ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ => by
        have hft : f t = 0 := LinearMap.mem_ker.mp ht
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change f (s + t) = s
          rw [map_add, hself s hs, hft, add_zero]
        · change s + t - f (s + t) = t
          rw [map_add, hself s hs, hft, add_zero, add_sub_cancel_left] }
  refine ⟨T, hT, hcompl, ⟨isoOfEquivariant e fun g => LinearMap.ext fun v => ?_⟩⟩
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact hcomm g v
  · change V.ρ g v - f (V.ρ g v) = V.ρ g (v - f v)
    rw [hcomm, map_sub]

/-- **Character Criterion for Irreducibility**: for a finite group `G`, `V : FDRep ℂ G` is simple
if and only if `⟪χ_V, χ_V⟫_G = 1`. -/
theorem simple_iff_charInner_self_eq_one [Fintype G] (V : FDRep ℂ G) :
    Simple V ↔ charInner V.character V.character = 1 := by
  constructor
  · intro _
    exact charInner_self_of_simple V
  · intro h1
    have hfin : Module.finrank ℂ (V ⟶ V) = 1 := by
      have hc : (Module.finrank ℂ (V ⟶ V) : ℂ) = 1 := by
        rw [← charInner_character, h1]
      exact_mod_cast hc
    have hid_ne : (𝟙 V : V ⟶ V) ≠ 0 := by
      intro h0
      have hsub : Subsingleton (V ⟶ V) := by
        refine ⟨fun f g => ?_⟩
        calc f = f ≫ 𝟙 V := (Category.comp_id f).symm
          _ = f ≫ 0 := by rw [h0]
          _ = 0 := Limits.comp_zero
          _ = g ≫ 0 := Limits.comp_zero.symm
          _ = g ≫ 𝟙 V := by rw [h0]
          _ = g := Category.comp_id g
      have h0' : Module.finrank ℂ (V ⟶ V) = 0 := Module.finrank_zero_of_subsingleton
      omega
    have hnt : Nontrivial V := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      apply hid_ne
      ext v
      exact Subsingleton.elim _ _
    rw [simple_iff_forall_invariant_submodule]
    refine ⟨hnt, fun S hS => ?_⟩
    obtain ⟨p, hpp, hrange, _⟩ := exists_equivariant_proj_of_invariant V S hS
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 V) hid_ne).mp hfin p
    have hsq : (c * c) • (𝟙 V : V ⟶ V) = c • (𝟙 V : V ⟶ V) := by
      calc (c * c) • (𝟙 V : V ⟶ V)
          = (c • (𝟙 V : V ⟶ V)) ≫ (c • (𝟙 V : V ⟶ V)) := by simp [mul_smul]
        _ = p ≫ p := by rw [hc]
        _ = p := hpp
        _ = c • (𝟙 V : V ⟶ V) := hc.symm
    have hc_sq : c * c = c := by
      have hsub : (c * c - c) • (𝟙 V : V ⟶ V) = 0 := by
        rw [sub_smul, hsq, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | h1'
      · exact sub_eq_zero.mp h0
      · exact absurd h1' hid_ne
    have hc01 : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by linear_combination hc_sq
      rcases mul_eq_zero.mp this with h0 | h1'
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1')
    rcases hc01 with rfl | rfl
    · left
      rw [← hrange]
      have hp0 : p = 0 := by rw [← hc]; simp
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨v, rfl⟩
      rw [hp0]
      rfl
    · right
      rw [← hrange]
      have hp1 : p = 𝟙 V := by rw [← hc]; simp
      rw [Submodule.eq_top_iff']
      intro v
      refine ⟨v, ?_⟩
      rw [hp1]
      rfl

/-- Every nontrivial finite-dimensional representation of a finite group contains a simple
subrepresentation. -/
theorem exists_simple_subrepresentation [Finite G] (V : FDRep ℂ G) [Nontrivial V] :
    ∃ (S : Submodule ℂ V) (hS : ∀ g : G, ∀ v ∈ S, V.ρ g v ∈ S),
      Simple (subFDRep V S hS) := by
  suffices h : ∀ n : ℕ, ∀ (V : FDRep ℂ G), Module.finrank ℂ V = n → Nontrivial V →
      ∃ (S : Submodule ℂ V) (hS : ∀ g : G, ∀ v ∈ S, V.ρ g v ∈ S),
        Simple (subFDRep V S hS) by
    exact h (Module.finrank ℂ V) V rfl inferInstance
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hn hnt
    by_cases hV : Simple V
    · refine ⟨⊤, fun _ _ _ => Submodule.mem_top, ?_⟩
      have e : subFDRep V ⊤ (fun _ _ _ => Submodule.mem_top) ≅ V :=
        isoOfEquivariant (Submodule.topEquiv (R := ℂ) (M := V))
          (fun _ => LinearMap.ext fun _ => rfl)
      exact Simple.of_iso e
    · rw [simple_iff_forall_invariant_submodule] at hV
      push Not at hV
      obtain ⟨S, hSinv, hSbot, hStop⟩ := hV hnt
      have hSnt : Nontrivial (subFDRep V S hSinv) := by
        rw [nontrivial_iff]
        have : ∃ x ∈ S, x ≠ (0 : V) := by
          by_contra hall
          push Not at hall
          apply hSbot
          rw [Submodule.eq_bot_iff]
          exact hall
        obtain ⟨x, hxS, hx0⟩ := this
        exact ⟨⟨x, hxS⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
      have hSlt : Module.finrank ℂ (subFDRep V S hSinv) < n := by
        rw [← hn]
        exact Submodule.finrank_lt hStop
      obtain ⟨U, hUinv, hUsimp⟩ := ih _ hSlt (subFDRep V S hSinv) rfl hSnt
      let S' : Submodule ℂ V := U.map S.subtype
      have hS'inv : ∀ g : G, ∀ v ∈ S', V.ρ g v ∈ S' := by
        rintro g _ ⟨u, hu, rfl⟩
        exact ⟨(subFDRep V S hSinv).ρ g u, hUinv g u hu, rfl⟩
      have hmemS : ∀ v : S', v.1 ∈ S := fun v => by
        rcases v.2 with ⟨u, _, hEq⟩
        exact hEq ▸ u.2
      have hmemU : ∀ v : S', (⟨v.1, hmemS v⟩ : S) ∈ U := fun v => by
        rcases v.2 with ⟨u, hu, hEq⟩
        have : (⟨v.1, hmemS v⟩ : S) = u := Subtype.ext hEq.symm
        rwa [this]
      have eU : subFDRep (subFDRep V S hSinv) U hUinv ≅ subFDRep V S' hS'inv :=
        isoOfEquivariant
          { toFun := fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
            invFun := fun v => ⟨⟨v.1, hmemS v⟩, hmemU v⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
          (fun _ => LinearMap.ext fun _ => rfl)
      exact ⟨S', hS'inv, Simple.of_iso eU.symm⟩

/-- Every nontrivial finite-dimensional complex representation of a finite group has a simple
constituent with positive intertwining dimension. -/
theorem exists_simple_constituent [Finite G] (V : FDRep ℂ G) [Nontrivial V] :
    ∃ W : FDRep ℂ G, Simple W ∧ 0 < Module.finrank ℂ (W ⟶ V) := by
  obtain ⟨S, hS, hSimp⟩ := exists_simple_subrepresentation V
  have : Nontrivial (subFDRep V S hS) := nontrivial_of_simple (subFDRep V S hS)
  refine ⟨subFDRep V S hS, hSimp, ?_⟩
  let ι : subFDRep V S hS ⟶ V :=
    homOfEquivariant S.subtype (fun _ => LinearMap.ext fun _ => rfl)
  have hι_ne : ι ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : subFDRep V S hS)
    have h := congrArg (fun (φ : subFDRep V S hS ⟶ V) => φ.hom.hom.hom v) h0
    exact hv (Subtype.ext h)
  exact (Module.finrank_pos_iff (R := ℂ)).mpr ⟨⟨ι, 0, hι_ne⟩⟩

/-- **Character Determination of Isomorphism Classes**: two finite-dimensional complex
representations of a finite group with the same character are isomorphic. -/
theorem nonempty_iso_of_character_eq [Fintype G] {V W : FDRep ℂ G}
    (hchar : V.character = W.character) : Nonempty (V ≅ W) := by
  suffices h : ∀ n : ℕ, ∀ (V W : FDRep ℂ G), Module.finrank ℂ V = n →
      V.character = W.character → Nonempty (V ≅ W) by
    exact h (Module.finrank ℂ V) V W rfl hchar
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V W hn hchar
    have hdim_eq : Module.finrank ℂ V = Module.finrank ℂ W := by
      have h1 : (Module.finrank ℂ V : ℂ) = (Module.finrank ℂ W : ℂ) := by
        simpa [FDRep.char_one] using congrFun hchar 1
      exact_mod_cast h1
    by_cases hn0 : n = 0
    · have hsubV : Subsingleton V :=
        (Module.finrank_zero_iff (R := ℂ)).mp (hn.trans hn0)
      have hsubW : Subsingleton W :=
        (Module.finrank_zero_iff (R := ℂ)).mp (hdim_eq.symm.trans (hn.trans hn0))
      exact ⟨isoOfEquivariant
        { toFun := fun _ => 0
          invFun := fun _ => 0
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
        (fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
    · have hntV : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
      obtain ⟨S, hS, hSsimp⟩ := exists_simple_subrepresentation V
      obtain ⟨T, hT, _, ⟨eV⟩⟩ := exists_invariant_complement V S hS
      let U : FDRep ℂ G := subFDRep V S hS
      have hU_in_W : 0 < Module.finrank ℂ (U ⟶ W) := by
        have hVchar : V.character = U.character + (subFDRep V T hT).character := by
          rw [FDRep.char_iso eV, character_prodFDRep]
        have hinner : charInner W.character U.character =
            1 + (Module.finrank ℂ (U ⟶ subFDRep V T hT) : ℂ) := by
          rw [← hchar, hVchar, charInner_add_left, charInner_self_of_simple U, charInner_character]
        rw [charInner_character] at hinner
        have hnat : Module.finrank ℂ (U ⟶ W) = 1 + Module.finrank ℂ (U ⟶ subFDRep V T hT) := by
          exact_mod_cast hinner
        omega
      obtain ⟨f, hf0⟩ : ∃ f : U ⟶ W, f ≠ 0 := by
        have : Nontrivial (U ⟶ W) := (Module.finrank_pos_iff (R := ℂ)).mp hU_in_W
        exact exists_ne 0
      have hf_comm : ∀ g : G, ∀ u : U, f.hom.hom.hom (U.ρ g u) = W.ρ g (f.hom.hom.hom u) :=
        fdRepHom_comm_apply f
      have hker_inv : ∀ g : G, ∀ u ∈ LinearMap.ker f.hom.hom.hom,
          U.ρ g u ∈ LinearMap.ker f.hom.hom.hom := by
        intro g u hu
        simp only [LinearMap.mem_ker] at hu ⊢
        rw [hf_comm, hu, map_zero]
      have hker_bot : LinearMap.ker f.hom.hom.hom = ⊥ := by
        rcases ((simple_iff_forall_invariant_submodule U).mp hSsimp).2 _ hker_inv with hbot | htop
        · exact hbot
        · exfalso
          apply hf0
          ext u
          exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      have hf_inj : Function.Injective f.hom.hom.hom := LinearMap.ker_eq_bot.mp hker_bot
      let S' : Submodule ℂ W := LinearMap.range f.hom.hom.hom
      have hS' : ∀ g : G, ∀ w ∈ S', W.ρ g w ∈ S' := by
        rintro g _ ⟨u, rfl⟩
        exact ⟨U.ρ g u, hf_comm g u⟩
      have eU : U ≅ subFDRep W S' hS' :=
        isoOfEquivariant (LinearEquiv.ofInjective f.hom.hom.hom hf_inj)
          (fun g => LinearMap.ext fun u => Subtype.ext (hf_comm g u))
      obtain ⟨T', hT', _, ⟨eW⟩⟩ := exists_invariant_complement W S' hS'
      have hTchar : (subFDRep V T hT).character = (subFDRep W T' hT').character := by
        have h1 : V.character = U.character + (subFDRep V T hT).character := by
          rw [FDRep.char_iso eV, character_prodFDRep]
        have h2 : W.character = U.character + (subFDRep W T' hT').character := by
          rw [FDRep.char_iso eW, character_prodFDRep, FDRep.char_iso eU]
        ext g
        have h3 := congrFun (h1.symm.trans (hchar.trans h2)) g
        simp only [Pi.add_apply] at h3
        exact add_left_cancel h3
      have hTlt : Module.finrank ℂ (subFDRep V T hT) < n := by
        have hsum : Module.finrank ℂ V =
            Module.finrank ℂ U + Module.finrank ℂ (subFDRep V T hT) := by
          have h1 : (Module.finrank ℂ V : ℂ) =
              (Module.finrank ℂ U : ℂ) + (Module.finrank ℂ (subFDRep V T hT) : ℂ) := by
            have h2 := congrFun (FDRep.char_iso eV) 1
            rw [character_prodFDRep] at h2
            simpa [FDRep.char_one] using h2
          exact_mod_cast h1
        have hUpos : 0 < Module.finrank ℂ U := finrank_pos_of_simple U
        omega
      obtain ⟨eT⟩ := ih _ hTlt (subFDRep V T hT) (subFDRep W T' hT') rfl hTchar
      let eProd : prodFDRep U (subFDRep V T hT) ≅ prodFDRep (subFDRep W S' hS') (subFDRep W T' hT') :=
        isoOfEquivariant
          (LinearEquiv.prodCongr (fdRepIsoToLinearEquiv eU) (fdRepIsoToLinearEquiv eT))
          (fun g => LinearMap.ext fun ⟨u, t⟩ =>
            Prod.ext (fdRepHom_comm_apply eU.hom g u) (fdRepHom_comm_apply eT.hom g t))
      exact ⟨eV ≪≫ eProd ≪≫ eW.symm⟩

/-- Two finite-dimensional complex representations of a finite group are isomorphic if and only if
they have the same character. -/
theorem nonempty_iso_iff_character_eq [Fintype G] (V W : FDRep ℂ G) :
    Nonempty (V ≅ W) ↔ V.character = W.character :=
  ⟨fun ⟨e⟩ => FDRep.char_iso e, nonempty_iso_of_character_eq⟩

/-- Induction preserves isomorphisms of finite-dimensional representations. -/
def indFDRepIso [Finite G] (H : Subgroup G) {W₁ W₂ : FDRep ℂ H} (e : W₁ ≅ W₂) :
    indFDRep H W₁ ≅ indFDRep H W₂ := by
  let e₁ := coindEquivFin H W₁
  let e₂ := coindEquivFin H W₂
  let le := fdRepIsoToLinearEquiv e
  let mapCoind : Representation.coindV H.subtype W₁.ρ ≃ₗ[ℂ]
      Representation.coindV H.subtype W₂.ρ :=
    { toFun := fun f =>
        ⟨fun g => le (f.1 g),
          (Representation.mem_coindV H.subtype W₂.ρ _).mpr fun h g => by
            have hf := (Representation.mem_coindV H.subtype W₁.ρ f.1).mp f.2 h g
            rw [hf]
            exact fdRepHom_comm_apply e.hom h (f.1 g)⟩
      invFun := fun f =>
        ⟨fun g => le.symm (f.1 g),
          (Representation.mem_coindV H.subtype W₁.ρ _).mpr fun h g => by
            have hf := (Representation.mem_coindV H.subtype W₂.ρ f.1).mp f.2 h g
            rw [hf]
            exact fdRepHom_comm_apply e.inv h (f.1 g)⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add le _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul le _ _)
      left_inv := fun f => Subtype.ext (funext fun g => le.symm_apply_apply (f.1 g))
      right_inv := fun f => Subtype.ext (funext fun g => le.apply_symm_apply (f.1 g)) }
  exact isoOfEquivariant ((e₁.symm.trans mapCoind).trans e₂) fun g => LinearMap.ext fun v => by
    change e₂ (mapCoind (e₁.symm ((indFDRep H W₁).ρ g v))) =
      (indFDRep H W₂).ρ g (e₂ (mapCoind (e₁.symm v)))
    have h1 : (indFDRep H W₁).ρ g v = e₁ (Representation.coind H.subtype W₁.ρ g (e₁.symm v)) := rfl
    have h2 : (indFDRep H W₂).ρ g (e₂ (mapCoind (e₁.symm v))) =
        e₂ (Representation.coind H.subtype W₂.ρ g (e₂.symm (e₂ (mapCoind (e₁.symm v))))) := rfl
    rw [h1, h2, e₁.symm_apply_apply, e₂.symm_apply_apply]
    congr 1

/-- Dimension formula for induced representations:
`dim (Ind_H^G W) = [G : H] * dim W`. -/
theorem finrank_indFDRep [Finite G] (H : Subgroup G) (W : FDRep ℂ H) :
    Module.finrank ℂ (indFDRep H W) = H.index * Module.finrank ℂ W := by
  have : Fintype G := Fintype.ofFinite G
  have h1 : ((Module.finrank ℂ (indFDRep H W) : ℕ) : ℂ) =
      ((H.index * Module.finrank ℂ W : ℕ) : ℂ) := by
    rw [← FDRep.char_one (indFDRep H W), character_indFDRep, indClassFun_one, FDRep.char_one]
    push_cast
    rfl
  exact_mod_cast h1

end RepUtils

/-! ## Subgroup Conjugation, Mackey Subgroups, and Basic Induction Identities -/

section Conjugation

variable {G : Type*} [Group G]

/-- Representative of a double coset `q : DoubleCoset.Quotient K H`. -/
def doubleCosetRep (K H : Subgroup G) (q : DoubleCoset.Quotient (K : Set G) (H : Set G)) : G :=
  Quotient.out q

theorem mk_doubleCosetRep (K H : Subgroup G) (q : DoubleCoset.Quotient (K : Set G) (H : Set G)) :
    DoubleCoset.mk K H (doubleCosetRep K H q) = q :=
  DoubleCoset.out_eq' q

/-- The conjugate subgroup `s H s⁻¹` of `H ≤ G` by `s ∈ G`. -/
def conjSubgroup (s : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj s).toMonoidHom

@[simp]
theorem mem_conjSubgroup {s : G} {H : Subgroup G} {g : G} :
    g ∈ conjSubgroup s H ↔ s⁻¹ * g * s ∈ H := by
  simp only [conjSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have : s⁻¹ * (s * h * s⁻¹) * s = h := by group
    simpa [this] using hh
  · intro hg
    exact ⟨s⁻¹ * g * s, hg, by group⟩

@[simp]
theorem conjSubgroup_one (H : Subgroup G) : conjSubgroup (1 : G) H = H := by
  ext g
  simp

theorem conjSubgroup_mul (s t : G) (H : Subgroup G) :
    conjSubgroup (s * t) H = conjSubgroup s (conjSubgroup t H) := by
  ext g
  simp only [mem_conjSubgroup]
  have : (s * t)⁻¹ * g * (s * t) = t⁻¹ * (s⁻¹ * g * s) * t := by group
  rw [this]

theorem conjSubgroup_eq_self_of_normal (H : Subgroup G) [H.Normal] (s : G) :
    conjSubgroup s H = H := by
  ext g
  simp only [mem_conjSubgroup]
  exact ⟨fun h => by simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹H.Normal› _ h s,
    fun h => by simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹H.Normal› _ h s⟩

theorem conjSubgroup_eq_self_of_mem {H : Subgroup G} {s : G} (hs : s ∈ H) :
    conjSubgroup s H = H := by
  ext g
  simp only [mem_conjSubgroup]
  exact ⟨fun h => by
    have : g = s * (s⁻¹ * g * s) * s⁻¹ := by group
    rw [this]
    exact H.mul_mem (H.mul_mem hs h) (H.inv_mem hs),
    fun h => H.mul_mem (H.mul_mem (H.inv_mem hs) h) hs⟩

/-- Canonical group isomorphism `s H s⁻¹ ≃* H` sending `x ↦ s⁻¹ x s`. -/
def conjSubgroupEquiv (s : G) (H : Subgroup G) : conjSubgroup s H ≃* H where
  toFun x := ⟨s⁻¹ * x.1 * s, mem_conjSubgroup.mp x.2⟩
  invFun h := ⟨s * h.1 * s⁻¹, mem_conjSubgroup.mpr (by simp [mul_assoc])⟩
  left_inv x := Subtype.ext (by group)
  right_inv h := Subtype.ext (by group)
  map_mul' x y := Subtype.ext (by change s⁻¹ * (x.1 * y.1) * s = (s⁻¹ * x.1 * s) * (s⁻¹ * y.1 * s); group)

/-- The conjugate class function `ˢφ : s H s⁻¹ → ℂ` defined by `(ˢφ)(x) = φ(s⁻¹ x s)`. -/
def conjClassFun (s : G) (H : Subgroup G) (φ : H → ℂ) : conjSubgroup s H → ℂ :=
  fun x => φ (conjSubgroupEquiv s H x)

theorem conjClassFun_mem_classFunctions (s : G) (H : Subgroup G) {φ : H → ℂ}
    (hφ : φ ∈ classFunctions H) : conjClassFun s H φ ∈ classFunctions (conjSubgroup s H) := by
  intro x y
  change φ (conjSubgroupEquiv s H (y * x * y⁻¹)) = φ (conjSubgroupEquiv s H x)
  rw [map_mul, map_mul, map_inv]
  exact hφ (conjSubgroupEquiv s H x) (conjSubgroupEquiv s H y)

/-- The conjugate representation `ˢW : FDRep ℂ (s H s⁻¹)` defined by `(ˢW).ρ(x) = W.ρ(s⁻¹ x s)`. -/
def conjFDRep (s : G) (H : Subgroup G) (W : FDRep ℂ H) : FDRep ℂ (conjSubgroup s H) :=
  pullbackFDRep (conjSubgroupEquiv s H).toMonoidHom W

@[simp]
theorem character_conjFDRep (s : G) (H : Subgroup G) (W : FDRep ℂ H) :
    (conjFDRep s H W).character = conjClassFun s H W.character :=
  rfl

theorem simple_conjFDRep (s : G) (H : Subgroup G) (W : FDRep ℂ H) [Simple W] :
    Simple (conjFDRep s H W) :=
  simple_pullbackFDRep_of_surjective (conjSubgroupEquiv s H).surjective W

/-- Canonical group isomorphism `L.subgroupOf K ≃* L` when `L ≤ K`. -/
def subgroupOfEquiv {L K : Subgroup G} (hLK : L ≤ K) : L.subgroupOf K ≃* L where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, hLK x.2⟩, x.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl

/-- The Mackey intersection subgroup `(s H s⁻¹) ∩ K` viewed as a subgroup of `K`. -/
def mackeySubgroup (K H : Subgroup G) (s : G) : Subgroup K :=
  (conjSubgroup s H).subgroupOf K

@[simp]
theorem mem_mackeySubgroup {K H : Subgroup G} {s : G} {k : K} :
    k ∈ mackeySubgroup K H s ↔ s⁻¹ * k.1 * s ∈ H := by
  simp [mackeySubgroup, Subgroup.mem_subgroupOf, mem_conjSubgroup]

/-- Canonical group isomorphism `mackeySubgroup K H s ≃* (K ⊓ conjSubgroup s H : Subgroup G)`. -/
def mackeySubgroupEquiv (K H : Subgroup G) (s : G) :
    mackeySubgroup K H s ≃* (K ⊓ conjSubgroup s H : Subgroup G) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The conjugation homomorphism `K ∩ s H s⁻¹ →* H`, `x ↦ s⁻¹ x s`. -/
def mackeyConjHom (K H : Subgroup G) (s : G) : mackeySubgroup K H s →* H where
  toFun x := ⟨s⁻¹ * x.1.1 * s, mem_mackeySubgroup.mp x.2⟩
  map_one' := Subtype.ext (by change s⁻¹ * 1 * s = 1; group)
  map_mul' x y := Subtype.ext (by
    change s⁻¹ * (x.1.1 * y.1.1) * s = (s⁻¹ * x.1.1 * s) * (s⁻¹ * y.1.1 * s)
    group)

/-- The restricted conjugate function `Res^{s H s⁻¹}_{K ∩ s H s⁻¹} (ˢφ)` on `mackeySubgroup K H s`. -/
def mackeyConjClassFun (K H : Subgroup G) (s : G) (φ : H → ℂ) :
    mackeySubgroup K H s → ℂ :=
  fun x => φ (mackeyConjHom K H s x)

/-- The restricted conjugate representation `Res^{s H s⁻¹}_{K ∩ s H s⁻¹} (ˢW)` on
`mackeySubgroup K H s`. -/
def mackeyConjFDRep (K H : Subgroup G) (s : G) (W : FDRep ℂ H) :
    FDRep ℂ (mackeySubgroup K H s) :=
  pullbackFDRep (mackeyConjHom K H s) W

@[simp]
theorem character_mackeyConjFDRep (K H : Subgroup G) (s : G) (W : FDRep ℂ H) :
    (mackeyConjFDRep K H s W).character = mackeyConjClassFun K H s W.character :=
  rfl

/-- Compatibility of `mackeyConjClassFun` with `conjClassFun` on `K ⊓ conjSubgroup s H`. -/
theorem mackeyConjClassFun_eq_conjClassFun (K H : Subgroup G) (s : G) (φ : H → ℂ)
    (x : mackeySubgroup K H s) :
    mackeyConjClassFun K H s φ x = conjClassFun s H φ ⟨x.1.1, x.2⟩ :=
  rfl

/-- **Projection (Push-Pull) Formula** for induced class functions:
`Ind_H^G (φ * Res_H^G ψ) = (Ind_H^G φ) * ψ` for `ψ ∈ classFunctions G`. -/
theorem indClassFun_mul_resClassFun [Fintype G] (H : Subgroup G) (φ : H → ℂ)
    {ψ : G → ℂ} (hψ : ψ ∈ classFunctions G) :
    indClassFun H (φ * resClassFun H ψ) = indClassFun H φ * ψ := by
  classical
  ext g
  simp only [indClassFun, Pi.mul_apply, resClassFun]
  have hterm : ∀ x : G,
      (if h : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, h⟩ * ψ (x⁻¹ * g * x) else 0) =
      (if h : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, h⟩ else 0) * ψ g := by
    intro x
    by_cases hx : x⁻¹ * g * x ∈ H
    · rw [dite_eq_left hx, dite_eq_left hx]
      have hψx : ψ (x⁻¹ * g * x) = ψ g := by simpa using hψ g x⁻¹
      rw [hψx]
    · rw [dite_eq_right hx, dite_eq_right hx, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  ring

/-- **Transitivity of Induction** for class functions:
for `L ≤ K ≤ G` and `φ : L → ℂ`,
`Ind_K^G (Ind_{L ∩ K}^K (φ ∘ subgroupOfEquiv)) = Ind_L^G φ`. -/
theorem indClassFun_trans [Fintype G] {L K : Subgroup G} (hLK : L ≤ K)
    [Fintype K] [Fintype L] (φ : L → ℂ) :
    indClassFun K (indClassFun (L.subgroupOf K) (fun x => φ (subgroupOfEquiv hLK x))) =
      indClassFun L φ := by
  classical
  have : Fintype (L.subgroupOf K) := Fintype.ofFinite _
  let S := completeIrrSystem G
  refine eq_of_forall_charInner_irr_eq S
    (indClassFun_mem_classFunctions K _) (indClassFun_mem_classFunctions L _) fun i => ?_
  have hχ : (S.rep i).character ∈ classFunctions G := fun g h => (S.rep i).char_conj g h
  rw [frobenius_reciprocity_classFun K _ hχ,
    frobenius_reciprocity_classFun (L.subgroupOf K) _ (resClassFun_mem_classFunctions K hχ),
    frobenius_reciprocity_classFun L _ hχ]
  unfold charInner
  have hcard : Nat.card (L.subgroupOf K) = Nat.card L :=
    Nat.card_congr (subgroupOfEquiv hLK).toEquiv
  rw [hcard]
  congr 1
  exact Fintype.sum_equiv (subgroupOfEquiv hLK).toEquiv _ _ fun _ => rfl

end Conjugation

/-! ## Mackey's Restriction-Induction Formula -/

section MackeyRestriction

variable {G : Type*} [Group G]

open scoped Classical in
/-- Fiber counting lemma on a double coset `K s H`: for any `f : G → ℂ`,
`|K ∩ s H s⁻¹| * ∑_{x ∈ G, K x H = K s H} f x = ∑_{y : K} ∑_{h : H} f (y * s * h)`. -/
private theorem card_mackeySubgroup_mul_sum_doubleCoset [Fintype G]
    (K H : Subgroup G) [Fintype K] [Fintype H] (s : G) (f : G → ℂ) :
    (Nat.card (mackeySubgroup K H s) : ℂ) *
      ∑ x ∈ Finset.univ.filter (fun x : G =>
        DoubleCoset.mk K H x = DoubleCoset.mk K H s), f x =
      ∑ y : K, ∑ h : H, f (y.1 * s * h.1) := by
  let D : Finset G := Finset.univ.filter (fun x : G =>
    DoubleCoset.mk K H x = DoubleCoset.mk K H s)
  let φ : K × H → G := fun p => p.1.1 * s * p.2.1
  have hmaps : ∀ p ∈ (Finset.univ : Finset (K × H)), φ p ∈ D := by
    intro ⟨y, h⟩ _
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    rw [DoubleCoset.eq]
    exact ⟨y⁻¹, K.inv_mem y.2, h⁻¹, H.inv_mem h.2, by group⟩
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_fiberwise_of_maps_to (g := φ) hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_eq : DoubleCoset.mk K H x = DoubleCoset.mk K H s := (Finset.mem_filter.mp hx).2
  obtain ⟨k₀, hk₀, h₀, hh₀, hs_eq⟩ := DoubleCoset.eq.mp hx_eq
  let y₀ : K := ⟨k₀⁻¹, K.inv_mem hk₀⟩
  let h₀' : H := ⟨h₀⁻¹, H.inv_mem hh₀⟩
  have hx_repr : y₀.1 * s * h₀'.1 = x := by
    simp only [y₀, h₀', hs_eq]
    group
  have hconst : ∀ p ∈ Finset.univ.filter (fun p : K × H => φ p = x), f (φ p) = f x := by
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let fib := {p : K × H // p ∈ Finset.univ.filter (fun p : K × H => φ p = x)}
  have hEquiv : mackeySubgroup K H s ≃ fib :=
    { toFun := fun u =>
        ⟨(y₀ * u.1, ⟨s⁻¹ * u.1.1⁻¹ * s * h₀'.1,
            H.mul_mem (by
              have hu : s⁻¹ * u.1.1 * s ∈ H := mem_mackeySubgroup.mp u.2
              have : s⁻¹ * u.1.1⁻¹ * s = (s⁻¹ * u.1.1 * s)⁻¹ := by group
              rw [this]; exact H.inv_mem hu) h₀'.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change y₀.1 * u.1.1 * s * (s⁻¹ * u.1.1⁻¹ * s * h₀'.1) = x
            rw [← hx_repr]; group⟩⟩
      invFun := fun ⟨⟨y, h⟩, hp⟩ =>
        have hEq : y.1 * s * h.1 = y₀.1 * s * h₀'.1 :=
          (Finset.mem_filter.mp hp).2.trans hx_repr.symm
        ⟨y₀⁻¹ * y, mem_mackeySubgroup.mpr (by
          have : s⁻¹ * (y₀⁻¹ * y).1 * s = h₀'.1 * h.1⁻¹ := by
            have h1 : y₀.1⁻¹ * y.1 * s = s * h₀'.1 * h.1⁻¹ := by
              calc y₀.1⁻¹ * y.1 * s
                  = y₀.1⁻¹ * (y.1 * s * h.1) * h.1⁻¹ := by group
                _ = y₀.1⁻¹ * (y₀.1 * s * h₀'.1) * h.1⁻¹ := by rw [hEq]
                _ = s * h₀'.1 * h.1⁻¹ := by group
            calc s⁻¹ * (y₀⁻¹ * y).1 * s
                = s⁻¹ * (y₀.1⁻¹ * y.1 * s) := by
                  simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
              _ = s⁻¹ * (s * h₀'.1 * h.1⁻¹) := by rw [h1]
              _ = h₀'.1 * h.1⁻¹ := by group
          rw [this]
          exact H.mul_mem h₀'.2 (H.inv_mem h.2))⟩
      left_inv := fun u => Subtype.ext (Subtype.ext (by simp))
      right_inv := fun ⟨⟨y, h⟩, hp⟩ => by
        have hEq : y.1 * s * h.1 = y₀.1 * s * h₀'.1 :=
          (Finset.mem_filter.mp hp).2.trans hx_repr.symm
        apply Subtype.ext
        ext
        · change (y₀ * (y₀⁻¹ * y)).1 = y.1
          simp
        · change s⁻¹ * (y₀⁻¹ * y).1⁻¹ * s * h₀'.1 = h.1
          have h1 : s * h.1 = y.1⁻¹ * y₀.1 * s * h₀'.1 := by
            calc s * h.1 = y.1⁻¹ * (y.1 * s * h.1) := by group
              _ = y.1⁻¹ * (y₀.1 * s * h₀'.1) := by rw [hEq]
              _ = y.1⁻¹ * y₀.1 * s * h₀'.1 := by group
          calc s⁻¹ * (y₀⁻¹ * y).1⁻¹ * s * h₀'.1
              = s⁻¹ * (y.1⁻¹ * y₀.1 * s * h₀'.1) := by simp [mul_assoc]
            _ = s⁻¹ * (s * h.1) := by rw [← h1]
            _ = h.1 := by group }
  have hcard : Nat.card (mackeySubgroup K H s) =
      (Finset.univ.filter (fun p : K × H => φ p = x)).card := by
    rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact_mod_cast hcard

open scoped Classical in
/-- The Mackey summand `Ind_{K ∩ s H s⁻¹}^K (ˢφ)` equals the double-coset contribution of `K s H`
to `Ind_H^G φ` on `K`. -/
private theorem indClassFun_mackey_eq_doubleCoset_sum [Fintype G]
    (K H : Subgroup G) [Fintype K] [Fintype H] (s : G)
    {φ : H → ℂ} (hφ : φ ∈ classFunctions H) (k : K) :
    indClassFun (mackeySubgroup K H s) (mackeyConjClassFun K H s φ) k =
      (Nat.card H : ℂ)⁻¹ *
        ∑ x ∈ Finset.univ.filter (fun x : G => DoubleCoset.mk K H x = DoubleCoset.mk K H s),
          if h : x⁻¹ * k.1 * x ∈ H then φ ⟨x⁻¹ * k.1 * x, h⟩ else 0 := by
  let f : G → ℂ := fun x => if h : x⁻¹ * k.1 * x ∈ H then φ ⟨x⁻¹ * k.1 * x, h⟩ else 0
  have hH_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne'
  have hL_ne : (Nat.card (mackeySubgroup K H s) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := mackeySubgroup K H s)).ne'
  have hfib := card_mackeySubgroup_mul_sum_doubleCoset K H s f
  have hconst_h : ∀ (y : K) (h : H), f (y.1 * s * h.1) = f (y.1 * s) := by
    intro y h
    have hconj : (y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1) =
        h.1⁻¹ * ((y.1 * s)⁻¹ * k.1 * (y.1 * s)) * h.1 := by group
    simp only [f]
    by_cases hmem : (y.1 * s)⁻¹ * k.1 * (y.1 * s) ∈ H
    · have hmem' : (y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1) ∈ H := by
        rw [hconj]
        exact H.mul_mem (H.mul_mem (H.inv_mem h.2) hmem) h.2
      rw [dite_eq_left hmem', dite_eq_left hmem]
      have harg : (⟨(y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1), hmem'⟩ : H) =
          h⁻¹ * ⟨(y.1 * s)⁻¹ * k.1 * (y.1 * s), hmem⟩ * h⁻¹⁻¹ :=
        Subtype.ext (by change (y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1) =
          h.1⁻¹ * ((y.1 * s)⁻¹ * k.1 * (y.1 * s)) * h.1⁻¹⁻¹; group)
      rw [harg]
      exact hφ ⟨(y.1 * s)⁻¹ * k.1 * (y.1 * s), hmem⟩ h⁻¹
    · have hmem' : (y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1) ∉ H := by
        intro hc
        rw [hconj] at hc
        apply hmem
        have : (y.1 * s)⁻¹ * k.1 * (y.1 * s) =
            h.1 * (h.1⁻¹ * ((y.1 * s)⁻¹ * k.1 * (y.1 * s)) * h.1) * h.1⁻¹ := by group
        rw [this]
        exact H.mul_mem (H.mul_mem h.2 hc) (H.inv_mem h.2)
      rw [dite_eq_right hmem', dite_eq_right hmem]
  have hrhs : ∑ y : K, ∑ h : H, f (y.1 * s * h.1) = (Nat.card H : ℂ) * ∑ y : K, f (y.1 * s) := by
    simp_rw [hconst_h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ← Finset.mul_sum]
  have hsum_y : ∑ y : K, f (y.1 * s) =
      ∑ y : K, if h : y⁻¹ * k * y ∈ mackeySubgroup K H s then
        mackeyConjClassFun K H s φ ⟨y⁻¹ * k * y, h⟩ else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hEq : (y.1 * s)⁻¹ * k.1 * (y.1 * s) = s⁻¹ * (y⁻¹ * k * y).1 * s := by
      simp [mul_assoc]
    simp only [f]
    by_cases hmem : y⁻¹ * k * y ∈ mackeySubgroup K H s
    · have hmem' : (y.1 * s)⁻¹ * k.1 * (y.1 * s) ∈ H := by
        rw [hEq]; exact mem_mackeySubgroup.mp hmem
      rw [dite_eq_left hmem', dite_eq_left hmem]
      change φ ⟨(y.1 * s)⁻¹ * k.1 * (y.1 * s), hmem'⟩ = φ ⟨s⁻¹ * (y⁻¹ * k * y).1 * s, _⟩
      congr 1
      exact Subtype.ext hEq
    · have hmem' : (y.1 * s)⁻¹ * k.1 * (y.1 * s) ∉ H := by
        rw [hEq]; exact fun hc => hmem (mem_mackeySubgroup.mpr hc)
      rw [dite_eq_right hmem', dite_eq_right hmem]
  let S_dc : ℂ := ∑ x ∈ Finset.univ.filter (fun x : G => DoubleCoset.mk K H x = DoubleCoset.mk K H s), f x
  let S_K : ℂ := ∑ y : K, if h : y⁻¹ * k * y ∈ mackeySubgroup K H s then
    mackeyConjClassFun K H s φ ⟨y⁻¹ * k * y, h⟩ else 0
  have hrel : (Nat.card (mackeySubgroup K H s) : ℂ) * S_dc = (Nat.card H : ℂ) * S_K := by
    show (Nat.card (mackeySubgroup K H s) : ℂ) *
        ∑ x ∈ Finset.univ.filter (fun x : G => DoubleCoset.mk K H x = DoubleCoset.mk K H s), f x =
      (Nat.card H : ℂ) *
        ∑ y : K, if h : y⁻¹ * k * y ∈ mackeySubgroup K H s then
          mackeyConjClassFun K H s φ ⟨y⁻¹ * k * y, h⟩ else 0
    rw [hfib, hrhs, hsum_y]
  have hcalc := congrArg (fun z => (Nat.card H : ℂ)⁻¹ * ((Nat.card (mackeySubgroup K H s) : ℂ)⁻¹ * z)) hrel
  have hl : (Nat.card H : ℂ)⁻¹ * ((Nat.card (mackeySubgroup K H s) : ℂ)⁻¹ *
      ((Nat.card (mackeySubgroup K H s) : ℂ) * S_dc)) = (Nat.card H : ℂ)⁻¹ * S_dc := by
    rw [← mul_assoc (Nat.card (mackeySubgroup K H s) : ℂ)⁻¹, inv_mul_cancel₀ hL_ne, one_mul]
  have hr : (Nat.card H : ℂ)⁻¹ * ((Nat.card (mackeySubgroup K H s) : ℂ)⁻¹ *
      ((Nat.card H : ℂ) * S_K)) = (Nat.card (mackeySubgroup K H s) : ℂ)⁻¹ * S_K := by
    calc (Nat.card H : ℂ)⁻¹ * ((Nat.card (mackeySubgroup K H s) : ℂ)⁻¹ * ((Nat.card H : ℂ) * S_K))
        = ((Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)) *
            ((Nat.card (mackeySubgroup K H s) : ℂ)⁻¹ * S_K) := by ring
      _ = 1 * ((Nat.card (mackeySubgroup K H s) : ℂ)⁻¹ * S_K) := by rw [inv_mul_cancel₀ hH_ne]
      _ = (Nat.card (mackeySubgroup K H s) : ℂ)⁻¹ * S_K := one_mul _
  rw [hl, hr] at hcalc
  exact hcalc.symm

/-- The Mackey summand `Ind_{K ∩ s H s⁻¹}^K (ˢφ)` depends only on the double coset `K s H`. -/
theorem indClassFun_mackey_congr [Fintype G] (K H : Subgroup G) [Fintype K] [Fintype H]
    {s₁ s₂ : G} (hs : DoubleCoset.mk K H s₁ = DoubleCoset.mk K H s₂)
    {φ : H → ℂ} (hφ : φ ∈ classFunctions H) :
    indClassFun (mackeySubgroup K H s₁) (mackeyConjClassFun K H s₁ φ) =
      indClassFun (mackeySubgroup K H s₂) (mackeyConjClassFun K H s₂ φ) := by
  ext k
  rw [indClassFun_mackey_eq_doubleCoset_sum K H s₁ hφ k,
    indClassFun_mackey_eq_doubleCoset_sum K H s₂ hφ k, hs]

/-- **Mackey's Restriction-Induction Formula for Class Functions**
(Serre §7.3 Prop. 22; Isaacs Problem 5.6; Curtis–Reiner Vol. I §10B):
for subgroups `K, H ≤ G` of a finite group `G` and a class function `φ ∈ classFunctions H`,
`Res_K^G (Ind_H^G φ) = ∑_{q ∈ K \ G / H} Ind_{K ∩ s H s⁻¹}^K (Res^{s H s⁻¹}_{K ∩ s H s⁻¹} (ˢφ))`,
where `s = doubleCosetRep K H q`. -/
theorem mackey_restriction_classFun [Fintype G] (K H : Subgroup G) [Fintype K] [Fintype H]
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    {φ : H → ℂ} (hφ : φ ∈ classFunctions H) (k : K) :
    resClassFun K (indClassFun H φ) k =
      ∑ q : DoubleCoset.Quotient (K : Set G) (H : Set G),
        indClassFun (mackeySubgroup K H (doubleCosetRep K H q))
          (mackeyConjClassFun K H (doubleCosetRep K H q) φ) k := by
  classical
  have hterm : ∀ q : DoubleCoset.Quotient (K : Set G) (H : Set G),
      indClassFun (mackeySubgroup K H (doubleCosetRep K H q))
          (mackeyConjClassFun K H (doubleCosetRep K H q) φ) k =
        (Nat.card H : ℂ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : G => DoubleCoset.mk K H x = q),
            if h : x⁻¹ * k.1 * x ∈ H then φ ⟨x⁻¹ * k.1 * x, h⟩ else 0 := by
    intro q
    rw [indClassFun_mackey_eq_doubleCoset_sum K H (doubleCosetRep K H q) hφ k,
      mk_doubleCosetRep K H q]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_fiberwise_of_maps_to (g := DoubleCoset.mk K H)
    (fun _ _ => Finset.mem_univ _)]
  rfl

/-- **Mackey's Restriction-Induction Formula for Representations**
(Serre §7.3 Prop. 22; Curtis–Reiner Vol. I §10B):
explicit isomorphism in `FDRep ℂ K` between `Res_K^G (Ind_H^G W)` and the direct sum over double
cosets `q ∈ K \ G / H` of `Ind_{K ∩ s H s⁻¹}^K (Res (ˢW))` where `s = doubleCosetRep K H q`. -/
def mackey_restriction_iso [Finite G] (K H : Subgroup G)
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    (W : FDRep ℂ H) :
    resFDRep K (indFDRep H W) ≅
      piFDRep (fun q : DoubleCoset.Quotient (K : Set G) (H : Set G) =>
        indFDRep (mackeySubgroup K H (doubleCosetRep K H q))
          (mackeyConjFDRep K H (doubleCosetRep K H q) W)) := by
  classical
  let Q := DoubleCoset.Quotient (K : Set G) (H : Set G)
  let sRep : Q → G := doubleCosetRep K H
  let FRep : Q → FDRep ℂ K := fun q =>
    indFDRep (mackeySubgroup K H (sRep q)) (mackeyConjFDRep K H (sRep q) W)
  let eInd := coindEquivFin H W
  let eIndQ : ∀ q : Q,
      Representation.coindV (mackeySubgroup K H (sRep q)).subtype
          (mackeyConjFDRep K H (sRep q) W).ρ ≃ₗ[ℂ] FRep q :=
    fun q => coindEquivFin (mackeySubgroup K H (sRep q)) (mackeyConjFDRep K H (sRep q) W)
  let eFinPi := piEquivFin FRep
  have hdecomp : ∀ g : G, ∃ (h : H) (k : K),
      g = h.1 * (sRep (DoubleCoset.mk K H g⁻¹))⁻¹ * k.1 := by
    intro g
    obtain ⟨k, hk, h, hh, hEq⟩ := DoubleCoset.mk_out_eq_mul K H g⁻¹
    refine ⟨⟨h, hh⟩, ⟨k, hk⟩, ?_⟩
    have hinv : (sRep (DoubleCoset.mk K H g⁻¹))⁻¹ = h⁻¹ * g * k⁻¹ := by
      change (Quotient.out (DoubleCoset.mk K H g⁻¹))⁻¹ = h⁻¹ * g * k⁻¹
      rw [hEq]; group
    rw [hinv]; group
  let pickH : G → H := fun g => Classical.choose (hdecomp g)
  let pickK : G → K := fun g => Classical.choose (Classical.choose_spec (hdecomp g))
  have hpick : ∀ g : G, g = (pickH g).1 * (sRep (DoubleCoset.mk K H g⁻¹))⁻¹ * (pickK g).1 :=
    fun g => Classical.choose_spec (Classical.choose_spec (hdecomp g))
  let toCoind : Representation.coindV H.subtype W.ρ →ₗ[ℂ]
      ∀ q : Q, Representation.coindV (mackeySubgroup K H (sRep q)).subtype
        (mackeyConjFDRep K H (sRep q) W).ρ :=
    { toFun := fun f q =>
        ⟨fun k : K => f.1 ((sRep q)⁻¹ * k.1),
          (Representation.mem_coindV _ _ _).mpr fun x k => by
            have hmem := (Representation.mem_coindV H.subtype W.ρ f.1).mp f.2
              (mackeyConjHom K H (sRep q) x) ((sRep q)⁻¹ * k.1)
            have harg : H.subtype (mackeyConjHom K H (sRep q) x) * ((sRep q)⁻¹ * k.1) =
                (sRep q)⁻¹ * ((mackeySubgroup K H (sRep q)).subtype x * k).1 := by
              change ((sRep q)⁻¹ * x.1.1 * sRep q) * ((sRep q)⁻¹ * k.1) =
                (sRep q)⁻¹ * (x.1.1 * k.1)
              group
            rw [← harg]
            exact hmem⟩
      map_add' := fun _ _ => funext fun _ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => funext fun _ => Subtype.ext (funext fun _ => rfl) }
  have hinv_wellDef : ∀ (F : ∀ q : Q, Representation.coindV (mackeySubgroup K H (sRep q)).subtype
        (mackeyConjFDRep K H (sRep q) W).ρ)
      (q : Q) (h : H) (k : K) (g : G),
      g = h.1 * (sRep q)⁻¹ * k.1 →
      W.ρ (pickH g) ((F (DoubleCoset.mk K H g⁻¹)).1 (pickK g)) = W.ρ h ((F q).1 k) := by
    intro F q h k g hg
    have hq : DoubleCoset.mk K H g⁻¹ = q := by
      have h1 : DoubleCoset.mk K H g⁻¹ = DoubleCoset.mk K H (sRep q) := by
        rw [DoubleCoset.eq]
        refine ⟨k.1, k.2, h.1, h.2, ?_⟩
        rw [hg]; group
      rw [h1, mk_doubleCosetRep K H q]
    subst hq
    let s := sRep (DoubleCoset.mk K H g⁻¹)
    have hEq : (pickH g).1 * s⁻¹ * (pickK g).1 = h.1 * s⁻¹ * k.1 := (hpick g).symm.trans hg
    let x : K := pickK g * k⁻¹
    have hconj : s⁻¹ * x.1 * s = (pickH g)⁻¹.1 * h.1 := by
      have hmul : s⁻¹ * (pickK g).1 = (pickH g).1⁻¹ * (h.1 * s⁻¹ * k.1) := by
        calc s⁻¹ * (pickK g).1
            = (pickH g).1⁻¹ * ((pickH g).1 * s⁻¹ * (pickK g).1) := by group
          _ = (pickH g).1⁻¹ * (h.1 * s⁻¹ * k.1) := by rw [hEq]
      change s⁻¹ * ((pickK g).1 * k.1⁻¹) * s = (pickH g).1⁻¹ * h.1
      calc s⁻¹ * ((pickK g).1 * k.1⁻¹) * s
          = (s⁻¹ * (pickK g).1) * k.1⁻¹ * s := by group
        _ = ((pickH g).1⁻¹ * (h.1 * s⁻¹ * k.1)) * k.1⁻¹ * s := by rw [hmul]
        _ = (pickH g).1⁻¹ * h.1 := by group
    have hx_mem : x ∈ mackeySubgroup K H s := by
      rw [mem_mackeySubgroup, hconj]
      exact H.mul_mem (H.inv_mem (pickH g).2) h.2
    have hxk : (mackeySubgroup K H s).subtype ⟨x, hx_mem⟩ * k = pickK g := by
      simp [x]
    have hF := (Representation.mem_coindV (mackeySubgroup K H s).subtype
      (mackeyConjFDRep K H s W).ρ (F (DoubleCoset.mk K H g⁻¹)).1).mp
      (F (DoubleCoset.mk K H g⁻¹)).2 ⟨x, hx_mem⟩ k
    rw [hxk] at hF
    rw [hF]
    have hhom : mackeyConjHom K H s ⟨x, hx_mem⟩ = (pickH g)⁻¹ * h := Subtype.ext hconj
    change W.ρ (pickH g) (W.ρ (mackeyConjHom K H s ⟨x, hx_mem⟩) ((F _).1 k)) = _
    rw [hhom]
    have hm := congrArg (fun (T : Module.End ℂ W) => T ((F (DoubleCoset.mk K H g⁻¹)).1 k))
      (W.ρ.map_mul (pickH g) ((pickH g)⁻¹ * h)).symm
    change W.ρ (pickH g) (W.ρ ((pickH g)⁻¹ * h) ((F _).1 k)) =
      W.ρ (pickH g * ((pickH g)⁻¹ * h)) ((F _).1 k) at hm
    rw [hm, mul_inv_cancel_left]
  let fromCoind : (∀ q : Q, Representation.coindV (mackeySubgroup K H (sRep q)).subtype
        (mackeyConjFDRep K H (sRep q) W).ρ) → Representation.coindV H.subtype W.ρ :=
    fun F =>
      ⟨fun g => W.ρ (pickH g) ((F (DoubleCoset.mk K H g⁻¹)).1 (pickK g)),
        (Representation.mem_coindV H.subtype W.ρ _).mpr fun h g => by
          have hdecomp_hg : H.subtype h * g = (h * pickH g).1 *
              (sRep (DoubleCoset.mk K H g⁻¹))⁻¹ * (pickK g).1 := by
            change h.1 * g = h.1 * (pickH g).1 * (sRep (DoubleCoset.mk K H g⁻¹))⁻¹ * (pickK g).1
            conv_lhs => rw [hpick g]
            group
          rw [hinv_wellDef F (DoubleCoset.mk K H g⁻¹) (h * pickH g) (pickK g)
            (H.subtype h * g) hdecomp_hg, map_mul]
          rfl⟩
  let coindEquiv : Representation.coindV H.subtype W.ρ ≃ₗ[ℂ]
      ∀ q : Q, Representation.coindV (mackeySubgroup K H (sRep q)).subtype
        (mackeyConjFDRep K H (sRep q) W).ρ :=
    { toFun := toCoind
      map_add' := map_add toCoind
      map_smul' := map_smul toCoind
      invFun := fromCoind
      left_inv := fun f => Subtype.ext (funext fun g => by
        change W.ρ (pickH g) (f.1 ((sRep (DoubleCoset.mk K H g⁻¹))⁻¹ * (pickK g).1)) = f.1 g
        have hf := (Representation.mem_coindV H.subtype W.ρ f.1).mp f.2
          (pickH g) ((sRep (DoubleCoset.mk K H g⁻¹))⁻¹ * (pickK g).1)
        rw [← hf]
        exact congrArg f.1 (by
          change (pickH g).1 * ((sRep (DoubleCoset.mk K H g⁻¹))⁻¹ * (pickK g).1) = g
          rw [← mul_assoc, ← hpick g]))
      right_inv := fun F => funext fun q => Subtype.ext (funext fun k => by
        have hdecomp_qk : (sRep q)⁻¹ * k.1 = (1 : H).1 * (sRep q)⁻¹ * k.1 := by simp
        change W.ρ (pickH ((sRep q)⁻¹ * k.1))
            ((F (DoubleCoset.mk K H ((sRep q)⁻¹ * k.1)⁻¹)).1 (pickK ((sRep q)⁻¹ * k.1))) =
          (F q).1 k
        rw [hinv_wellDef F q 1 k ((sRep q)⁻¹ * k.1) hdecomp_qk, map_one]
        rfl) }
  let ePi : (∀ q : Q, Representation.coindV (mackeySubgroup K H (sRep q)).subtype
        (mackeyConjFDRep K H (sRep q) W).ρ) ≃ₗ[ℂ] (∀ q : Q, FRep q) :=
    LinearEquiv.piCongrRight eIndQ
  let eTotal : resFDRep K (indFDRep H W) ≃ₗ[ℂ] piFDRep FRep :=
    ((eInd.symm.trans coindEquiv).trans ePi).trans eFinPi
  exact isoOfEquivariant eTotal fun k => LinearMap.ext fun v => by
    change eFinPi (fun q => eIndQ q (toCoind (eInd.symm ((resFDRep K (indFDRep H W)).ρ k v)) q)) =
      (piFDRep FRep).ρ k (eFinPi (fun q => eIndQ q (toCoind (eInd.symm v) q)))
    have h1 : (resFDRep K (indFDRep H W)).ρ k v =
        eInd (Representation.coind H.subtype W.ρ k.1 (eInd.symm v)) := rfl
    have h2 : (piFDRep FRep).ρ k (eFinPi (fun q => eIndQ q (toCoind (eInd.symm v) q))) =
        eFinPi (fun q => (FRep q).ρ k (eIndQ q (toCoind (eInd.symm v) q))) := by
      change eFinPi (fun q => (FRep q).ρ k (eFinPi.symm (eFinPi (fun q =>
        eIndQ q (toCoind (eInd.symm v) q))) q)) = _
      rw [eFinPi.symm_apply_apply]
    rw [h1, h2, eInd.symm_apply_apply]
    congr 1
    funext q
    have h3 : (FRep q).ρ k (eIndQ q (toCoind (eInd.symm v) q)) =
        eIndQ q (Representation.coind (mackeySubgroup K H (sRep q)).subtype
          (mackeyConjFDRep K H (sRep q) W).ρ k
          ((eIndQ q).symm (eIndQ q (toCoind (eInd.symm v) q)))) := rfl
    rw [h3, (eIndQ q).symm_apply_apply]
    congr 1
    apply Subtype.ext
    funext k'
    change (eInd.symm v).1 ((sRep q)⁻¹ * k'.1 * k.1) = (eInd.symm v).1 ((sRep q)⁻¹ * (k' * k).1)
    simp [mul_assoc]

end MackeyRestriction

/-! ## Mackey's Intertwining Formula and Irreducibility Criterion -/

section MackeyIntertwining

variable {G : Type*} [Group G]

/-- **Mackey's Intertwining Number Formula for Class Functions**:
for subgroups `K, H ≤ G` of a finite group `G` and class functions `φ ∈ classFunctions H`,
`ψ ∈ classFunctions K`,
`⟪Ind_H^G φ, Ind_K^G ψ⟫_G = ∑_{q ∈ K \ G / H} ⟪Res (ˢφ), Res ψ⟫_{K ∩ s H s⁻¹}`
where `s = doubleCosetRep K H q`. -/
theorem mackey_intertwining_classFun [Fintype G] (K H : Subgroup G) [Fintype K] [Fintype H]
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    {φ : H → ℂ} (hφ : φ ∈ classFunctions H) {ψ : K → ℂ} (hψ : ψ ∈ classFunctions K) :
    charInner (indClassFun H φ) (indClassFun K ψ) =
      ∑ q : DoubleCoset.Quotient (K : Set G) (H : Set G),
        letI : Fintype (mackeySubgroup K H (doubleCosetRep K H q)) := Fintype.ofFinite _
        charInner (mackeyConjClassFun K H (doubleCosetRep K H q) φ)
          (resClassFun (mackeySubgroup K H (doubleCosetRep K H q)) ψ) := by
  classical
  have h1 : charInner (indClassFun H φ) (indClassFun K ψ) =
      charInner (resClassFun K (indClassFun H φ)) ψ := by
    rw [← charInner_conj_symm,
      frobenius_reciprocity_classFun K ψ (indClassFun_mem_classFunctions H φ),
      charInner_conj_symm]
  rw [h1]
  have hres : resClassFun K (indClassFun H φ) =
      fun k => ∑ q : DoubleCoset.Quotient (K : Set G) (H : Set G),
        indClassFun (mackeySubgroup K H (doubleCosetRep K H q))
          (mackeyConjClassFun K H (doubleCosetRep K H q) φ) k :=
    funext (mackey_restriction_classFun K H hφ)
  rw [hres, charInner_sum_left]
  refine Finset.sum_congr rfl fun q _ => ?_
  let _ : Fintype (mackeySubgroup K H (doubleCosetRep K H q)) := Fintype.ofFinite _
  exact frobenius_reciprocity_classFun (mackeySubgroup K H (doubleCosetRep K H q))
    (mackeyConjClassFun K H (doubleCosetRep K H q) φ) hψ

/-- **Mackey's Intertwining Dimension Formula for Representations**:
`dim Hom_G(Ind_K^G U, Ind_H^G W) = ∑_{q ∈ K \ G / H} dim Hom_{K ∩ s H s⁻¹}(Res U, Res (ˢW))`. -/
theorem mackey_intertwining_finrank [Fintype G] (K H : Subgroup G)
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    (W : FDRep ℂ H) (U : FDRep ℂ K) :
    Module.finrank ℂ (indFDRep K U ⟶ indFDRep H W) =
      ∑ q : DoubleCoset.Quotient (K : Set G) (H : Set G),
        Module.finrank ℂ
          (resFDRep (mackeySubgroup K H (doubleCosetRep K H q)) U ⟶
            mackeyConjFDRep K H (doubleCosetRep K H q) W) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Fintype H := Fintype.ofFinite H
  have hC : (Module.finrank ℂ (indFDRep K U ⟶ indFDRep H W) : ℂ) =
      ((∑ q : DoubleCoset.Quotient (K : Set G) (H : Set G),
        Module.finrank ℂ
          (resFDRep (mackeySubgroup K H (doubleCosetRep K H q)) U ⟶
            mackeyConjFDRep K H (doubleCosetRep K H q) W) : ℕ) : ℂ) := by
    rw [← charInner_character, character_indFDRep, character_indFDRep,
      mackey_intertwining_classFun K H (fun g h => W.char_conj g h) (fun g h => U.char_conj g h)]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    let _ : Fintype (mackeySubgroup K H (doubleCosetRep K H q)) := Fintype.ofFinite _
    rw [← character_mackeyConjFDRep, ← character_resFDRep, charInner_character]
  exact_mod_cast hC

/-- The intertwining number `⟪Res (ˢφ), Res ψ⟫_{K ∩ s H s⁻¹}` depends only on the double coset
`K s H`. -/
theorem mackey_intertwining_term_congr [Fintype G] (K H : Subgroup G) [Fintype K] [Fintype H]
    {s₁ s₂ : G} (hs : DoubleCoset.mk K H s₁ = DoubleCoset.mk K H s₂)
    {φ : H → ℂ} (hφ : φ ∈ classFunctions H) {ψ : K → ℂ} (hψ : ψ ∈ classFunctions K)
    [Fintype (mackeySubgroup K H s₁)] [Fintype (mackeySubgroup K H s₂)] :
    charInner (mackeyConjClassFun K H s₁ φ) (resClassFun (mackeySubgroup K H s₁) ψ) =
      charInner (mackeyConjClassFun K H s₂ φ) (resClassFun (mackeySubgroup K H s₂) ψ) := by
  rw [← frobenius_reciprocity_classFun (mackeySubgroup K H s₁) _ hψ,
    ← frobenius_reciprocity_classFun (mackeySubgroup K H s₂) _ hψ,
    indClassFun_mackey_congr K H hs hφ]

/-- **Mackey's Irreducibility Criterion** (Mackey 1951; Serre §7.4 Prop. 23):
for a finite group `G`, subgroup `H ≤ G`, and `W : FDRep ℂ H`, the induced representation
`Ind_H^G W` is irreducible if and only if `W` is irreducible and for every `g ∉ H`,
the restricted representation `Res_{H ∩ g H g⁻¹} W` and its conjugate `Res_{H ∩ g H g⁻¹} (ᵍW)`
have character inner product `0`. -/
theorem mackey_irreducibility_criterion [Fintype G] (H : Subgroup G) [Fintype H]
    (W : FDRep ℂ H) :
    Simple (indFDRep H W) ↔
      Simple W ∧
        ∀ (g : G), g ∉ H → ∀ [Fintype (mackeySubgroup H H g)],
          charInner (mackeyConjClassFun H H g W.character)
            (resClassFun (mackeySubgroup H H g) W.character) = 0 := by
  classical
  let Q := DoubleCoset.Quotient (H : Set G) (H : Set G)
  have : Finite Q := Finite.of_surjective (DoubleCoset.mk H H) Quotient.mk''_surjective
  have : Fintype Q := Fintype.ofFinite Q
  let q₁ : Q := DoubleCoset.mk H H (1 : G)
  have hq₁_term :
      Module.finrank ℂ
        (resFDRep (mackeySubgroup H H (doubleCosetRep H H q₁)) W ⟶
          mackeyConjFDRep H H (doubleCosetRep H H q₁) W) =
      Module.finrank ℂ (W ⟶ W) := by
    let _ : Fintype (mackeySubgroup H H (doubleCosetRep H H q₁)) := Fintype.ofFinite _
    let _ : Fintype (mackeySubgroup H H (1 : G)) := Fintype.ofFinite _
    have hC : (Module.finrank ℂ
        (resFDRep (mackeySubgroup H H (doubleCosetRep H H q₁)) W ⟶
          mackeyConjFDRep H H (doubleCosetRep H H q₁) W) : ℂ) =
        (Module.finrank ℂ (W ⟶ W) : ℂ) := by
      rw [← charInner_character, ← charInner_character,
        character_mackeyConjFDRep, character_resFDRep,
        mackey_intertwining_term_congr H H (mk_doubleCosetRep H H q₁)
          (fun g h => W.char_conj g h) (fun g h => W.char_conj g h)]
      let e : mackeySubgroup H H (1 : G) ≃ H :=
        { toFun := fun x => x.1
          invFun := fun h => ⟨h, by simp [mem_mackeySubgroup]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      unfold charInner
      rw [Nat.card_congr e]
      congr 1
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have hx : mackeyConjHom H H (1 : G) x = x.1 := Subtype.ext (by
        change (1 : G)⁻¹ * x.1.1 * 1 = x.1.1; group)
      simp only [mackeyConjClassFun, resClassFun, hx, e, Equiv.coe_fn_mk]
    exact_mod_cast hC
  have hsum_nat :
      Module.finrank ℂ (indFDRep H W ⟶ indFDRep H W) =
        Module.finrank ℂ (W ⟶ W) +
          ∑ q ∈ Finset.univ.erase q₁,
            Module.finrank ℂ
              (resFDRep (mackeySubgroup H H (doubleCosetRep H H q)) W ⟶
                mackeyConjFDRep H H (doubleCosetRep H H q) W) := by
    rw [mackey_intertwining_finrank H H W W, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₁),
      hq₁_term]
  have hq_iff : ∀ g : G, DoubleCoset.mk H H g = q₁ ↔ g ∈ H := by
    intro g
    rw [DoubleCoset.eq]
    constructor
    · rintro ⟨h₁, hh₁, h₂, hh₂, hEq⟩
      have : g = h₁⁻¹ * h₂⁻¹ := by
        calc g = h₁⁻¹ * (h₁ * g * h₂) * h₂⁻¹ := by group
          _ = h₁⁻¹ * 1 * h₂⁻¹ := by rw [← hEq]
          _ = h₁⁻¹ * h₂⁻¹ := by group
      rw [this]
      exact H.mul_mem (H.inv_mem hh₁) (H.inv_mem hh₂)
    · intro hg
      exact ⟨g⁻¹, H.inv_mem hg, 1, H.one_mem, by group⟩
  rw [simple_iff_charInner_self_eq_one, simple_iff_charInner_self_eq_one,
    charInner_character, charInner_character]
  constructor
  · intro h1
    have hfin1 : Module.finrank ℂ (indFDRep H W ⟶ indFDRep H W) = 1 := by exact_mod_cast h1
    have hW_pos : 0 < Module.finrank ℂ (W ⟶ W) := by
      by_contra h0
      have hW0 : Module.finrank ℂ (W ⟶ W) = 0 := by omega
      have hsubW : Subsingleton W := by
        by_contra hnt
        rw [not_subsingleton_iff_nontrivial] at hnt
        have hid_ne : (𝟙 W : W ⟶ W) ≠ 0 := by
          intro h
          obtain ⟨w, hw⟩ := exists_ne (0 : W)
          exact hw (by simpa using congrArg (fun (φ : W ⟶ W) => φ.hom.hom.hom w) h)
        have : 0 < Module.finrank ℂ (W ⟶ W) :=
          (Module.finrank_pos_iff (R := ℂ)).mpr ⟨⟨𝟙 W, 0, hid_ne⟩⟩
        omega
      have hdim0 : Module.finrank ℂ (indFDRep H W) = 0 := by
        rw [finrank_indFDRep, Module.finrank_zero_of_subsingleton, mul_zero]
      have hsubInd : Subsingleton (indFDRep H W) := (Module.finrank_zero_iff (R := ℂ)).mp hdim0
      have hsubEnd : Subsingleton (indFDRep H W ⟶ indFDRep H W) :=
        ⟨fun f g => by ext v; exact Subsingleton.elim _ _⟩
      have hInd0 : Module.finrank ℂ (indFDRep H W ⟶ indFDRep H W) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    have hW1 : Module.finrank ℂ (W ⟶ W) = 1 := by omega
    have hrest0 : ∑ q ∈ Finset.univ.erase q₁,
        Module.finrank ℂ
          (resFDRep (mackeySubgroup H H (doubleCosetRep H H q)) W ⟶
            mackeyConjFDRep H H (doubleCosetRep H H q) W) = 0 := by
      omega
    refine ⟨by exact_mod_cast hW1, fun g hg _ => ?_⟩
    let q : Q := DoubleCoset.mk H H g
    have hq_ne : q ≠ q₁ := fun h => hg ((hq_iff g).mp h)
    have hq_zero : Module.finrank ℂ
        (resFDRep (mackeySubgroup H H (doubleCosetRep H H q)) W ⟶
          mackeyConjFDRep H H (doubleCosetRep H H q) W) = 0 :=
      Finset.sum_eq_zero_iff.mp hrest0 q (Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_univ q⟩)
    let _ : Fintype (mackeySubgroup H H (doubleCosetRep H H q)) := Fintype.ofFinite _
    rw [mackey_intertwining_term_congr H H (mk_doubleCosetRep H H q).symm
      (fun g h => W.char_conj g h) (fun g h => W.char_conj g h),
      ← character_mackeyConjFDRep, ← character_resFDRep, charInner_character, hq_zero,
      Nat.cast_zero]
  · rintro ⟨hW1, hdisj⟩
    have hW1_nat : Module.finrank ℂ (W ⟶ W) = 1 := by exact_mod_cast hW1
    have hrest0 : ∑ q ∈ Finset.univ.erase q₁,
        Module.finrank ℂ
          (resFDRep (mackeySubgroup H H (doubleCosetRep H H q)) W ⟶
            mackeyConjFDRep H H (doubleCosetRep H H q) W) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_ne : q ≠ q₁ := (Finset.mem_erase.mp hq).1
      have hout_not : doubleCosetRep H H q ∉ H := fun h =>
        hq_ne (by rw [← mk_doubleCosetRep H H q, (hq_iff _).mpr h])
      let _ : Fintype (mackeySubgroup H H (doubleCosetRep H H q)) := Fintype.ofFinite _
      have h0 := hdisj (doubleCosetRep H H q) hout_not
      rw [← character_mackeyConjFDRep, ← character_resFDRep, charInner_character] at h0
      exact_mod_cast h0
    have hfin1 : Module.finrank ℂ (indFDRep H W ⟶ indFDRep H W) = 1 := by omega
    exact_mod_cast hfin1

/-- Disjointness formulation of **Mackey's Irreducibility Criterion**: `Ind_H^G W` is simple if and
only if `W` is simple and for every `g ∉ H`, `Res_{H ∩ g H g⁻¹} W` and `Res_{H ∩ g H g⁻¹} (ᵍW)`
have no nonzero intertwining maps (equivalently, no shared simple constituent). -/
theorem mackey_irreducibility_criterion_disjoint [Fintype G] (H : Subgroup G) [Fintype H]
    (W : FDRep ℂ H) :
    Simple (indFDRep H W) ↔
      Simple W ∧
        ∀ g : G, g ∉ H →
          Subsingleton (resFDRep (mackeySubgroup H H g) W ⟶ mackeyConjFDRep H H g W) := by
  rw [mackey_irreducibility_criterion H W]
  refine and_congr_right fun _ => forall_congr' fun g => imp_congr_right fun _ => ?_
  constructor
  · intro h
    let _ : Fintype (mackeySubgroup H H g) := Fintype.ofFinite _
    have h0 := h
    rw [← character_mackeyConjFDRep, ← character_resFDRep, charInner_character,
      Nat.cast_eq_zero, Module.finrank_zero_iff (R := ℂ)] at h0
    exact h0
  · intro h _
    rw [← character_mackeyConjFDRep, ← character_resFDRep, charInner_character,
      Nat.cast_eq_zero, Module.finrank_zero_iff (R := ℂ)]
    exact h

end MackeyIntertwining

/-! ## Mackey's Tensor-Product Formula -/

section MackeyTensor

variable {G : Type*} [Group G]

/-- **Mackey's Tensor-Product Formula for Class Functions**:
for subgroups `H, K ≤ G` of a finite group `G` and class functions `φ ∈ classFunctions H`,
`ψ ∈ classFunctions K`,
`(Ind_H^G φ) * (Ind_K^G ψ) = ∑_{q ∈ K \ G / H} Ind_{K ∩ s H s⁻¹}^G (Res (ˢφ) * Res ψ)`
where `s = doubleCosetRep K H q`. -/
theorem mackey_tensor_classFun [Fintype G] (H K : Subgroup G) [Fintype H] [Fintype K]
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    {φ : H → ℂ} (hφ : φ ∈ classFunctions H) {ψ : K → ℂ} (hψ : ψ ∈ classFunctions K) :
    indClassFun H φ * indClassFun K ψ =
      fun g => ∑ q : DoubleCoset.Quotient (K : Set G) (H : Set G),
        indClassFun (K ⊓ conjSubgroup (doubleCosetRep K H q) H)
          (fun x => conjClassFun (doubleCosetRep K H q) H φ ⟨x.1, (Subgroup.mem_inf.mp x.2).2⟩ *
            ψ ⟨x.1, (Subgroup.mem_inf.mp x.2).1⟩) g := by
  classical
  have h1 : indClassFun H φ * indClassFun K ψ =
      indClassFun K (ψ * resClassFun K (indClassFun H φ)) := by
    rw [indClassFun_mul_resClassFun K ψ (indClassFun_mem_classFunctions H φ), mul_comm]
  rw [h1]
  have hres : ψ * resClassFun K (indClassFun H φ) =
      fun k => ∑ q : DoubleCoset.Quotient (K : Set G) (H : Set G),
        indClassFun (mackeySubgroup K H (doubleCosetRep K H q))
          (mackeyConjClassFun K H (doubleCosetRep K H q) φ *
            resClassFun (mackeySubgroup K H (doubleCosetRep K H q)) ψ) k := by
    ext k
    simp only [Pi.mul_apply, mackey_restriction_classFun K H hφ k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpush := congrFun (indClassFun_mul_resClassFun
      (mackeySubgroup K H (doubleCosetRep K H q))
      (mackeyConjClassFun K H (doubleCosetRep K H q) φ) hψ) k
    simp only [Pi.mul_apply] at hpush
    rw [hpush, mul_comm]
  rw [hres]
  ext g
  have hlin : ∀ (s : Finset (DoubleCoset.Quotient (K : Set G) (H : Set G)))
      (F : DoubleCoset.Quotient (K : Set G) (H : Set G) → K → ℂ),
      indClassFun K (fun k => ∑ i ∈ s, F i k) g = ∑ i ∈ s, indClassFun K (F i) g := by
    intro s F
    induction s using Finset.induction with
    | empty =>
      simp [indClassFun]
    | insert a s ha ih =>
      have hsplit : (fun k => ∑ i ∈ insert a s, F i k) =
          F a + fun k => ∑ i ∈ s, F i k := by
        ext k; simp [Finset.sum_insert ha]
      rw [hsplit, indClassFun_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hlin Finset.univ (fun q k =>
    indClassFun (mackeySubgroup K H (doubleCosetRep K H q))
      (mackeyConjClassFun K H (doubleCosetRep K H q) φ *
        resClassFun (mackeySubgroup K H (doubleCosetRep K H q)) ψ) k)]
  refine Finset.sum_congr rfl fun q _ => ?_
  let s := doubleCosetRep K H q
  have hLK : K ⊓ conjSubgroup s H ≤ K := inf_le_left
  have : Fintype (K ⊓ conjSubgroup s H : Subgroup G) := Fintype.ofFinite _
  have hsub_eq : (K ⊓ conjSubgroup s H).subgroupOf K = mackeySubgroup K H s := by
    ext k
    simp [mackeySubgroup, Subgroup.mem_subgroupOf]
  let fL : (K ⊓ conjSubgroup s H : Subgroup G) → ℂ :=
    fun x => conjClassFun s H φ ⟨x.1, (Subgroup.mem_inf.mp x.2).2⟩ *
      ψ ⟨x.1, (Subgroup.mem_inf.mp x.2).1⟩
  have htrans := congrFun (indClassFun_trans hLK fL) g
  rw [← htrans]
  congr 1
  ext k
  have hcard : Nat.card (mackeySubgroup K H s) =
      Nat.card ((K ⊓ conjSubgroup s H).subgroupOf K) := by rw [hsub_eq]
  unfold indClassFun
  rw [hcard]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y⁻¹ * k * y ∈ mackeySubgroup K H s
  · have hy' : y⁻¹ * k * y ∈ (K ⊓ conjSubgroup s H).subgroupOf K := hsub_eq.symm ▸ hy
    rw [dite_eq_left hy, dite_eq_left hy']
    rfl
  · have hy' : y⁻¹ * k * y ∉ (K ⊓ conjSubgroup s H).subgroupOf K := fun hc => hy (hsub_eq ▸ hc)
    rw [dite_eq_right hy, dite_eq_right hy']

/-- **Mackey's Tensor-Product Formula for Representations**:
for subgroups `H, K ≤ G` of a finite group `G`, `W : FDRep ℂ H`, and `U : FDRep ℂ K`,
`Ind_H^G W ⊗ Ind_K^G U ≅ ⨁_{q ∈ K \ G / H} Ind_{K ∩ s H s⁻¹}^G (Res (ˢW) ⊗ Res U)`. -/
theorem mackey_tensor_iso [Fintype G] (H K : Subgroup G)
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    (W : FDRep ℂ H) (U : FDRep ℂ K) :
    Nonempty
      (indFDRep H W ⊗ indFDRep K U ≅
        piFDRep (fun q : DoubleCoset.Quotient (K : Set G) (H : Set G) =>
          let s := doubleCosetRep K H q
          indFDRep (K ⊓ conjSubgroup s H)
            (pullbackFDRep (Subgroup.inclusion (inf_le_right (a := K) (b := conjSubgroup s H)))
              (conjFDRep s H W) ⊗
             pullbackFDRep (Subgroup.inclusion (inf_le_left (a := K) (b := conjSubgroup s H)))
              U))) := by
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  refine nonempty_iso_of_character_eq ?_
  rw [FDRep.char_tensor, character_indFDRep, character_indFDRep,
    mackey_tensor_classFun H K (fun g h => W.char_conj g h) (fun g h => U.char_conj g h)]
  ext g
  rw [character_piFDRep]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [character_indFDRep]
  congr 1
  ext x
  rw [FDRep.char_tensor]
  rfl

end MackeyTensor

end TruthMines.Core.RepresentationTheory.MackeyClifford
