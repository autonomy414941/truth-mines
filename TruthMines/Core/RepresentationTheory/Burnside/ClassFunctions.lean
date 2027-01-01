/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed

import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RepresentationTheory.Submodule
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Complete Complex Character Theory of Finite Groups

Building on Mathlib's `FDRep.character`, `FDRep.char_orthonormal`, Maschke's theorem, and
Wedderburn–Artin over algebraically closed fields (`IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed`),
this module develops the foundational completeness and duality theorems of complex character theory:

* `simple_iff_forall_invariant_submodule` and `exists_eq_smul_id_of_comm`: universe-polymorphic
  characterization of `CategoryTheory.Simple` in `FDRep ℂ G` and Schur's lemma.
* `CompleteIrrSystem` and `completeIrrSystem`: a finite complete system of pairwise non-isomorphic
  irreducible complex representations of a finite group `G`.
* `char_leftRegular`, `char_leftRegular_eq_sum`, and `sum_sq_finrank_eq_card`:
  character and decomposition of the regular representation, and the sum-of-squares identity
  `∑ i, (finrank ℂ (V i)) ^ 2 = Nat.card G`
  (Isaacs, *Character Theory of Finite Groups*, Cor. 1.17(d) & Lemmas 2.10–2.11; Serre, §2.4).
* `classFunctions`, `centerMonoidAlgebraEquivClassFunctions`, `numIrr_eq_card_conjClasses`, and
  `CompleteIrrSystem.irrCharBasis`: identification of the center of `ℂ[G]` with class functions,
  equality `#Irr(G) = #ConjClasses(G)` (Isaacs, Cor. 2.7), and the basis of
  irreducible characters on class functions (Isaacs, Thm. 2.8).
* `card_conjClass_mul_card_centralizer`, `star_character_eq_character_inv`,
  `second_orthogonality`, `second_orthogonality_star`, and `sum_deg_mul_character_eq_zero`:
  complex conjugation of characters and the second (column) orthogonality relations
  (Isaacs, Thm. 2.18).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Module
open scoped MonoidAlgebra Matrix

namespace TruthMines.Core.RepresentationTheory.Burnside

section SimpleAndSchur

variable {G : Type*} [Group G]

/-- Every simple object in `FDRep ℂ G` has a nontrivial underlying vector space. -/
theorem nontrivial_of_simple (V : FDRep ℂ G) [Simple V] : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h01 : (0 : V ⟶ V) = 𝟙 V := by
    ext v
    exact Subsingleton.elim _ _
  have hiso : IsIso (0 : V ⟶ V) := h01 ▸ inferInstance
  exact ((Simple.mono_isIso_iff_nonzero (0 : V ⟶ V)).mp hiso) rfl

/-- Every simple object in `FDRep ℂ G` has positive complex dimension. -/
theorem finrank_pos_of_simple (V : FDRep ℂ G) [Simple V] : 0 < Module.finrank ℂ V := by
  have : Nontrivial V := nontrivial_of_simple V
  exact Module.finrank_pos

/-- Construct an `FDRep ℂ G` morphism from a `G`-equivariant linear map. -/
def homOfEquivariant {V W : FDRep ℂ G} (f : V →ₗ[ℂ] W)
    (hf : ∀ g : G, f.comp (V.ρ g) = (W.ρ g).comp f) : V ⟶ W where
  hom := InducedCategory.homMk (ModuleCat.ofHom f)
  comm g := by
    ext x
    change f (V.ρ g x) = W.ρ g (f x)
    exact LinearMap.congr_fun (hf g) x

@[simp]
theorem homOfEquivariant_apply {V W : FDRep ℂ G} (f : V →ₗ[ℂ] W)
    (hf : ∀ g : G, f.comp (V.ρ g) = (W.ρ g).comp f) (v : V) :
    (homOfEquivariant f hf).hom.hom.hom v = f v :=
  rfl

/-- Construct an `FDRep ℂ G` isomorphism from a `G`-equivariant linear equivalence. -/
def isoOfEquivariant {V W : FDRep ℂ G} (e : V ≃ₗ[ℂ] W)
    (he : ∀ g : G, e.toLinearMap.comp (V.ρ g) = (W.ρ g).comp e.toLinearMap) : V ≅ W where
  hom := homOfEquivariant e.toLinearMap he
  inv := homOfEquivariant e.symm.toLinearMap (fun g => by
    ext w
    have h := LinearMap.congr_fun (he g) (e.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
    exact (e.symm_apply_eq).mpr h.symm)
  hom_inv_id := by
    ext v
    change e.symm (e v) = v
    exact e.symm_apply_apply v
  inv_hom_id := by
    ext w
    change e (e.symm w) = w
    exact e.apply_symm_apply w

/-- A `G`-equivariant linear endomorphism of a simple `V : FDRep ℂ G` is a scalar multiple of the
identity (Schur's lemma, universe-polymorphic in `G`). -/
theorem exists_eq_smul_id_of_comm (V : FDRep ℂ G) [Simple V] (f : V →ₗ[ℂ] V)
    (hf : ∀ g : G, f.comp (V.ρ g) = (V.ρ g).comp f) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  have : Nontrivial V := nontrivial_of_simple V
  have h1 : Module.finrank ℂ (V ⟶ V) = 1 := by
    simpa [Nonempty.intro (Iso.refl V)] using FDRep.finrank_hom_simple_simple V V
  have hid_ne : (𝟙 V : V ⟶ V) ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h : (𝟙 V : V ⟶ V).hom.hom.hom v = (0 : V ⟶ V).hom.hom.hom v := by rw [h0]
    exact hv (by simpa using h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 V) hid_ne).mp h1 (homOfEquivariant f hf)
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have hcv := congrArg (fun (φ : V ⟶ V) => φ.hom.hom.hom v) hc
  change c • v = f v at hcv
  exact hcv.symm

/-- A representation `V : FDRep ℂ G` is categorically `Simple` if and only if it is nontrivial
and has no proper nontrivial `G`-invariant subspaces. -/
theorem simple_iff_forall_invariant_submodule (V : FDRep ℂ G) :
    Simple V ↔
      Nontrivial V ∧
        ∀ (S : Submodule ℂ V), (∀ g : G, ∀ v ∈ S, V.ρ g v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  constructor
  · intro hS
    refine ⟨nontrivial_of_simple V, fun S hSinv => ?_⟩
    let ρS : Representation ℂ G S :=
      { toFun := fun g => LinearMap.restrict (V.ρ g) (fun v hv => hSinv g v hv)
        map_one' := by ext ⟨v, hv⟩; simp
        map_mul' := fun g h => by ext ⟨v, hv⟩; simp }
    let VS : FDRep ℂ G := FDRep.of ρS
    let ι : VS ⟶ V := homOfEquivariant S.subtype (fun g => by ext ⟨v, hv⟩; rfl)
    have hmono : Mono ι := by
      refine ⟨fun {Z} f₁ f₂ h => ?_⟩
      ext z
      have hz := congrArg (fun (φ : Z ⟶ V) => φ.hom.hom.hom z) h
      exact hz
    by_cases hι0 : ι = 0
    · left
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv0 := congrArg (fun (φ : VS ⟶ V) => φ.hom.hom.hom ⟨v, hv⟩) hι0
      exact hv0
    · right
      have : IsIso ι := (Simple.mono_isIso_iff_nonzero ι).mpr hι0
      rw [Submodule.eq_top_iff']
      intro v
      let e := FDRep.isoToLinearEquiv (asIso ι)
      obtain ⟨⟨w, hw⟩, hvw⟩ := e.surjective v
      have hvw' : w = v := hvw
      exact hvw' ▸ hw
  · rintro ⟨hnt, hinv⟩
    refine ⟨fun {W} f hf => ?_⟩
    have hinj : Function.Injective f.hom.hom.hom := by
      have hmono_fg : Mono ((Action.forget (FGModuleCat ℂ) G).map f) := inferInstance
      have hmono_mod : Mono ((forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)).map
          ((Action.forget (FGModuleCat ℂ) G).map f)) := inferInstance
      exact (ModuleCat.mono_iff_injective _).mp hmono_mod
    have hrange_inv : ∀ g : G, ∀ v ∈ LinearMap.range f.hom.hom.hom,
        V.ρ g v ∈ LinearMap.range f.hom.hom.hom := by
      rintro g _ ⟨w, rfl⟩
      refine ⟨W.ρ g w, ?_⟩
      have hc := congrArg (fun (φ : W.V ⟶ V.V) => φ.hom.hom w) (f.comm g)
      simpa [FDRep.hom_hom_action_ρ] using hc
    constructor
    · intro hiso hf0
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hcomp : inv f ≫ (0 : W ⟶ V) = 𝟙 V := by
        rw [← hf0]
        exact IsIso.inv_hom_id f
      rw [Limits.comp_zero] at hcomp
      have h := congrArg (fun (φ : V ⟶ V) => φ.hom.hom.hom v) hcomp
      exact hv (by simpa using h.symm)
    · intro hf0
      rcases hinv (LinearMap.range f.hom.hom.hom) hrange_inv with hbot | htop
      · exfalso
        apply hf0
        ext w
        have hw : f.hom.hom.hom w ∈ (⊥ : Submodule ℂ V) := hbot ▸ ⟨w, rfl⟩
        simpa using hw
      · have hbij : Function.Bijective f.hom.hom.hom :=
          ⟨hinj, LinearMap.range_eq_top.mp htop⟩
        let e : W ≃ₗ[ℂ] V := LinearEquiv.ofBijective f.hom.hom.hom hbij
        have he : ∀ g : G, e.toLinearMap.comp (W.ρ g) = (V.ρ g).comp e.toLinearMap := by
          intro g
          ext w
          have hc := congrArg (fun (φ : W.V ⟶ V.V) => φ.hom.hom w) (f.comm g)
          simpa [e, FDRep.hom_hom_action_ρ] using hc
        have hf_eq : f = (isoOfEquivariant e he).hom := by
          ext w
          rfl
        rw [hf_eq]
        infer_instance

/-- The trivial one-dimensional complex representation of `G`. -/
def trivialRep (G : Type*) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

instance simple_trivialRep : Simple (trivialRep G) := by
  rw [simple_iff_forall_invariant_submodule]
  refine ⟨show Nontrivial ℂ from inferInstance, fun S _ => ?_⟩
  by_cases h0 : S = ⊥
  · exact Or.inl h0
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    intro y
    change ℂ at x y
    have hy : y = (y * x⁻¹) • x := by
      change y = (y * x⁻¹) * x
      rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    rw [hy]
    exact S.smul_mem _ hxS

@[simp]
theorem character_trivialRep (g : G) : (trivialRep G).character g = 1 := by
  change LinearMap.trace ℂ ℂ LinearMap.id = 1
  simp

/-- A one-dimensional representation with trivial action is isomorphic to `trivialRep G`. -/
theorem nonempty_iso_trivialRep_of_eq_id (V : FDRep ℂ G) [Simple V]
    (hV : ∀ g : G, V.ρ g = LinearMap.id) : Nonempty (V ≅ trivialRep G) := by
  have : Nontrivial V := nontrivial_of_simple V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hspan : Submodule.span ℂ ({v₀} : Set V) = ⊤ := by
    have hinv : ∀ g : G, ∀ v ∈ Submodule.span ℂ ({v₀} : Set V),
        V.ρ g v ∈ Submodule.span ℂ ({v₀} : Set V) := by
      intro g v hv
      simpa [hV g] using hv
    rcases ((simple_iff_forall_invariant_submodule V).mp inferInstance).2 _ hinv with hbot | htop
    · exfalso
      have : v₀ ∈ (⊥ : Submodule ℂ V) := hbot ▸ Submodule.subset_span (Set.mem_singleton v₀)
      exact hv₀ (by simpa using this)
    · exact htop
  have hfin1 : Module.finrank ℂ V = 1 := by
    have hle : Module.finrank ℂ V ≤ 1 := by
      rw [← finrank_top ℂ V, ← hspan]
      simpa using finrank_span_le_card ({v₀} : Set V)
    exact le_antisymm hle (finrank_pos_of_simple V)
  let b : Module.Basis (Fin 1) ℂ V := Module.finBasisOfFinrankEq ℂ V hfin1
  let e : V ≃ₗ[ℂ] trivialRep G := b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  refine ⟨isoOfEquivariant e (fun g => ?_)⟩
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hV g, LinearMap.id_apply]
  rfl

end SimpleAndSchur

section WedderburnSystem

variable {G : Type*} [Group G] [Finite G]

/-- A finite complete system of pairwise non-isomorphic irreducible complex representations of `G`. -/
structure CompleteIrrSystem (G : Type*) [Group G] where
  numIrr : ℕ
  rep : Fin numIrr → FDRep ℂ G
  simple : ∀ i, Simple (rep i)
  pairwise_not_iso : ∀ {i j}, Nonempty (rep i ≅ rep j) → i = j
  complete : ∀ (W : FDRep ℂ G) [Simple W], ∃ i, Nonempty (W ≅ rep i)

attribute [instance] CompleteIrrSystem.simple

private structure WedderburnDecomp (G : Type*) [Group G] where
  numIrr : ℕ
  deg : Fin numIrr → ℕ
  deg_neZero : ∀ i, NeZero (deg i)
  equiv : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i : Fin numIrr, Matrix (Fin (deg i)) (Fin (deg i)) ℂ

attribute [instance] WedderburnDecomp.deg_neZero

private def wedderburnDecomp (G : Type*) [Group G] [Finite G] : WedderburnDecomp G := by
  haveI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'⟩
  haveI : Fintype G := Fintype.ofFinite G
  haveI : IsSemisimpleRing (MonoidAlgebra ℂ G) := inferInstance
  haveI : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  have h := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  exact
    { numIrr := Classical.choose h
      deg := Classical.choose (Classical.choose_spec h)
      deg_neZero := (Classical.choose_spec (Classical.choose_spec h)).1
      equiv := Classical.choice (Classical.choose_spec (Classical.choose_spec h)).2 }

private def WedderburnDecomp.blockRep (W : WedderburnDecomp G) (i : Fin W.numIrr) :
    FDRep ℂ G :=
  FDRep.of
    { toFun := fun g => Matrix.toLin' ((W.equiv (MonoidAlgebra.single g 1)) i)
      map_one' := by
        have h1 : (MonoidAlgebra.single (1 : G) (1 : ℂ)) = (1 : MonoidAlgebra ℂ G) := rfl
        rw [h1, map_one, Pi.one_apply, Matrix.toLin'_one]
        rfl
      map_mul' := fun g h => by
        have hmul : MonoidAlgebra.single (g * h) (1 : ℂ) =
            MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 := by
          simp [MonoidAlgebra.single_mul_single]
        rw [hmul, map_mul, Pi.mul_apply, Matrix.toLin'_mul]
        rfl }

omit [Finite G] in
private lemma WedderburnDecomp.asAlgebraHom_blockRep (W : WedderburnDecomp G) (i : Fin W.numIrr)
    (x : MonoidAlgebra ℂ G) :
    Representation.asAlgebraHom (W.blockRep i).ρ x = Matrix.toLin' ((W.equiv x) i) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
    rfl
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, map_add, Pi.add_apply, map_add]
    rfl
  | smul r x ih =>
    rw [map_smul, ih, map_smul, Pi.smul_apply, map_smul]
    rfl

omit [Finite G] in
private lemma iso_comm_asAlgebraHom {V U : FDRep ℂ G} (φ : V ≅ U) (x : MonoidAlgebra ℂ G)
    (v : V) :
    FDRep.isoToLinearEquiv φ (Representation.asAlgebraHom V.ρ x v) =
      Representation.asAlgebraHom U.ρ x (FDRep.isoToLinearEquiv φ v) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
      Representation.asAlgebraHom_single, one_smul]
    have h := LinearMap.congr_fun (FDRep.Iso.conj_ρ φ g) (FDRep.isoToLinearEquiv φ v)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at h
    exact h.symm
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ih₁, ih₂]
  | smul r f ih =>
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ih]

omit [Finite G] in
private lemma WedderburnDecomp.simple_blockRep (W : WedderburnDecomp G) (i : Fin W.numIrr) :
    Simple (W.blockRep i) := by
  have : NeZero (W.deg i) := W.deg_neZero i
  rw [simple_iff_forall_invariant_submodule]
  refine ⟨show Nontrivial (Fin (W.deg i) → ℂ) from inferInstance, fun S hS => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    change Fin (W.deg i) → ℂ at v
    have hv_ne : ∃ k : Fin (W.deg i), v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    obtain ⟨k, hvk⟩ := hv_ne
    intro w
    change Fin (W.deg i) → ℂ at w
    let M : Matrix (Fin (W.deg i)) (Fin (W.deg i)) ℂ :=
      Matrix.of fun r c => if c = k then (v k)⁻¹ * w r else 0
    let x : MonoidAlgebra ℂ G := W.equiv.symm (Pi.single i M)
    have hmem := Representation.asAlgebraHom_mem_of_forall_mem (W.blockRep i).ρ S hS v hvS x
    have hact : Representation.asAlgebraHom (W.blockRep i).ρ x v = w := by
      rw [W.asAlgebraHom_blockRep i x]
      simp only [x, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
      funext r
      change (M.mulVec v) r = w r
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hvk, one_mul]
    exact hact ▸ hmem

omit [Finite G] in
private lemma WedderburnDecomp.pairwise_not_iso (W : WedderburnDecomp G)
    {i j : Fin W.numIrr} (h : Nonempty (W.blockRep i ≅ W.blockRep j)) : i = j := by
  by_contra hij
  obtain ⟨φ⟩ := h
  have : NeZero (W.deg i) := W.deg_neZero i
  let x : MonoidAlgebra ℂ G :=
    W.equiv.symm (Pi.single i (1 : Matrix (Fin (W.deg i)) (Fin (W.deg i)) ℂ))
  have : Nontrivial (W.blockRep i) := show Nontrivial (Fin (W.deg i) → ℂ) from inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : W.blockRep i)
  have hcomm := iso_comm_asAlgebraHom φ x v
  rw [W.asAlgebraHom_blockRep i x, W.asAlgebraHom_blockRep j x] at hcomm
  simp only [x, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij),
    Matrix.toLin'_one, map_zero] at hcomm
  have hcomm' : FDRep.isoToLinearEquiv φ v = 0 := hcomm
  exact hv ((FDRep.isoToLinearEquiv φ).injective (hcomm'.trans (map_zero _).symm))

omit [Finite G] in
private lemma WedderburnDecomp.complete (W : WedderburnDecomp G)
    (U : FDRep ℂ G) [Simple U] : ∃ i : Fin W.numIrr, Nonempty (U ≅ W.blockRep i) := by
  have : Nontrivial U := nontrivial_of_simple U
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hsum1 : ∑ i : Fin W.numIrr,
      W.equiv.symm (Pi.single i (1 : Matrix (Fin (W.deg i)) (Fin (W.deg i)) ℂ)) = 1 := by
    rw [← map_sum]
    have h1 : (∑ i : Fin W.numIrr,
        Pi.single i (1 : Matrix (Fin (W.deg i)) (Fin (W.deg i)) ℂ)) = 1 := by
      ext i r c
      simp [Finset.sum_apply]
    rw [h1, map_one]
  have hex_i : ∃ i : Fin W.numIrr,
      Representation.asAlgebraHom U.ρ
        (W.equiv.symm (Pi.single i (1 : Matrix (Fin (W.deg i)) (Fin (W.deg i)) ℂ))) u ≠ 0 := by
    by_contra hall
    push Not at hall
    have : u = 0 := by
      calc u = Representation.asAlgebraHom U.ρ 1 u := by simp
        _ = Representation.asAlgebraHom U.ρ
              (∑ i : Fin W.numIrr, W.equiv.symm (Pi.single i 1)) u := by rw [hsum1]
        _ = ∑ i : Fin W.numIrr,
              Representation.asAlgebraHom U.ρ (W.equiv.symm (Pi.single i 1)) u := by
            simp [map_sum]
        _ = 0 := Finset.sum_eq_zero fun i _ => hall i
    exact hu this
  obtain ⟨i, hi⟩ := hex_i
  have : NeZero (W.deg i) := W.deg_neZero i
  have hsum_e : (∑ c : Fin (W.deg i),
      Matrix.single c c (1 : ℂ)) = (1 : Matrix (Fin (W.deg i)) (Fin (W.deg i)) ℂ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs
      simp
    · have : ∀ c : Fin (W.deg i), ¬ (c = r ∧ c = s) := fun c ⟨h1, h2⟩ => hrs (h1.symm.trans h2)
      simp [hrs, this]
  have hex_c : ∃ c : Fin (W.deg i),
      Representation.asAlgebraHom U.ρ
        (W.equiv.symm (Pi.single i (Matrix.single c c (1 : ℂ)))) u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hi
    have hpi : (Pi.single i (1 : Matrix (Fin (W.deg i)) (Fin (W.deg i)) ℂ) :
          Π j : Fin W.numIrr, Matrix (Fin (W.deg j)) (Fin (W.deg j)) ℂ) =
        ∑ c : Fin (W.deg i),
          (Pi.single i (Matrix.single c c (1 : ℂ)) :
            Π j : Fin W.numIrr, Matrix (Fin (W.deg j)) (Fin (W.deg j)) ℂ) := by
      rw [← hsum_e]
      ext j r s
      simp only [Finset.sum_apply, Matrix.sum_apply]
      by_cases hji : j = i
      · subst hji; simp [Matrix.sum_apply]
      · simp [Pi.single_eq_of_ne hji]
    rw [hpi, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun c _ => hall c
  obtain ⟨c, hc⟩ := hex_c
  let u₀ : U := Representation.asAlgebraHom U.ρ
    (W.equiv.symm (Pi.single i (Matrix.single c c (1 : ℂ)))) u
  let E : Fin (W.deg i) → MonoidAlgebra ℂ G :=
    fun r => W.equiv.symm (Pi.single i (Matrix.single r c (1 : ℂ)))
  let T : (Fin (W.deg i) → ℂ) →ₗ[ℂ] U :=
    { toFun := fun v => ∑ r : Fin (W.deg i), v r • Representation.asAlgebraHom U.ρ (E r) u₀
      map_add' := fun v w => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hT_equiv : ∀ g : G,
      (T : (W.blockRep i : Type) →ₗ[ℂ] U).comp ((W.blockRep i).ρ g) =
        (U.ρ g).comp (T : (W.blockRep i : Type) →ₗ[ℂ] U) := by
    intro g
    refine LinearMap.ext fun v => ?_
    change ∑ r : Fin (W.deg i),
        (((W.blockRep i).ρ g v : Fin (W.deg i) → ℂ) r) •
          Representation.asAlgebraHom U.ρ (E r) u₀ =
      U.ρ g (∑ s : Fin (W.deg i),
        (v : Fin (W.deg i) → ℂ) s • Representation.asAlgebraHom U.ρ (E s) u₀)
    rw [map_sum]
    have hbase : ∀ s : Fin (W.deg i),
        U.ρ g (Representation.asAlgebraHom U.ρ (E s) u₀) =
          ∑ r : Fin (W.deg i), ((W.equiv (MonoidAlgebra.single g 1)) i r s) •
            Representation.asAlgebraHom U.ρ (E r) u₀ := by
      intro s
      have hmul_eq : MonoidAlgebra.single g (1 : ℂ) * E s =
          ∑ r : Fin (W.deg i), ((W.equiv (MonoidAlgebra.single g 1)) i r s) • E r := by
        apply W.equiv.injective
        rw [map_mul, map_sum]
        ext j r t
        simp only [E, AlgEquiv.apply_symm_apply, map_smul, Finset.sum_apply, Pi.mul_apply,
          Pi.smul_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji
          simp only [Pi.single_eq_same, Matrix.single_apply]
          by_cases htc : t = c
          · subst htc
            simp
          · have hct : c ≠ t := Ne.symm htc
            simp [hct]
        · simp [Pi.single_eq_of_ne hji]
      calc U.ρ g (Representation.asAlgebraHom U.ρ (E s) u₀)
          = Representation.asAlgebraHom U.ρ (MonoidAlgebra.single g 1)
              (Representation.asAlgebraHom U.ρ (E s) u₀) := by
            simp [Representation.asAlgebraHom_single]
        _ = Representation.asAlgebraHom U.ρ (MonoidAlgebra.single g 1 * E s) u₀ := by
            rw [map_mul]; rfl
        _ = Representation.asAlgebraHom U.ρ
              (∑ r : Fin (W.deg i), ((W.equiv (MonoidAlgebra.single g 1)) i r s) • E r) u₀ := by
            rw [hmul_eq]
        _ = ∑ r : Fin (W.deg i), ((W.equiv (MonoidAlgebra.single g 1)) i r s) •
              Representation.asAlgebraHom U.ρ (E r) u₀ := by
            simp [map_sum, map_smul]
    simp_rw [map_smul, hbase, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    change ∑ s : Fin (W.deg i), ((W.equiv (MonoidAlgebra.single g 1)) i r s) *
        (v : Fin (W.deg i) → ℂ) s =
      ∑ s : Fin (W.deg i), (v : Fin (W.deg i) → ℂ) s *
        ((W.equiv (MonoidAlgebra.single g 1)) i r s)
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  let φ : W.blockRep i ⟶ U := homOfEquivariant T hT_equiv
  have hφ_ne : φ ≠ 0 := by
    intro h0
    let e_c : (W.blockRep i : Type) := Pi.single c (1 : ℂ)
    have hval := congrArg (fun (ψ : W.blockRep i ⟶ U) => ψ.hom.hom.hom e_c) h0
    have hTc : T e_c = u₀ := by
      change ∑ r : Fin (W.deg i),
          (Pi.single c (1 : ℂ) : Fin (W.deg i) → ℂ) r •
            Representation.asAlgebraHom U.ρ (E r) u₀ = u₀
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      have hidem : E c * E c = E c := by
        apply W.equiv.injective
        rw [map_mul]
        ext j r s
        simp only [E, AlgEquiv.apply_symm_apply, Pi.mul_apply, Matrix.mul_apply]
        by_cases hji : j = i
        · subst hji
          simp only [Pi.single_eq_same, Matrix.single_apply]
          by_cases hrc : c = r
          · subst hrc
            by_cases hsc : c = s
            · subst hsc; simp
            · simp [hsc]
          · simp [hrc]
        · simp [Pi.single_eq_of_ne hji]
      change (Representation.asAlgebraHom U.ρ (E c) * Representation.asAlgebraHom U.ρ (E c)) u =
        Representation.asAlgebraHom U.ρ (E c) u
      rw [← map_mul, hidem]
    have : u₀ = 0 := by
      rw [← hTc]
      exact hval
    exact hc this
  have : Simple (W.blockRep i) := W.simple_blockRep i
  have : IsIso φ := isIso_of_hom_simple hφ_ne
  exact ⟨i, ⟨(asIso φ).symm⟩⟩

private def WedderburnDecomp.toCompleteIrrSystem (W : WedderburnDecomp G) :
    CompleteIrrSystem G where
  numIrr := W.numIrr
  rep := W.blockRep
  simple := W.simple_blockRep
  pairwise_not_iso := W.pairwise_not_iso
  complete := W.complete

/-- Existence of a finite complete system of pairwise non-isomorphic irreducible complex
representations of any finite group `G`. -/
theorem exists_completeIrrSystem (G : Type*) [Group G] [Finite G] :
    Nonempty (CompleteIrrSystem G) :=
  ⟨(wedderburnDecomp G).toCompleteIrrSystem⟩

/-- Canonical complete system of pairwise non-isomorphic irreducible complex representations of a
finite group `G`. -/
def completeIrrSystem (G : Type*) [Group G] [Finite G] : CompleteIrrSystem G :=
  Classical.choice (exists_completeIrrSystem G)

omit [Finite G] in
/-- Any two complete systems of irreducible representations of `G` are in canonical bijection
matching isomorphic representations. -/
def CompleteIrrSystem.equivSystem (S₁ S₂ : CompleteIrrSystem G) :
    { σ : Fin S₁.numIrr ≃ Fin S₂.numIrr // ∀ i, Nonempty (S₁.rep i ≅ S₂.rep (σ i)) } := by
  let f : Fin S₁.numIrr → Fin S₂.numIrr := fun i => Classical.choose (S₂.complete (S₁.rep i))
  have hf : ∀ i, Nonempty (S₁.rep i ≅ S₂.rep (f i)) :=
    fun i => Classical.choose_spec (S₂.complete (S₁.rep i))
  let g : Fin S₂.numIrr → Fin S₁.numIrr := fun j => Classical.choose (S₁.complete (S₂.rep j))
  have hg : ∀ j, Nonempty (S₂.rep j ≅ S₁.rep (g j)) :=
    fun j => Classical.choose_spec (S₁.complete (S₂.rep j))
  have hfg : Function.LeftInverse g f := fun i => by
    obtain ⟨φ₁⟩ := hf i
    obtain ⟨φ₂⟩ := hg (f i)
    exact (S₁.pairwise_not_iso ⟨φ₁.trans φ₂⟩).symm
  have hgf : Function.RightInverse g f := fun j => by
    obtain ⟨φ₁⟩ := hg j
    obtain ⟨φ₂⟩ := hf (g j)
    exact (S₂.pairwise_not_iso ⟨φ₁.trans φ₂⟩).symm
  exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

omit [Finite G] in
/-- Any two complete systems of irreducible representations have the same number of irreducibles. -/
theorem CompleteIrrSystem.numIrr_eq (S₁ S₂ : CompleteIrrSystem G) : S₁.numIrr = S₂.numIrr := by
  obtain ⟨σ, _⟩ := S₁.equivSystem S₂
  simpa using Fintype.card_congr σ

omit [Finite G] in
/-- Every complete system contains a unique index isomorphic to `trivialRep G`. -/
theorem CompleteIrrSystem.existsUnique_iso_trivialRep (S : CompleteIrrSystem G) :
    ∃! i : Fin S.numIrr, Nonempty (S.rep i ≅ trivialRep G) := by
  obtain ⟨i, ⟨φ⟩⟩ := S.complete (trivialRep G)
  refine ⟨i, ⟨φ.symm⟩, fun j ⟨ψ⟩ => ?_⟩
  exact S.pairwise_not_iso ⟨ψ.trans φ⟩

end WedderburnSystem

section RegularRepresentationAndDegrees

variable {G : Type*} [Group G]

private lemma leftRegular_apply_single (g h : G) (r : ℂ) :
    Representation.leftRegular ℂ G g (MonoidAlgebra.single h r) =
      MonoidAlgebra.single (g * h) r :=
  Representation.ofMulAction_single (k := ℂ) (G := G) (H := G) g h r

private lemma leftRegular_eq_mulLeft (g : G) :
    Representation.leftRegular ℂ G g = LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ)) := by
  refine LinearMap.ext fun x => ?_
  induction x using MonoidAlgebra.induction_on with
  | of h =>
    rw [MonoidAlgebra.of_apply, leftRegular_apply_single]
    simp [MonoidAlgebra.single_mul_single]
  | add x₁ x₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | smul r x ih =>
    simp [map_smul, ih]

variable [Finite G]

open scoped Classical in
/-- The character of the left regular representation takes value `|G|` at `1` and `0` elsewhere. -/
theorem char_leftRegular (g : G) :
    (Representation.leftRegular ℂ G).character g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  have : Fintype G := Fintype.ofFinite G
  let b : Module.Basis G ℂ (MonoidAlgebra ℂ G) := MonoidAlgebra.basis G ℂ
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hdiag : ∀ x : G,
      (b.repr (Representation.leftRegular ℂ G g (b x))) x = if g = 1 then 1 else 0 := by
    intro x
    have hact : Representation.leftRegular ℂ G g (b x) = b (g * x) := by
      change Representation.leftRegular ℂ G g (MonoidAlgebra.basis G ℂ x) =
        MonoidAlgebra.basis G ℂ (g * x)
      rw [MonoidAlgebra.basis_apply, leftRegular_apply_single, ← MonoidAlgebra.basis_apply]
    rw [hact, b.repr_self, Finsupp.single_apply]
    by_cases hg : g = 1
    · subst hg; simp
    · have hne : g * x ≠ x := fun h => hg (by simpa using congrArg (· * x⁻¹) h)
      simp [hg, hne]
  simp_rw [hdiag]
  by_cases hg : g = 1
  · simp [hg, Nat.card_eq_fintype_card]
  · simp [hg]

private lemma trace_leftMul_pi_matrix {n : ℕ} {d : Fin n → ℕ}
    (M : Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    LinearMap.trace ℂ (Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) (LinearMap.mulLeft ℂ M) =
      ∑ i : Fin n, (d i : ℂ) * Matrix.trace (M i) := by
  let b : Module.Basis (Σ i : Fin n, Fin (d i) × Fin (d i)) ℂ
      (Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    Pi.basis fun i => Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i))
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : ∀ p : Fin (d i) × Fin (d i),
      (b.repr (M * b ⟨i, p⟩)) ⟨i, p⟩ = M i p.1 p.1 := by
    rintro ⟨r, c⟩
    simp only [b, Pi.basis_repr, Pi.basis_apply, Pi.mul_apply, Pi.single_eq_same]
    change (M i * Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i)) (r, c)) r c = M i r r
    rw [Matrix.stdBasis_eq_single]
    simp [Matrix.mul_apply, Matrix.single_apply]
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type_right]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Decomposition of the regular character into irreducible characters:
`χ_reg(g) = ∑ i, (deg V_i) * χ_i(g)`. -/
theorem char_leftRegular_eq_sum (S : CompleteIrrSystem G) (g : G) :
    (Representation.leftRegular ℂ G).character g =
      ∑ i : Fin S.numIrr, (Module.finrank ℂ (S.rep i) : ℂ) * (S.rep i).character g := by
  let W := wedderburnDecomp G
  let S₀ := W.toCompleteIrrSystem
  obtain ⟨σ, hσ⟩ := S.equivSystem S₀
  have hsum_eq :
      ∑ i : Fin S.numIrr, (Module.finrank ℂ (S.rep i) : ℂ) * (S.rep i).character g =
      ∑ j : Fin S₀.numIrr, (Module.finrank ℂ (S₀.rep j) : ℂ) * (S₀.rep j).character g := by
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    obtain ⟨φ⟩ := hσ i
    have hdim : Module.finrank ℂ (S.rep i) = Module.finrank ℂ (S₀.rep (σ i)) :=
      (FDRep.isoToLinearEquiv φ).finrank_eq
    have hchar : (S.rep i).character g = (S₀.rep (σ i)).character g :=
      congrFun (FDRep.char_iso φ) g
    rw [hdim, hchar]
  rw [hsum_eq]
  have hconj : LinearMap.mulLeft ℂ (W.equiv (MonoidAlgebra.single g (1 : ℂ))) =
      W.equiv.toLinearEquiv.conj (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))) := by
    ext y
    simp [LinearEquiv.conj_apply]
  rw [Representation.character, leftRegular_eq_mulLeft g,
    ← LinearMap.trace_conj' _ W.equiv.toLinearEquiv, ← hconj, trace_leftMul_pi_matrix]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdim : Module.finrank ℂ (S₀.rep j) = W.deg j := by
    change Module.finrank ℂ (Fin (W.deg j) → ℂ) = W.deg j
    exact Module.finrank_fin_fun ℂ
  have hchar : (S₀.rep j).character g = Matrix.trace ((W.equiv (MonoidAlgebra.single g 1)) j) := by
    change LinearMap.trace ℂ (Fin (W.deg j) → ℂ)
      (Matrix.toLin' ((W.equiv (MonoidAlgebra.single g 1)) j)) = _
    exact Matrix.trace_toLin'_eq _
  rw [hdim, hchar]

/-- **Sum of squares of character degrees** (Isaacs, Cor. 1.17(d) & Lemma 2.11):
`∑ i, (Module.finrank ℂ (S.rep i)) ^ 2 = Nat.card G`. -/
theorem sum_sq_finrank_eq_card (S : CompleteIrrSystem G) :
    ∑ i : Fin S.numIrr, (Module.finrank ℂ (S.rep i)) ^ 2 = Nat.card G := by
  have h := char_leftRegular_eq_sum S 1
  rw [char_leftRegular 1] at h
  simp only [ite_true, FDRep.char_one] at h
  have hnat : ((∑ i : Fin S.numIrr, (Module.finrank ℂ (S.rep i)) ^ 2 : ℕ) : ℂ) =
      (Nat.card G : ℂ) := by
    push_cast
    simpa [sq] using h.symm
  exact Nat.cast_injective hnat

/-- Column orthogonality at the identity element: for any `g ≠ 1`,
`∑ i, (Module.finrank ℂ (S.rep i) : ℂ) * (S.rep i).character g = 0`. -/
theorem sum_deg_mul_character_eq_zero (S : CompleteIrrSystem G) {g : G} (hg : g ≠ 1) :
    ∑ i : Fin S.numIrr, (Module.finrank ℂ (S.rep i) : ℂ) * (S.rep i).character g = 0 := by
  have h := char_leftRegular_eq_sum S g
  rw [char_leftRegular g] at h
  simp only [hg, ite_false] at h
  exact h.symm

end RegularRepresentationAndDegrees

section ClassFunctionsAndCenter

variable {G : Type*} [Group G]

/-- The `ℂ`-vector space of complex class functions on `G`: functions constant on conjugacy
classes. -/
def classFunctions (G : Type*) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := { f : G → ℂ | ∀ g h : G, f (h * g * h⁻¹) = f g }
  zero_mem' _ _ := rfl
  add_mem' hf hg g h := by simp [hf g h, hg g h]
  smul_mem' c f hf g h := by simp [hf g h]

@[simp]
theorem mem_classFunctions_iff {f : G → ℂ} :
    f ∈ classFunctions G ↔ ∀ g h : G, f (h * g * h⁻¹) = f g :=
  Iff.rfl

/-- A class function takes the same value on conjugate elements. -/
theorem classFunctions_eq_of_isConj {f : classFunctions G} {g h : G} (hgh : IsConj g h) :
    f.1 g = f.1 h := by
  rw [isConj_iff] at hgh
  obtain ⟨c, rfl⟩ := hgh
  exact (f.2 g c).symm

/-- Class functions on `G` are linearly equivalent to functions on `ConjClasses G`. -/
def classFunctionsEquiv (G : Type*) [Group G] :
    classFunctions G ≃ₗ[ℂ] (ConjClasses G → ℂ) where
  toFun f := Quotient.lift f.1 (fun _ _ hab => classFunctions_eq_of_isConj hab)
  map_add' _ _ := by
    ext c
    induction c using Quotient.inductionOn with
    | h g => rfl
  map_smul' _ _ := by
    ext c
    induction c using Quotient.inductionOn with
    | h g => rfl
  invFun φ := ⟨fun g => φ (ConjClasses.mk g), fun g h => by
    exact congrArg φ (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩).symm)⟩
  left_inv f := by
    ext g
    rfl
  right_inv φ := by
    ext c
    induction c using Quotient.inductionOn with
    | h g => rfl

/-- The dimension of the space of class functions equals the number of conjugacy classes of `G`. -/
theorem finrank_classFunctions [Finite G] :
    Module.finrank ℂ (classFunctions G) = Nat.card (ConjClasses G) := by
  have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  rw [(classFunctionsEquiv G).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- The center of the group algebra `ℂ[G]` is linearly equivalent to the space of class functions
on `G`. -/
def centerMonoidAlgebraEquivClassFunctions [Finite G] :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ] classFunctions G := by
  haveI : Fintype G := Fintype.ofFinite G
  refine
    { toFun := fun x => ⟨fun g => x.1.coeff g, fun g h => ?_⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨∑ g : G, MonoidAlgebra.single g (f.1 g), ?_⟩
      left_inv := fun x => ?_
      right_inv := fun f => ?_ }
  · have hcomm : MonoidAlgebra.single h (1 : ℂ) * x.1 = x.1 * MonoidAlgebra.single h (1 : ℂ) :=
      Subalgebra.mem_center_iff.mp x.2 (MonoidAlgebra.single h 1)
    have hcoeff := congrArg (fun (y : MonoidAlgebra ℂ G) => y.coeff (h * g)) hcomm
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply, one_mul, mul_one, inv_mul_cancel_left] at hcoeff
    exact hcoeff.symm
  · rw [Subalgebra.mem_center_iff]
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      rw [MonoidAlgebra.of_apply, Finset.mul_sum, Finset.sum_mul]
      simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
      refine Fintype.sum_equiv (Equiv.mulRight h⁻¹ |>.trans (Equiv.mulLeft h)) _ _ fun g => ?_
      have harg : h * (g * h⁻¹) = h * g * h⁻¹ := by group
      have hconj : f.1 (h * g * h⁻¹) = f.1 g := f.2 g h
      simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft, harg, hconj]
      congr 1
      group
    | add y₁ y₂ ih₁ ih₂ =>
      rw [add_mul, mul_add, ih₁, ih₂]
    | smul r y ih =>
      rw [smul_mul_assoc, mul_smul_comm, ih]
  · ext g
    change (∑ a : G, MonoidAlgebra.single a (x.1.coeff a)).coeff g = x.1.coeff g
    classical
    simp [MonoidAlgebra.coeff_sum]
  · ext g
    change (∑ a : G, MonoidAlgebra.single a (f.1 a)).coeff g = f.1 g
    classical
    simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]

private lemma matrix_eq_smul_one_of_mem_center {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M ∈ Subalgebra.center ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    M = M 0 0 • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map] at hM
  rcases hM with ⟨c, _, rfl⟩
  ext r s
  simp [Matrix.scalarAlgHom, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

private def centerPiMatrixEquivFun {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    Subalgebra.center ℂ (Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃ₐ[ℂ] (Fin n → ℂ) where
  toFun x i := (x.1 i) 0 0
  map_mul' x y := by
    ext i
    have hx_cent : x.1 i ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      rw [Subalgebra.mem_center_iff]
      intro A
      have h := congrFun (Subalgebra.mem_center_iff.mp x.2 (Pi.single i A)) i
      simpa using h
    have hx := matrix_eq_smul_one_of_mem_center hx_cent
    change (x.1 i * y.1 i) 0 0 = x.1 i 0 0 * y.1 i 0 0
    conv_lhs => rw [hx]
    simp
  map_add' _ _ := by ext i; simp
  commutes' r := by ext i; simp [Algebra.algebraMap_eq_smul_one]
  invFun c :=
    ⟨fun i => c i • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ), by
      rw [Subalgebra.mem_center_iff]
      intro A
      ext i r s
      simp⟩
  left_inv x := by
    ext i r s
    have hx_cent : x.1 i ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      rw [Subalgebra.mem_center_iff]
      intro A
      have h := congrFun (Subalgebra.mem_center_iff.mp x.2 (Pi.single i A)) i
      simpa using h
    have hx := matrix_eq_smul_one_of_mem_center hx_cent
    simpa using congrArg (fun M => M r s) hx.symm
  right_inv c := by
    ext i
    simp

private def centerAlgEquiv {R S : Type*} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    (e : R ≃ₐ[ℂ] S) : Subalgebra.center ℂ R ≃ₐ[ℂ] Subalgebra.center ℂ S where
  toFun x := ⟨e x.1, by
    rw [Subalgebra.mem_center_iff]
    intro y
    have h := Subalgebra.mem_center_iff.mp x.2 (e.symm y)
    have he := congrArg e h
    simpa [map_mul] using he⟩
  invFun y := ⟨e.symm y.1, by
    rw [Subalgebra.mem_center_iff]
    intro x
    have h := Subalgebra.mem_center_iff.mp y.2 (e x)
    have he := congrArg e.symm h
    simpa [map_mul] using he⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  commutes' r := Subtype.ext (e.commutes r)

/-- **Number of irreducible representations equals number of conjugacy classes**
(Isaacs, Cor. 2.7): `S.numIrr = Nat.card (ConjClasses G)`. -/
theorem numIrr_eq_card_conjClasses [Finite G] (S : CompleteIrrSystem G) :
    S.numIrr = Nat.card (ConjClasses G) := by
  let W := wedderburnDecomp G
  rw [S.numIrr_eq W.toCompleteIrrSystem]
  change W.numIrr = Nat.card (ConjClasses G)
  have hcent := centerAlgEquiv W.equiv
  have h1 : Module.finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) = W.numIrr := by
    rw [(hcent.trans (centerPiMatrixEquivFun W.deg)).toLinearEquiv.finrank_eq,
      Module.finrank_fin_fun]
  have h2 : Module.finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) =
      Nat.card (ConjClasses G) := by
    rw [(centerMonoidAlgebraEquivClassFunctions (G := G)).finrank_eq, finrank_classFunctions]
  exact h1.symm.trans h2

/-- The irreducible characters viewed as elements of `classFunctions G`. -/
def CompleteIrrSystem.irrCharClassFun (S : CompleteIrrSystem G) (i : Fin S.numIrr) :
    classFunctions G :=
  ⟨(S.rep i).character, fun g h => (S.rep i).char_conj g h⟩

/-- The irreducible characters of a finite group `G` are linearly independent in
`classFunctions G`. -/
theorem CompleteIrrSystem.linearIndependent_irrChar [Finite G] (S : CompleteIrrSystem G) :
    LinearIndependent ℂ S.irrCharClassFun := by
  have : Fintype G := Fintype.ofFinite G
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum0 : (Nat.card G : ℂ)⁻¹ *
      ∑ g : G, (∑ j : Fin S.numIrr, c j * (S.rep j).character g) * (S.rep i).character g⁻¹ = 0 := by
    have hpt : ∀ g : G, ∑ j : Fin S.numIrr, c j * (S.rep j).character g = 0 := by
      intro g
      have := congrArg (fun f : classFunctions G => f.1 g) hc
      simpa [CompleteIrrSystem.irrCharClassFun, Finset.sum_apply] using this
    simp [hpt]
  have hlin : (Nat.card G : ℂ)⁻¹ *
      ∑ g : G, (∑ j : Fin S.numIrr, c j * (S.rep j).character g) * (S.rep i).character g⁻¹ =
      c i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ j : Fin S.numIrr,
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, c j * (S.rep j).character g * (S.rep i).character g⁻¹ =
          if j = i then c j else 0 := by
      intro j
      have hmul : ∑ g : G, c j * (S.rep j).character g * (S.rep i).character g⁻¹ =
          c j * ∑ g : G, (S.rep j).character g * (S.rep i).character g⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
      rw [hmul, ← mul_assoc, mul_comm (Nat.card G : ℂ)⁻¹ (c j), mul_assoc,
        FDRep.char_orthonormal (S.rep j) (S.rep i)]
      by_cases hji : j = i
      · subst hji
        simp [Nonempty.intro (Iso.refl (S.rep j))]
      · have hnot : ¬ Nonempty (S.rep j ≅ S.rep i) := fun h => hji (S.pairwise_not_iso h)
        simp [hji, hnot]
    simp_rw [hterm]
    simp
  rw [hlin] at hsum0
  exact hsum0

/-- **Basis Theorem for Class Functions** (Isaacs, Thm. 2.8): the irreducible characters of a
finite group `G` form a `ℂ`-basis of `classFunctions G`. -/
def CompleteIrrSystem.irrCharBasis [Finite G] (S : CompleteIrrSystem G) :
    Module.Basis (Fin S.numIrr) ℂ (classFunctions G) := by
  have hpos : 0 < S.numIrr := by
    rw [numIrr_eq_card_conjClasses S]
    have : Nonempty (ConjClasses G) := ⟨ConjClasses.mk 1⟩
    exact Nat.card_pos
  haveI : Nonempty (Fin S.numIrr) := ⟨⟨0, hpos⟩⟩
  exact basisOfLinearIndependentOfCardEqFinrank S.linearIndependent_irrChar (by
    rw [Fintype.card_fin, finrank_classFunctions, numIrr_eq_card_conjClasses S])

/-- Explicit Fourier expansion of any class function in terms of the irreducible characters. -/
theorem CompleteIrrSystem.classFunction_expansion [Finite G] [Fintype G]
    (S : CompleteIrrSystem G) (f : classFunctions G) (g : G) :
    f.1 g = ∑ i : Fin S.numIrr,
      ((Nat.card G : ℂ)⁻¹ * ∑ x : G, f.1 x * (S.rep i).character x⁻¹) * (S.rep i).character g := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  let c := S.irrCharBasis.repr f
  have hbasis_apply : ∀ j : Fin S.numIrr, S.irrCharBasis j = S.irrCharClassFun j := fun j => by
    simp [CompleteIrrSystem.irrCharBasis]
  have hf_eq : f = ∑ j : Fin S.numIrr, c j • S.irrCharClassFun j := by
    have hsum := (S.irrCharBasis.sum_repr f).symm
    simpa [c, hbasis_apply] using hsum
  have hcoeff : ∀ i : Fin S.numIrr,
      (Nat.card G : ℂ)⁻¹ * ∑ x : G, f.1 x * (S.rep i).character x⁻¹ = c i := by
    intro i
    have hpt : ∀ x : G, f.1 x = ∑ j : Fin S.numIrr, c j * (S.rep j).character x := by
      intro x
      simpa [CompleteIrrSystem.irrCharClassFun, Finset.sum_apply] using
        congrArg (fun h : classFunctions G => h.1 x) hf_eq
    simp_rw [hpt, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ j : Fin S.numIrr,
        (Nat.card G : ℂ)⁻¹ * ∑ x : G, c j * (S.rep j).character x * (S.rep i).character x⁻¹ =
          if j = i then c j else 0 := by
      intro j
      have hmul : ∑ x : G, c j * (S.rep j).character x * (S.rep i).character x⁻¹ =
          c j * ∑ x : G, (S.rep j).character x * (S.rep i).character x⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hmul, ← mul_assoc, mul_comm (Nat.card G : ℂ)⁻¹ (c j), mul_assoc,
        FDRep.char_orthonormal (S.rep j) (S.rep i)]
      by_cases hji : j = i
      · subst hji; simp [Nonempty.intro (Iso.refl (S.rep j))]
      · have hnot : ¬ Nonempty (S.rep j ≅ S.rep i) := fun h => hji (S.pairwise_not_iso h)
        simp [hji, hnot]
    simp_rw [hterm]
    simp
  simp_rw [hcoeff]
  simpa [CompleteIrrSystem.irrCharClassFun, Finset.sum_apply] using
    congrArg (fun h : classFunctions G => h.1 g) hf_eq

end ClassFunctionsAndCenter

section SecondOrthogonality

variable {G : Type*} [Group G] [Finite G]

/-- Orbit-stabilizer identity for conjugacy classes:
`|cl(g)| * |C_G(g)| = |G|`. -/
theorem card_conjClass_mul_card_centralizer (g : G) :
    Nat.card (ConjClasses.mk g).carrier * Nat.card (Subgroup.centralizer ({g} : Set G)) =
      Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) g
  have horb : Fintype.card (MulAction.orbit (ConjAct G) g) =
      Nat.card (ConjClasses.mk g).carrier := by
    rw [← Nat.card_eq_fintype_card, ConjAct.orbit_eq_carrier_conjClasses g]
  have hstab : Fintype.card (MulAction.stabilizer (ConjAct G) g) =
      Nat.card (Subgroup.centralizer ({g} : Set G)) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x => ⟨ConjAct.ofConjAct x.1, by
          have hx : x.1 • g = g := x.2
          rw [ConjAct.smul_def] at hx
          rw [Subgroup.mem_centralizer_iff]
          intro m hm
          rw [Set.mem_singleton_iff.mp hm]
          have hmul := congrArg (· * ConjAct.ofConjAct x.1) hx
          simpa [mul_assoc] using hmul.symm⟩
        invFun := fun y => ⟨ConjAct.toConjAct y.1, by
          change ConjAct.toConjAct y.1 • g = g
          rw [ConjAct.toConjAct_smul]
          have hy := Subgroup.mem_centralizer_iff.mp y.2 g (Set.mem_singleton g)
          rw [← hy]
          group⟩
        left_inv := fun ⟨x, _⟩ => by ext; simp
        right_inv := fun ⟨y, _⟩ => by ext; simp }
  rw [horb, hstab, ConjAct.card, ← Nat.card_eq_fintype_card] at h
  exact h

/-- For any finite-dimensional complex representation of a finite group,
`star (V.character g) = V.character g⁻¹`. -/
theorem star_character_eq_character_inv (V : FDRep ℂ G) (g : G) :
    star (V.character g) = V.character g⁻¹ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let d := Module.finrank ℂ V
  let b : Module.Basis (Fin d) ℂ V := Module.finBasis ℂ V
  let M : G → Matrix (Fin d) (Fin d) ℂ := fun h => LinearMap.toMatrix b b (V.ρ h)
  have hM_mul : ∀ a c : G, M (a * c) = M a * M c := fun a c => by
    simp [M, map_mul, LinearMap.toMatrix_mul]
  have hM_one : M 1 = 1 := by simp [M]
  let H : Matrix (Fin d) (Fin d) ℂ := ∑ h : G, (M h)ᴴ * M h
  have hH_inj : Function.Injective (Matrix.toLin' H) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdot0 : dotProduct (star v) (H.mulVec v) = 0 := by
      have : H.mulVec v = 0 := hv
      simp [this]
    have hdot_expand : dotProduct (star v) (H.mulVec v) =
        ∑ h : G, ∑ i : Fin d, star ((M h).mulVec v i) * (M h).mulVec v i := by
      simp only [H, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
      rfl
    have hre0 : ∑ h : G, ∑ i : Fin d, Complex.normSq ((M h).mulVec v i) = 0 := by
      have hre := congrArg Complex.re (hdot_expand.symm.trans hdot0)
      simp only [Complex.re_sum, Complex.zero_re] at hre
      have hterm : ∀ (h : G) (i : Fin d),
          (star ((M h).mulVec v i) * (M h).mulVec v i).re =
            Complex.normSq ((M h).mulVec v i) := fun h i => by
        simp [Complex.normSq_apply]
      simp_rw [hterm] at hre
      exact hre
    have h1_zero : ∑ i : Fin d, Complex.normSq ((M 1).mulVec v i) = 0 := by
      have hge : ∀ h ∈ (Finset.univ : Finset G),
          0 ≤ ∑ i : Fin d, Complex.normSq ((M h).mulVec v i) := fun h _ =>
        Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hre0 1 (Finset.mem_univ 1)
    have hvi : ∀ i : Fin d, Complex.normSq (v i) = 0 := fun i => by
      rw [hM_one, Matrix.one_mulVec] at h1_zero
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h1_zero i
        (Finset.mem_univ i)
    funext i
    exact Complex.normSq_eq_zero.mp (hvi i)
  have hH_unit : IsUnit H.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    have hbij : Function.Bijective (Matrix.toLin' H) :=
      ⟨hH_inj, LinearMap.injective_iff_surjective.mp hH_inj⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' H) hbij
    have hlin_unit : IsUnit (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d) H) := by
      refine ⟨⟨e.toLinearMap, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
      · refine LinearMap.ext fun v => e.apply_symm_apply v
      · refine LinearMap.ext fun v => e.symm_apply_apply v
    exact (MulEquiv.isUnit_map (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d)).toMulEquiv).mp
      hlin_unit
  have hH_conj : (M g)ᴴ * H * M g = H := by
    simp only [H, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp only [Equiv.coe_mulRight, hM_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hH_inv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_unit
  have hH_inv' : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hMinv : M g⁻¹ = H⁻¹ * (M g)ᴴ * H := by
    have h1 : M g * M g⁻¹ = 1 := by rw [← hM_mul, mul_inv_cancel, hM_one]
    calc M g⁻¹ = 1 * M g⁻¹ := (Matrix.one_mul _).symm
      _ = (H⁻¹ * H) * M g⁻¹ := by rw [hH_inv]
      _ = H⁻¹ * ((M g)ᴴ * H * M g) * M g⁻¹ := by rw [hH_conj]
      _ = H⁻¹ * (M g)ᴴ * H * (M g * M g⁻¹) := by simp [Matrix.mul_assoc]
      _ = H⁻¹ * (M g)ᴴ * H := by rw [h1, Matrix.mul_one]
  change star (LinearMap.trace ℂ V (V.ρ g)) = LinearMap.trace ℂ V (V.ρ g⁻¹)
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  change star (Matrix.trace (M g)) = Matrix.trace (M g⁻¹)
  rw [hMinv, Matrix.trace_mul_comm (H⁻¹ * (M g)ᴴ) H, ← Matrix.mul_assoc, hH_inv',
    Matrix.one_mul, Matrix.trace_conjTranspose]

open scoped Classical in
/-- **Second (Column) Orthogonality Relation** (Isaacs, Thm. 2.18):
`∑ i, (S.rep i).character g * (S.rep i).character h⁻¹ = |C_G(g)|` if `IsConj g h`, else `0`. -/
theorem second_orthogonality (S : CompleteIrrSystem G) (g h : G) :
    ∑ i : Fin S.numIrr, (S.rep i).character g * (S.rep i).character h⁻¹ =
      if IsConj g h then (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) else 0 := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  let e : Fin S.numIrr ≃ ConjClasses G :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, numIrr_eq_card_conjClasses S])
  let repOf : ConjClasses G → G := fun c => Quotient.out c
  have hrepOf : ∀ c : ConjClasses G, ConjClasses.mk (repOf c) = c := fun c => Quotient.out_eq c
  let A : Matrix (Fin S.numIrr) (ConjClasses G) ℂ :=
    Matrix.of fun i c => (S.rep i).character (repOf c)
  let B : Matrix (ConjClasses G) (Fin S.numIrr) ℂ :=
    Matrix.of fun c j =>
      ((Nat.card c.carrier : ℂ) / (Nat.card G : ℂ)) * (S.rep j).character (repOf c)⁻¹
  have hAB : A * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply]
    have hgroup :
        ∑ c : ConjClasses G, (S.rep i).character (repOf c) *
            (((Nat.card c.carrier : ℂ) / (Nat.card G : ℂ)) *
              (S.rep j).character (repOf c)⁻¹) =
          (Nat.card G : ℂ)⁻¹ * ∑ x : G, (S.rep i).character x * (S.rep j).character x⁻¹ := by
      have hfib : ∑ x : G, (S.rep i).character x * (S.rep j).character x⁻¹ =
          ∑ c : ConjClasses G,
            ∑ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
              (S.rep i).character x * (S.rep j).character x⁻¹ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
          (S.rep i).character x * (S.rep j).character x⁻¹ =
            (S.rep i).character (repOf c) * (S.rep j).character (repOf c)⁻¹ := by
        intro x hx
        have hxc : ConjClasses.mk x = ConjClasses.mk (repOf c) := by
          rw [hrepOf c]
          exact (Finset.mem_filter.mp hx).2
        have hconj : IsConj x (repOf c) := ConjClasses.mk_eq_mk_iff_isConj.mp hxc
        rw [isConj_iff] at hconj
        obtain ⟨u, hu⟩ := hconj
        have h1 : (S.rep i).character x = (S.rep i).character (repOf c) := by
          rw [← hu]; exact ((S.rep i).char_conj x u).symm
        have h2 : (S.rep j).character x⁻¹ = (S.rep j).character (repOf c)⁻¹ := by
          have hu' : u * x⁻¹ * u⁻¹ = (repOf c)⁻¹ := by
            rw [← hu]; group
          rw [← hu']; exact ((S.rep j).char_conj x⁻¹ u).symm
        rw [h1, h2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun x : G => ConjClasses.mk x = c)).card =
          Nat.card c.carrier := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, by
              have hmk : ConjClasses.mk x = c := (Finset.mem_filter.mp hx).2
              rw [← hmk]
              exact ConjClasses.mem_carrier_mk⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (ConjClasses.mem_carrier_iff_mk_eq.mp hx)⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [hcard]
      ring
    rw [hgroup, FDRep.char_orthonormal (S.rep i) (S.rep j)]
    by_cases hij : i = j
    · subst hij; simp [Nonempty.intro (Iso.refl (S.rep i))]
    · have hnot : ¬ Nonempty (S.rep i ≅ S.rep j) := fun h => hij (S.pairwise_not_iso h)
      simp [hij, hnot]
  have hBA : B * A = 1 := (Matrix.mul_eq_one_comm_of_equiv e).mp hAB
  have hentry := congrArg (fun M => M (ConjClasses.mk h) (ConjClasses.mk g)) hBA
  simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply] at hentry
  have hrep_g : ∀ i : Fin S.numIrr,
      (S.rep i).character (repOf (ConjClasses.mk g)) = (S.rep i).character g := by
    intro i
    set rg := repOf (ConjClasses.mk g)
    have hconj : IsConj rg g := ConjClasses.mk_eq_mk_iff_isConj.mp (hrepOf (ConjClasses.mk g))
    rw [isConj_iff] at hconj
    obtain ⟨u, hu⟩ := hconj
    rw [← hu]
    exact ((S.rep i).char_conj rg u).symm
  have hrep_h : ∀ i : Fin S.numIrr,
      (S.rep i).character (repOf (ConjClasses.mk h))⁻¹ = (S.rep i).character h⁻¹ := by
    intro i
    set rh := repOf (ConjClasses.mk h)
    have hconj : IsConj rh h := ConjClasses.mk_eq_mk_iff_isConj.mp (hrepOf (ConjClasses.mk h))
    rw [isConj_iff] at hconj
    obtain ⟨u, hu⟩ := hconj
    have hu' : u * rh⁻¹ * u⁻¹ = h⁻¹ := by rw [← hu]; group
    rw [← hu']
    exact ((S.rep i).char_conj rh⁻¹ u).symm
  simp_rw [hrep_g, hrep_h] at hentry
  have hfactor :
      ((Nat.card (ConjClasses.mk h).carrier : ℂ) / (Nat.card G : ℂ)) *
        ∑ i : Fin S.numIrr, (S.rep i).character g * (S.rep i).character h⁻¹ =
      if ConjClasses.mk h = ConjClasses.mk g then 1 else 0 := by
    rw [← hentry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcard_h_pos : (Nat.card (ConjClasses.mk h).carrier : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    have hpos : 0 < Nat.card (ConjClasses.mk h).carrier := by
      have : Nonempty (ConjClasses.mk h).carrier := ⟨⟨h, ConjClasses.mem_carrier_mk⟩⟩
      exact Nat.card_pos
    exact hpos.ne'
  have hcard_G_ne : (Nat.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  by_cases hconj : IsConj g h
  · have hmk : ConjClasses.mk h = ConjClasses.mk g :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr hconj.symm
    simp only [hconj, ite_true]
    simp only [hmk, ite_true] at hfactor
    have horb : (Nat.card (ConjClasses.mk g).carrier : ℂ) *
        (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) = (Nat.card G : ℂ) := by
      exact_mod_cast card_conjClass_mul_card_centralizer g
    have hcard_g_pos : (Nat.card (ConjClasses.mk g).carrier : ℂ) ≠ 0 := by
      rwa [← hmk]
    calc ∑ i : Fin S.numIrr, (S.rep i).character g * (S.rep i).character h⁻¹
        = (Nat.card G : ℂ) / (Nat.card (ConjClasses.mk g).carrier : ℂ) := by
          field_simp [hcard_g_pos, hcard_G_ne] at hfactor ⊢
          exact hfactor
      _ = (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) := by
          rw [← horb]
          field_simp [hcard_g_pos]
  · have hmk : ConjClasses.mk h ≠ ConjClasses.mk g := fun heq =>
      hconj (ConjClasses.mk_eq_mk_iff_isConj.mp heq).symm
    simp only [hconj, ite_false]
    simp only [hmk, ite_false] at hfactor
    have hfrac_ne : (Nat.card (ConjClasses.mk h).carrier : ℂ) / (Nat.card G : ℂ) ≠ 0 :=
      div_ne_zero hcard_h_pos hcard_G_ne
    exact (mul_eq_zero.mp hfactor).resolve_left hfrac_ne

open scoped Classical in
/-- **Second (Column) Orthogonality Relation (conjugate form)**:
`∑ i, (S.rep i).character g * star ((S.rep i).character h) = |C_G(g)|` if `IsConj g h`, else `0`. -/
theorem second_orthogonality_star (S : CompleteIrrSystem G) (g h : G) :
    ∑ i : Fin S.numIrr, (S.rep i).character g * star ((S.rep i).character h) =
      if IsConj g h then (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) else 0 := by
  simp_rw [star_character_eq_character_inv]
  exact second_orthogonality S g h

end SecondOrthogonality

end TruthMines.Core.RepresentationTheory.Burnside
