import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow

/-!
# Saturated Fusion Systems, Normal Chains, and Local Invariants

This module defines the foundational algebraic objects for our unconditional proof of
Kessar–Linckelmann–Lynd–Semeraro (Adv. Math. 357, 2019; arXiv:1810.01453v2) Conjectures
2.11 (Knörr–Robinson for fusion systems) and 2.12 (Dade's Ordinary Conjecture for fusion
systems):

- `FusionSystemOn S T`: a fusion system on a subgroup `T ≤ S` of a finite `p`-group `S`,
  with objects represented directly in `Subgroup S` to avoid dependent-type transport when
  passing to normalizer fusion systems `N_F(σ)` on `N_T(σ)`.
- `AutGroup`, `InnGroup`, `OutGroup`, `AutSGroup`: the automorphism, inner, outer, and
  `T`-automorphism groups of a subgroup `P ≤ T`.
- `IsCentric`, `IsRadical`, `IsFullyNormalized`, `IsFullyAutomized`, `IsReceptive`,
  and `IsSaturated` (following Broto–Levi–Oliver and Aschbacher–Kessar–Oliver).
- `NormalChain S`: strictly increasing chains `1 < Q_0 < Q_1 < ⋯ < Q_m` of non-trivial
  subgroups of `S` with each `Q_i` normal in `Q_m`, together with `normalizerSubgroup`,
  `normalizerChain` (`N_F(σ)`), chain isomorphism, and `IsFullyNormalizedChain`.
- `LocalInvariant`: an isomorphism-invariant, radical-vanishing local functional
  `Ψ(P, H, β)` with values in an arbitrary abelian group `A`.
-/

set_option autoImplicit false

namespace TruthMines.FusionSystemDadeCancellation

open scoped BigOperators

section Helpers

variable {S : Type*} [Group S]

/-- Conjugation homomorphism `x ↦ g * x * g⁻¹` from `P` to `Q`. -/
def conjHom (g : S) {P Q : Subgroup S} (h : ∀ x ∈ P, g * x * g⁻¹ ∈ Q) : P →* Q where
  toFun x := ⟨g * (x : S) * g⁻¹, h x.1 x.2⟩
  map_one' := by
    ext
    simp
  map_mul' x y := by
    ext
    simp [mul_assoc]

/-- Restriction of a subgroup homomorphism `φ : P →* Q` to `P' ≤ P` with image in `Q'`. -/
def restrictHom {P P' Q Q' : Subgroup S} (φ : P →* Q) (hP : P' ≤ P)
    (hIm : ∀ x (hx : x ∈ P'), (φ ⟨x, hP hx⟩ : S) ∈ Q') : P' →* Q' where
  toFun x := ⟨(φ ⟨x.1, hP x.2⟩ : S), hIm x.1 x.2⟩
  map_one' := by
    ext
    change (φ 1 : S) = 1
    simp
  map_mul' x y := by
    apply Subtype.ext
    exact congrArg (fun z : Q => (z : S)) (map_mul φ ⟨x.1, hP x.2⟩ ⟨y.1, hP y.2⟩)

/-- The image subgroup of a homomorphism `φ : P →* Q` viewed in `Subgroup S`. -/
def imageSubgroup {P Q : Subgroup S} (φ : P →* Q) : Subgroup S :=
  (φ.range).map Q.subtype

lemma mem_imageSubgroup {P Q : Subgroup S} {φ : P →* Q} {y : S} :
    y ∈ imageSubgroup φ ↔ ∃ x : P, (φ x : S) = y := by
  simp only [imageSubgroup, Subgroup.mem_map, MonoidHom.mem_range, Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨φ x, ⟨x, rfl⟩, rfl⟩

lemma imageSubgroup_le {P Q : Subgroup S} (φ : P →* Q) : imageSubgroup φ ≤ Q := by
  intro y hy
  rcases mem_imageSubgroup.mp hy with ⟨x, rfl⟩
  exact (φ x).2

/-- The image of a subgroup `R ≤ P` under `φ : P →* Q`, viewed in `Subgroup S`. -/
def mapSubgroup {P Q : Subgroup S} (φ : P →* Q) (R : Subgroup S) (_hR : R ≤ P) : Subgroup S :=
  ((R.comap P.subtype).map φ).map Q.subtype

lemma mem_mapSubgroup {P Q : Subgroup S} {φ : P →* Q} {R : Subgroup S} {hR : R ≤ P} {y : S} :
    y ∈ mapSubgroup φ R hR ↔ ∃ x : S, ∃ hx : x ∈ R, (φ ⟨x, hR hx⟩ : S) = y := by
  simp only [mapSubgroup, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨⟨x, hxP⟩, hxR, rfl⟩, rfl⟩
    exact ⟨x, hxR, rfl⟩
  · rintro ⟨x, hxR, rfl⟩
    exact ⟨φ ⟨x, hR hxR⟩, ⟨⟨x, hR hxR⟩, hxR, rfl⟩, rfl⟩

lemma mapSubgroup_le {P Q : Subgroup S} (φ : P →* Q) (R : Subgroup S) (hR : R ≤ P) :
    mapSubgroup φ R hR ≤ Q := by
  intro y hy
  rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
  exact (φ ⟨x, hR hx⟩).2

lemma mem_of_mapSubgroup_eq {P Q : Subgroup S} {φ : P →* Q} {R K : Subgroup S}
    {hR : R ≤ P} (h : mapSubgroup φ R hR = K) {x : S} (hx : x ∈ R) :
    (φ ⟨x, hR hx⟩ : S) ∈ K := by
  rw [← h]
  exact mem_mapSubgroup.mpr ⟨x, hx, rfl⟩

/-- Normalizer of `Q` inside an ambient subgroup `T ≤ S`: `N_T(Q) = {g ∈ T | g Q g⁻¹ = Q}`. -/
def normalizerIn (T Q : Subgroup S) : Subgroup S where
  carrier := {g : S | g ∈ T ∧ ∀ x : S, g * x * g⁻¹ ∈ Q ↔ x ∈ Q}
  one_mem' := ⟨T.one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨haT, haQ⟩ ⟨hbT, hbQ⟩
    refine ⟨T.mul_mem haT hbT, fun x => ?_⟩
    have h1 : a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
    rw [h1, haQ, hbQ]
  inv_mem' := by
    rintro a ⟨haT, haQ⟩
    refine ⟨T.inv_mem haT, fun x => ?_⟩
    have h1 := haQ (a⁻¹ * x * a⁻¹⁻¹)
    have h2 : a * (a⁻¹ * x * a⁻¹⁻¹) * a⁻¹ = x := by group
    rw [h2] at h1
    exact h1.symm

lemma normalizerIn_le (T Q : Subgroup S) : normalizerIn T Q ≤ T :=
  fun _ hg => hg.1

/-- Centralizer of `Q` inside `T ≤ S`: `C_T(Q) = {g ∈ T | ∀ x ∈ Q, g * x = x * g}`. -/
def centralizerIn (T Q : Subgroup S) : Subgroup S where
  carrier := {g : S | g ∈ T ∧ ∀ x ∈ Q, g * x = x * g}
  one_mem' := ⟨T.one_mem, fun _ _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨haT, haC⟩ ⟨hbT, hbC⟩
    refine ⟨T.mul_mem haT hbT, fun x hx => ?_⟩
    calc
      a * b * x = a * (b * x) := mul_assoc a b x
      _ = a * (x * b) := by rw [hbC x hx]
      _ = (a * x) * b := (mul_assoc a x b).symm
      _ = (x * a) * b := by rw [haC x hx]
      _ = x * (a * b) := mul_assoc x a b
  inv_mem' := by
    rintro a ⟨haT, haC⟩
    refine ⟨T.inv_mem haT, fun x hx => ?_⟩
    have h := haC x hx
    calc
      a⁻¹ * x = a⁻¹ * (x * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * x) * a⁻¹ := by rw [h]
      _ = x * a⁻¹ := by group

lemma centralizerIn_le_normalizerIn (T Q : Subgroup S) : centralizerIn T Q ≤ normalizerIn T Q := by
  rintro g ⟨hgT, hgC⟩
  refine ⟨hgT, fun x => ?_⟩
  constructor
  · intro h
    have hinv : g⁻¹ * (g * x * g⁻¹) = (g * x * g⁻¹) * g⁻¹ := by
      have hc := hgC (g * x * g⁻¹) h
      calc
        g⁻¹ * (g * x * g⁻¹) = g⁻¹ * ((g * x * g⁻¹) * g) * g⁻¹ := by group
        _ = g⁻¹ * (g * (g * x * g⁻¹)) * g⁻¹ := by rw [hc]
        _ = (g * x * g⁻¹) * g⁻¹ := by group
    have hx : x = g * x * g⁻¹ := by
      have := congrArg (fun y => y * g) hinv
      simpa [mul_assoc] using this
    rw [hx]
    exact h
  · intro hx
    rw [hgC x hx]
    simpa [mul_assoc] using hx

lemma le_normalizerIn_self {T Q : Subgroup S} (hQT : Q ≤ T) : Q ≤ normalizerIn T Q := by
  intro g hg
  refine ⟨hQT hg, fun x => ?_⟩
  constructor
  · intro h
    have := Q.mul_mem (Q.mul_mem (Q.inv_mem hg) h) hg
    simpa [mul_assoc] using this
  · intro hx
    exact Q.mul_mem (Q.mul_mem hg hx) (Q.inv_mem hg)

/-- `Q` is normal in `P` (as subgroups of `S`), meaning `Q ≤ P` and `P ≤ normalizerIn P Q`. -/
def IsNormalSub (Q P : Subgroup S) : Prop :=
  Q ≤ P ∧ ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q

lemma isNormalSub_iff_le_normalizerIn {Q P T : Subgroup S} (hPT : P ≤ T) :
    IsNormalSub Q P ↔ Q ≤ P ∧ P ≤ normalizerIn T Q := by
  constructor
  · rintro ⟨hQP, hN⟩
    refine ⟨hQP, fun g hg => ⟨hPT hg, fun x => ⟨fun h => ?_, fun hx => hN g hg x hx⟩⟩⟩
    have hinv := hN g⁻¹ (P.inv_mem hg) (g * x * g⁻¹) h
    simpa [mul_assoc] using hinv
  · rintro ⟨hQP, hP⟩
    exact ⟨hQP, fun g hg x hx => ((hP hg).2 x).mpr hx⟩

/-- Induction principle for membership in the join `P ⊔ Q` of two subgroups. -/
lemma sup_induction {P Q : Subgroup S} {p : ∀ x, x ∈ P ⊔ Q → Prop}
    (mem_left : ∀ a (ha : a ∈ P), p a (Subgroup.mem_sup_left ha))
    (mem_right : ∀ b (hb : b ∈ Q), p b (Subgroup.mem_sup_right hb))
    (one : p 1 (P ⊔ Q).one_mem)
    (mul : ∀ a b ha hb, p a ha → p b hb → p (a * b) ((P ⊔ Q).mul_mem ha hb))
    (inv : ∀ a ha, p a ha → p a⁻¹ ((P ⊔ Q).inv_mem ha))
    {x : S} (hx : x ∈ P ⊔ Q) : p x hx := by
  have hx' : x ∈ Subgroup.closure ((P : Set S) ∪ (Q : Set S)) := by
    rwa [← Subgroup.sup_eq_closure]
  refine Subgroup.closure_induction (k := (P : Set S) ∪ (Q : Set S))
    (p := fun y hy => p y (by rwa [Subgroup.sup_eq_closure])) ?_ one ?_ ?_ hx'
  · rintro y (hy | hy)
    · exact mem_left y hy
    · exact mem_right y hy
  · intro a b ha hb iha ihb
    exact mul a b _ _ iha ihb
  · intro a ha iha
    exact inv a _ iha

end Helpers

/-! ## Fusion systems on a subgroup `T ≤ S` -/

/-- A fusion system `F` on a subgroup `T ≤ S` of an ambient group `S`. -/
structure FusionSystemOn (S : Type*) [Group S] (T : Subgroup S) where
  hom : ∀ (P Q : Subgroup S), Set (P →* Q)
  hom_le : ∀ {P Q : Subgroup S} {φ : P →* Q}, φ ∈ hom P Q → P ≤ T ∧ Q ≤ T
  hom_inj : ∀ {P Q : Subgroup S} {φ : P →* Q}, φ ∈ hom P Q → Function.Injective φ
  id_mem : ∀ {P : Subgroup S}, P ≤ T → MonoidHom.id P ∈ hom P P
  comp_mem : ∀ {P Q R : Subgroup S} {φ : P →* Q} {ψ : Q →* R},
    φ ∈ hom P Q → ψ ∈ hom Q R → ψ.comp φ ∈ hom P R
  incl_mem : ∀ {P Q : Subgroup S} (h : P ≤ Q), Q ≤ T → Subgroup.inclusion h ∈ hom P Q
  conj_mem : ∀ (g : S), g ∈ T → ∀ {P Q : Subgroup S}, P ≤ T → Q ≤ T →
    (h : ∀ x ∈ P, g * x * g⁻¹ ∈ Q) → conjHom g h ∈ hom P Q
  iso_inv_mem : ∀ {P Q : Subgroup S} (e : P ≃* Q),
    e.toMonoidHom ∈ hom P Q → e.symm.toMonoidHom ∈ hom Q P
  restrict_mem : ∀ {P P' Q Q' : Subgroup S} {φ : P →* Q} (hP : P' ≤ P) (_hQ : Q' ≤ T)
    (hIm : ∀ x (hx : x ∈ P'), (φ ⟨x, hP hx⟩ : S) ∈ Q'),
    φ ∈ hom P Q → restrictHom φ hP hIm ∈ hom P' Q'

namespace FusionSystemOn

variable {S : Type*} [Group S] {T : Subgroup S}

/-- An `F`-isomorphism `P ≃* Q`. -/
def IsIso (F : FusionSystemOn S T) {P Q : Subgroup S} (e : P ≃* Q) : Prop :=
  e.toMonoidHom ∈ F.hom P Q

/-- Two subgroups `P, Q ≤ T` are `F`-conjugate if there exists an `F`-isomorphism `P ≃* Q`. -/
def IsConjugate (F : FusionSystemOn S T) (P Q : Subgroup S) : Prop :=
  ∃ e : P ≃* Q, F.IsIso e

lemma isConjugate_refl (F : FusionSystemOn S T) {P : Subgroup S} (hP : P ≤ T) :
    F.IsConjugate P P :=
  ⟨MulEquiv.refl P, F.id_mem hP⟩

lemma isConjugate_symm (F : FusionSystemOn S T) {P Q : Subgroup S}
    (h : F.IsConjugate P Q) : F.IsConjugate Q P := by
  rcases h with ⟨e, he⟩
  exact ⟨e.symm, F.iso_inv_mem e he⟩

lemma isConjugate_trans (F : FusionSystemOn S T) {P Q R : Subgroup S}
    (h1 : F.IsConjugate P Q) (h2 : F.IsConjugate Q R) : F.IsConjugate P R := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1.trans e2, F.comp_mem he1 he2⟩

/-- Convert any `φ ∈ F.hom P Q` into an `F`-isomorphism `P ≃* imageSubgroup φ`. -/
noncomputable def equivImage (F : FusionSystemOn S T) {P Q : Subgroup S}
    {φ : P →* Q} (hφ : φ ∈ F.hom P Q) : P ≃* imageSubgroup φ :=
  MulEquiv.ofBijective
    (restrictHom φ le_rfl (fun x hx => mem_imageSubgroup.mpr ⟨⟨x, hx⟩, rfl⟩))
    ⟨by
      intro x y hxy
      apply F.hom_inj hφ
      ext
      exact congrArg (fun z : imageSubgroup φ => (z : S)) hxy,
     by
      rintro ⟨y, hy⟩
      rcases mem_imageSubgroup.mp hy with ⟨x, rfl⟩
      exact ⟨x, Subtype.ext rfl⟩⟩

lemma equivImage_isIso (F : FusionSystemOn S T) {P Q : Subgroup S}
    {φ : P →* Q} (hφ : φ ∈ F.hom P Q) : F.IsIso (F.equivImage hφ) := by
  have hQ : Q ≤ T := (F.hom_le hφ).2
  exact F.restrict_mem le_rfl (le_trans (imageSubgroup_le φ) hQ)
    (fun x hx => mem_imageSubgroup.mpr ⟨⟨x, hx⟩, rfl⟩) hφ

/-- The automorphism group `Aut_F(P)` as a subgroup of `P ≃* P`. -/
def AutGroup (F : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) : Subgroup (P ≃* P) where
  carrier := {e | F.IsIso e}
  one_mem' := F.id_mem hP
  mul_mem' ha hb := F.comp_mem hb ha
  inv_mem' ha := F.iso_inv_mem _ ha

/-- Conjugation by `g ∈ normalizerIn T P` as an automorphism in `P ≃* P`. -/
def conjAut {P : Subgroup S} (g : S) (hg : ∀ x : S, g * x * g⁻¹ ∈ P ↔ x ∈ P) : P ≃* P where
  toFun x := ⟨g * x.1 * g⁻¹, (hg x.1).mpr x.2⟩
  invFun x := ⟨g⁻¹ * x.1 * g, by
    have h := (hg (g⁻¹ * x.1 * g)).mp
    have h2 : g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1 := by group
    rw [h2] at h
    exact h x.2⟩
  left_inv x := by ext; change g⁻¹ * (g * x.1 * g⁻¹) * g = x.1; group
  right_inv x := by ext; change g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1; group
  map_mul' x y := by ext; change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group

lemma conjAut_mem_AutGroup (F : FusionSystemOn S T) {P : Subgroup S} (hP : P ≤ T)
    (g : S) (hg : g ∈ normalizerIn T P) :
    conjAut g hg.2 ∈ F.AutGroup P hP :=
  F.conj_mem g hg.1 hP hP (fun x hx => (hg.2 x).mpr hx)

/-- The canonical homomorphism `N_T(P) →* Aut_F(P)` sending `g ↦ c_g`. -/
def conjToAut (F : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) :
    normalizerIn T P →* F.AutGroup P hP where
  toFun g := ⟨conjAut g.1 g.2.2, F.conjAut_mem_AutGroup hP g.1 g.2⟩
  map_one' := by
    ext x
    simp [conjAut]
  map_mul' a b := by
    ext x
    simp [conjAut, mul_assoc]

/-- `Aut_T(P) ≤ Aut_F(P)`, the image of `N_T(P)` under conjugation. -/
def AutTGroup (F : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) :
    Subgroup (F.AutGroup P hP) :=
  (F.conjToAut P hP).range

/-- `Inn(P) ≤ Aut_F(P)`, the normal subgroup of inner automorphisms of `P`. -/
def InnGroup (F : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) :
    Subgroup (F.AutGroup P hP) :=
  (Subgroup.inclusion (le_normalizerIn_self hP)).range.map (F.conjToAut P hP)

lemma innGroup_normal (F : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) :
    (F.InnGroup P hP).Normal := by
  constructor
  rintro ⟨e, he⟩ hmem ⟨φ, hφ⟩
  rcases hmem with ⟨g, ⟨⟨x, hx⟩, rfl⟩, hg⟩
  have hinner : φ * e * φ⁻¹ = conjAut (φ ⟨x, hx⟩).1 (le_normalizerIn_self hP (φ ⟨x, hx⟩).2).2 := by
    have he_eq : e = conjAut x (le_normalizerIn_self hP hx).2 := congrArg Subtype.val hg.symm
    ext y
    subst he_eq
    change (φ (conjAut x (le_normalizerIn_self hP hx).2 (φ.symm y)) : S) =
      (φ ⟨x, hx⟩ : S) * (y : S) * (φ ⟨x, hx⟩ : S)⁻¹
    have hmap : φ (⟨x, hx⟩ * φ.symm y * ⟨x, hx⟩⁻¹) = φ ⟨x, hx⟩ * y * (φ ⟨x, hx⟩)⁻¹ := by
      simp [map_mul, map_inv]
    exact congrArg Subtype.val hmap
  refine ⟨⟨(φ ⟨x, hx⟩).1, le_normalizerIn_self hP (φ ⟨x, hx⟩).2⟩,
    ⟨⟨(φ ⟨x, hx⟩).1, (φ ⟨x, hx⟩).2⟩, rfl⟩, ?_⟩
  apply Subtype.ext
  exact hinner.symm

/-- `Out_F(P) = Aut_F(P) / Inn(P)`. -/
abbrev OutGroup (F : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) :=
  F.AutGroup P hP ⧸ F.InnGroup P hP

instance instInnNormal (F : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) :
    (F.InnGroup P hP).Normal :=
  F.innGroup_normal P hP

/-- `P ≤ T` is `F`-centric if `C_T(Q) ≤ Q` for every `Q` that is `F`-conjugate to `P`. -/
abbrev IsCentric (F : FusionSystemOn S T) (P : Subgroup S) : Prop :=
  P ≤ T ∧ ∀ Q : Subgroup S, F.IsConjugate P Q → centralizerIn T Q ≤ Q

/-- `P ≤ T` is `F`-radical if `O_p(Out_F(P)) = 1`, i.e., every normal `p`-subgroup of `Out_F(P)`
is trivial. -/
def IsRadical (F : FusionSystemOn S T) (p : ℕ) (P : Subgroup S) (hP : P ≤ T) : Prop :=
  ∀ N : Subgroup (F.OutGroup P hP), N.Normal → IsPGroup p N → N = ⊥

/-- `P ≤ T` is `F`-centric-radical. -/
def IsCentricRadical (F : FusionSystemOn S T) (p : ℕ) (P : Subgroup S) : Prop :=
  ∃ hP : P ≤ T, F.IsCentric P ∧ F.IsRadical p P hP

/-- `Q ≤ T` is normal in `F` (`Q ⊴ F`) if every morphism `φ ∈ F.hom U V` extends to a morphism
in `F.hom (U ⊔ Q) (V ⊔ Q)` mapping `Q` onto `Q`. -/
abbrev IsNormalInFusion (F : FusionSystemOn S T) (Q : Subgroup S) : Prop :=
  Q ≤ T ∧ ∀ {U V : Subgroup S} {φ : U →* V}, φ ∈ F.hom U V →
    ∃ ψ : ↥(U ⊔ Q) →* ↥(V ⊔ Q), ψ ∈ F.hom (U ⊔ Q) (V ⊔ Q) ∧
      (∀ u : U, (ψ ⟨u.1, Subgroup.mem_sup_left u.2⟩ : S) = (φ u : S)) ∧
      mapSubgroup ψ Q le_sup_right = Q

/-- `P ≤ T` is fully `F`-normalized if `|N_T(Q)| ≤ |N_T(P)|` for all `Q ∈ P^F`. -/
abbrev IsFullyNormalized [Fintype S] (F : FusionSystemOn S T) (P : Subgroup S) : Prop :=
  P ≤ T ∧ ∀ Q : Subgroup S, F.IsConjugate P Q →
    Nat.card (normalizerIn T Q) ≤ Nat.card (normalizerIn T P)

/-- `P ≤ T` is fully `F`-automized if `Aut_T(P)` is a Sylow `p`-subgroup of `Aut_F(P)`. -/
def IsFullyAutomized (F : FusionSystemOn S T) (p : ℕ) (P : Subgroup S) (hP : P ≤ T) : Prop :=
  ∃ syl : Sylow p (F.AutGroup P hP), (syl : Subgroup (F.AutGroup P hP)) = F.AutTGroup P hP

/-- The extension subgroup `N_φ = {g ∈ N_T(R) | φ c_g φ⁻¹ ∈ Aut_T(P)}` for `φ : R ≃* P`. -/
def NPhi (_F : FusionSystemOn S T) {R P : Subgroup S} (_hP : P ≤ T) (φ : R ≃* P) : Subgroup S where
  carrier := {g : S | ∃ hg : g ∈ normalizerIn T R,
    ∃ t : normalizerIn T P, ∀ y : P,
      (φ (conjAut g hg.2 (φ.symm y)) : S) = t.1 * (y : S) * t.1⁻¹}
  one_mem' := by
    refine ⟨(normalizerIn T R).one_mem, ⟨1, (normalizerIn T P).one_mem⟩, fun y => ?_⟩
    simp [conjAut]
  mul_mem' := by
    rintro a b ⟨ha, ta, hta⟩ ⟨hb, tb, htb⟩
    refine ⟨(normalizerIn T R).mul_mem ha hb,
      ⟨ta.1 * tb.1, (normalizerIn T P).mul_mem ta.2 tb.2⟩, fun y => ?_⟩
    have hstep : conjAut (a * b) ((normalizerIn T R).mul_mem ha hb).2 (φ.symm y) =
        conjAut a ha.2 (conjAut b hb.2 (φ.symm y)) := by
      ext
      simp [conjAut, mul_assoc]
    rw [hstep]
    have h1 := hta (φ (conjAut b hb.2 (φ.symm y)))
    simp only [MulEquiv.symm_apply_apply] at h1
    rw [h1, htb y]
    group
  inv_mem' := by
    rintro a ⟨ha, ta, hta⟩
    refine ⟨(normalizerIn T R).inv_mem ha,
      ⟨ta.1⁻¹, (normalizerIn T P).inv_mem ta.2⟩, fun y => ?_⟩
    have h1 := hta (φ (conjAut a⁻¹ ((normalizerIn T R).inv_mem ha).2 (φ.symm y)))
    have hcancel : conjAut a ha.2 (conjAut a⁻¹ ((normalizerIn T R).inv_mem ha).2 (φ.symm y)) = φ.symm y := by
      ext
      simp [conjAut, mul_assoc]
    simp only [MulEquiv.symm_apply_apply, hcancel, MulEquiv.apply_symm_apply] at h1
    calc
      (φ (conjAut a⁻¹ ((normalizerIn T R).inv_mem ha).2 (φ.symm y)) : S)
        = ta.1⁻¹ * (ta.1 * (φ (conjAut a⁻¹ ((normalizerIn T R).inv_mem ha).2 (φ.symm y)) : S) * ta.1⁻¹) * ta.1 := by group
      _ = ta.1⁻¹ * (y : S) * ta.1⁻¹⁻¹ := by rw [← h1]; group

lemma le_NPhi (F : FusionSystemOn S T) {R P : Subgroup S} (hR : R ≤ T) (hP : P ≤ T) (φ : R ≃* P) :
    R ≤ F.NPhi hP φ := by
  intro g hg
  refine ⟨le_normalizerIn_self hR hg,
    ⟨(φ ⟨g, hg⟩).1, le_normalizerIn_self hP (φ ⟨g, hg⟩).2⟩, fun y => ?_⟩
  have hmap : φ (⟨g, hg⟩ * φ.symm y * ⟨g, hg⟩⁻¹) = φ ⟨g, hg⟩ * y * (φ ⟨g, hg⟩)⁻¹ := by
    simp [map_mul, map_inv]
  exact congrArg Subtype.val hmap

lemma NPhi_le_normalizerIn (F : FusionSystemOn S T) {R P : Subgroup S} (hP : P ≤ T) (φ : R ≃* P) :
    F.NPhi hP φ ≤ normalizerIn T R :=
  fun _ hg => hg.1

/-- `P ≤ T` is `F`-receptive if every `F`-isomorphism `φ : R ≃* P` extends to `N_φ →* T`. -/
def IsReceptive (F : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) : Prop :=
  ∀ {R : Subgroup S} (hR : R ≤ T) (φ : R ≃* P), F.IsIso φ →
    ∃ ψ : ↥(F.NPhi hP φ) →* T, ψ ∈ F.hom (F.NPhi hP φ) T ∧
      ∀ x : R, (ψ ⟨x.1, F.le_NPhi hR hP φ x.2⟩ : S) = (φ x : S)

/-- Broto–Levi–Oliver saturation (AKO Def. I.2.2 / Prop. I.2.5): every fully `F`-normalized
subgroup is fully `F`-automized and `F`-receptive. -/
structure IsSaturated [Fintype S] (F : FusionSystemOn S T) (p : ℕ) : Prop where
  fullyNormalized_automized :
    ∀ {Q : Subgroup S} (hQ : Q ≤ T), F.IsFullyNormalized Q → F.IsFullyAutomized p Q hQ
  fullyNormalized_receptive :
    ∀ {Q : Subgroup S} (hQ : Q ≤ T), F.IsFullyNormalized Q → F.IsReceptive Q hQ

end FusionSystemOn

/-! ## Normal chains of non-trivial subgroups and normalizer fusion systems -/

/-- A normal chain `σ = (Q_0 < Q_1 < ⋯ < Q_m)` of non-trivial subgroups of `S`,
with every `Q_i` normal in the maximal term `Q_m`. -/
structure NormalChain (S : Type*) [Group S] where
  subgroups : List (Subgroup S)
  nonempty : subgroups ≠ []
  nontrivial_mem : ∀ Q ∈ subgroups, Q ≠ ⊥
  strict_chain : subgroups.Pairwise (· < ·)
  normal_in_top : ∀ Q ∈ subgroups, IsNormalSub Q (subgroups.getLast nonempty)

namespace NormalChain

variable {S : Type*} [Group S]

@[ext]
lemma ext {σ τ : NormalChain S} (h : σ.subgroups = τ.subgroups) : σ = τ := by
  cases σ
  cases τ
  simp only [NormalChain.mk.injEq]
  exact h

/-- Length `|σ| = m` of `σ = (Q_0 < ⋯ < Q_m)`. A singleton chain `(Q_0)` has length `0`. -/
def len (σ : NormalChain S) : ℕ :=
  σ.subgroups.length - 1

/-- The maximal term `Q^σ = Q_m`. -/
def top (σ : NormalChain S) : Subgroup S :=
  σ.subgroups.getLast σ.nonempty

/-- The minimal term `Q_σ = Q_0`. -/
def bot (σ : NormalChain S) : Subgroup S :=
  σ.subgroups.head σ.nonempty

lemma top_mem (σ : NormalChain S) : σ.top ∈ σ.subgroups :=
  List.getLast_mem σ.nonempty

lemma bot_mem (σ : NormalChain S) : σ.bot ∈ σ.subgroups :=
  List.head_mem σ.nonempty

lemma le_top (σ : NormalChain S) {Q : Subgroup S} (hQ : Q ∈ σ.subgroups) : Q ≤ σ.top :=
  (σ.normal_in_top Q hQ).1

lemma top_ne_bot (σ : NormalChain S) : σ.top ≠ ⊥ :=
  σ.nontrivial_mem σ.top σ.top_mem

/-- The chain normalizer inside `T ≤ S`: `N_T(σ) = ⋂_{Q ∈ σ} N_T(Q)`. -/
def normalizerIn (T : Subgroup S) (σ : NormalChain S) : Subgroup S where
  carrier := {g : S | g ∈ T ∧ ∀ Q ∈ σ.subgroups, ∀ x : S, g * x * g⁻¹ ∈ Q ↔ x ∈ Q}
  one_mem' := ⟨T.one_mem, fun _ _ _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨haT, haQ⟩ ⟨hbT, hbQ⟩
    refine ⟨T.mul_mem haT hbT, fun Q hQ x => ?_⟩
    have h1 : a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
    rw [h1, haQ Q hQ, hbQ Q hQ]
  inv_mem' := by
    rintro a ⟨haT, haQ⟩
    refine ⟨T.inv_mem haT, fun Q hQ x => ?_⟩
    have h1 := haQ Q hQ (a⁻¹ * x * a⁻¹⁻¹)
    have h2 : a * (a⁻¹ * x * a⁻¹⁻¹) * a⁻¹ = x := by group
    rw [h2] at h1
    exact h1.symm

lemma normalizerIn_le (T : Subgroup S) (σ : NormalChain S) :
    σ.normalizerIn T ≤ T :=
  fun _ hg => hg.1

lemma top_le_normalizerIn {T : Subgroup S} {σ : NormalChain S} (hTop : σ.top ≤ T) :
    σ.top ≤ σ.normalizerIn T := by
  intro g hg
  refine ⟨hTop hg, fun Q hQ x => ?_⟩
  have hN := (σ.normal_in_top Q hQ).2
  constructor
  · intro h
    have hinv := hN g⁻¹ (σ.top.inv_mem hg) (g * x * g⁻¹) h
    simpa [mul_assoc] using hinv
  · intro hx
    exact hN g hg x hx

/-- Singleton normal chain `(Q)` of length `0`. -/
def singleton (Q : Subgroup S) (hQ : Q ≠ ⊥) : NormalChain S where
  subgroups := [Q]
  nonempty := List.cons_ne_nil Q []
  nontrivial_mem := by
    intro R hR
    simp only [List.mem_singleton] at hR
    rwa [hR]
  strict_chain := List.pairwise_singleton (· < ·) Q
  normal_in_top := by
    intro R hR
    simp only [List.mem_singleton] at hR
    rcases hR with rfl
    refine ⟨le_rfl, fun g hg x hx => R.mul_mem (R.mul_mem hg hx) (R.inv_mem hg)⟩

@[simp]
lemma singleton_len (Q : Subgroup S) (hQ : Q ≠ ⊥) : (singleton Q hQ).len = 0 := rfl

@[simp]
lemma singleton_top (Q : Subgroup S) (hQ : Q ≠ ⊥) : (singleton Q hQ).top = Q := rfl

@[simp]
lemma singleton_bot (Q : Subgroup S) (hQ : Q ≠ ⊥) : (singleton Q hQ).bot = Q := rfl

/-- Append a strictly larger subgroup `P` normalizing every member of `σ`: `σ < P`. -/
def snoc (σ : NormalChain S) (P : Subgroup S) (hLt : σ.top < P)
    (hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) : NormalChain S where
  subgroups := σ.subgroups ++ [P]
  nonempty := List.append_ne_nil_of_right_ne_nil σ.subgroups (List.cons_ne_nil P [])
  nontrivial_mem := by
    intro R hR
    rcases List.mem_append.mp hR with h1 | h2
    · exact σ.nontrivial_mem R h1
    · simp only [List.mem_singleton] at h2
      rcases h2 with rfl
      intro hbot
      have hle : σ.top ≤ ⊥ := hbot ▸ hLt.le
      exact σ.top_ne_bot (le_bot_iff.mp hle)
  strict_chain := by
    rw [List.pairwise_append]
    refine ⟨σ.strict_chain, List.pairwise_singleton (· < ·) P, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    rcases hy with rfl
    exact lt_of_le_of_lt (σ.le_top hx) hLt
  normal_in_top := by
    intro R hR
    have hLast : (σ.subgroups ++ [P]).getLast
        (List.append_ne_nil_of_right_ne_nil σ.subgroups (List.cons_ne_nil P [])) = P := by
      simp
    rw [hLast]
    rcases List.mem_append.mp hR with h1 | h2
    · exact ⟨le_trans (σ.le_top h1) hLt.le, hNorm R h1⟩
    · simp only [List.mem_singleton] at h2
      rcases h2 with rfl
      exact ⟨le_rfl, fun g hg x hx => R.mul_mem (R.mul_mem hg hx) (R.inv_mem hg)⟩

lemma snoc_len (σ : NormalChain S) (P : Subgroup S) (hLt : σ.top < P)
    (hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) :
    (σ.snoc P hLt hNorm).len = σ.len + 1 := by
  simp only [snoc, len, List.length_append, List.length_singleton]
  have hpos : 0 < σ.subgroups.length := List.length_pos_of_ne_nil σ.nonempty
  omega

lemma snoc_top (σ : NormalChain S) (P : Subgroup S) (hLt : σ.top < P)
    (hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) :
    (σ.snoc P hLt hNorm).top = P := by
  simp [snoc, top]

lemma snoc_bot (σ : NormalChain S) (P : Subgroup S) (hLt : σ.top < P)
    (hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) :
    (σ.snoc P hLt hNorm).bot = σ.bot := by
  simp [snoc, bot, List.head_append_of_ne_nil σ.nonempty]

/-- Drop the top term of a chain of length `≥ 1`. -/
def dropLast (σ : NormalChain S) (hLen : 0 < σ.len) : NormalChain S where
  subgroups := σ.subgroups.dropLast
  nonempty := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_dropLast, List.length_nil] at hlen
    simp only [len] at hLen
    omega
  nontrivial_mem := fun Q hQ => σ.nontrivial_mem Q (List.dropLast_subset σ.subgroups hQ)
  strict_chain := by
    have hsplit := List.dropLast_append_getLast σ.nonempty
    have hch := σ.strict_chain
    rw [← hsplit, List.pairwise_append] at hch
    exact hch.1
  normal_in_top := by
    intro Q hQ
    have hmem_orig : Q ∈ σ.subgroups := List.dropLast_subset σ.subgroups hQ
    have hne : σ.subgroups.dropLast ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_dropLast, List.length_nil] at hlen
      simp only [len] at hLen
      omega
    have htop_mem : σ.subgroups.dropLast.getLast hne ∈ σ.subgroups :=
      List.dropLast_subset σ.subgroups (List.getLast_mem hne)
    have hN_top := σ.normal_in_top Q hmem_orig
    have htop_le : σ.subgroups.dropLast.getLast hne ≤ σ.top := σ.le_top htop_mem
    refine ⟨?_, fun g hg x hx => hN_top.2 g (htop_le hg) x hx⟩
    have hsplit := List.dropLast_append_getLast σ.nonempty
    have hch := σ.strict_chain
    rw [← hsplit, List.pairwise_append] at hch
    rcases List.mem_iff_getElem.mp hQ with ⟨i, hi, rfl⟩
    have hlast_idx : σ.subgroups.dropLast.length - 1 < σ.subgroups.dropLast.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
    have hlast_eq : σ.subgroups.dropLast.getLast hne =
        σ.subgroups.dropLast[σ.subgroups.dropLast.length - 1] :=
      List.getLast_eq_getElem hne
    rw [hlast_eq]
    by_cases heq : i = σ.subgroups.dropLast.length - 1
    · subst heq; exact le_rfl
    · have hlt : i < σ.subgroups.dropLast.length - 1 := by omega
      exact (List.pairwise_iff_getElem.mp hch.1 i (σ.subgroups.dropLast.length - 1) hi hlast_idx hlt).le

lemma dropLast_top_lt (σ : NormalChain S) (hLen : 0 < σ.len) :
    (σ.dropLast hLen).top < σ.top := by
  have hsplit := List.dropLast_append_getLast σ.nonempty
  have hch := σ.strict_chain
  rw [← hsplit, List.pairwise_append] at hch
  exact hch.2.2 (σ.dropLast hLen).top (List.getLast_mem (σ.dropLast hLen).nonempty)
    σ.top (List.mem_singleton.mpr rfl)

lemma snoc_dropLast (σ : NormalChain S) (hLen : 0 < σ.len) :
    (σ.dropLast hLen).snoc σ.top (σ.dropLast_top_lt hLen)
      (fun Q hQ g hg x hx => (σ.normal_in_top Q (List.dropLast_subset σ.subgroups hQ)).2 g hg x hx) = σ := by
  ext
  simp [snoc, dropLast, top, List.dropLast_append_getLast σ.nonempty]

/-- Drop the bottom term of a chain of length `≥ 1`. -/
def tail (σ : NormalChain S) (hLen : 0 < σ.len) : NormalChain S where
  subgroups := σ.subgroups.tail
  nonempty := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_tail, List.length_nil] at hlen
    simp only [len] at hLen
    omega
  nontrivial_mem := fun Q hQ => σ.nontrivial_mem Q (List.mem_of_mem_tail hQ)
  strict_chain := by
    cases hs : σ.subgroups with
    | nil => exact absurd hs σ.nonempty
    | cons a l =>
      have hch := σ.strict_chain
      rw [hs, List.pairwise_cons] at hch
      exact hch.2
  normal_in_top := by
    intro Q hQ
    have hne : σ.subgroups.tail ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_tail, List.length_nil] at hlen
      simp only [len] at hLen
      omega
    have hlast : σ.subgroups.tail.getLast hne = σ.top := by
      rcases List.exists_cons_of_ne_nil σ.nonempty with ⟨a, l, hs⟩
      have hne' : l ≠ [] := by simpa [hs] using hne
      calc
        σ.subgroups.tail.getLast hne = l.getLast hne' := by simp [hs]
        _ = (a :: l).getLast (List.cons_ne_nil a l) := (List.getLast_cons hne').symm
        _ = σ.top := by simp [top, hs]
    rw [hlast]
    exact σ.normal_in_top Q (List.mem_of_mem_tail hQ)

lemma tail_len (σ : NormalChain S) (hLen : 0 < σ.len) :
    (σ.tail hLen).len + 1 = σ.len := by
  simp only [tail, len, List.length_tail]
  simp only [len] at hLen
  omega

lemma mulEquiv_hom_inj {P Q : Subgroup S} (e : P ≃* Q) :
    Function.Injective e.toMonoidHom := e.injective

/-- Image of a normal chain `σ` under an `F`-morphism `φ : P →* Q` whose domain `P` contains `σ.top`. -/
noncomputable def map {P Q : Subgroup S} (φ : P →* Q) (hInj : Function.Injective φ)
    (σ : NormalChain S) (hTop : σ.top ≤ P) : NormalChain S where
  subgroups :=
    letI := Classical.decPred (fun R : Subgroup S => R ≤ P)
    σ.subgroups.map (fun R => if hR : R ≤ P then mapSubgroup φ R hR else ⊥)
  nonempty := by
    simpa using σ.nonempty
  nontrivial_mem := by
    classical
    intro R' hR'
    rcases List.mem_map.mp hR' with ⟨R, hRmem, rfl⟩
    have hRP : R ≤ P := le_trans (σ.le_top hRmem) hTop
    simp only [hRP, ↓reduceDIte]
    intro hbot
    apply σ.nontrivial_mem R hRmem
    rw [eq_bot_iff]
    intro x hx
    have hmem : (φ ⟨x, hRP hx⟩ : S) ∈ (⊥ : Subgroup S) := by
      rw [← hbot]
      exact mem_mapSubgroup.mpr ⟨x, hx, rfl⟩
    have h1 : φ ⟨x, hRP hx⟩ = 1 := Subtype.ext (Subgroup.mem_bot.mp hmem)
    have h2 : (⟨x, hRP hx⟩ : P) = 1 := hInj (by simpa using h1)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val h2)
  strict_chain := by
    classical
    rw [List.pairwise_map]
    refine σ.strict_chain.imp_of_mem ?_
    intro a b haMem hbMem hlt
    have ha : a ≤ P := le_trans (σ.le_top haMem) hTop
    have hb : b ≤ P := le_trans (σ.le_top hbMem) hTop
    simp only [ha, hb, ↓reduceDIte]
    constructor
    · intro y hy
      rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
      exact mem_mapSubgroup.mpr ⟨x, hlt.le hx, rfl⟩
    · intro hle'
      apply hlt.not_ge
      intro x hx
      have hmem : (φ ⟨x, hb hx⟩ : S) ∈ mapSubgroup φ a ha :=
        hle' (mem_mapSubgroup.mpr ⟨x, hx, rfl⟩)
      rcases mem_mapSubgroup.mp hmem with ⟨x', hx', heq⟩
      have hxx : (⟨x', ha hx'⟩ : P) = ⟨x, hb hx⟩ := hInj (Subtype.ext heq)
      have hx_eq : x' = x := congrArg Subtype.val hxx
      rwa [← hx_eq]
  normal_in_top := by
    classical
    intro R' hR'
    have hne_map : (σ.subgroups.map (fun R => if hR : R ≤ P then mapSubgroup φ R hR else ⊥)) ≠ [] := by
      simpa using σ.nonempty
    have hlast : (σ.subgroups.map (fun R => if hR : R ≤ P then mapSubgroup φ R hR else ⊥)).getLast
        hne_map = mapSubgroup φ σ.top hTop := by
      rw [List.getLast_map]
      have hTop' : σ.subgroups.getLast σ.nonempty ≤ P := hTop
      simp only [hTop', ↓reduceDIte]
      rfl
    rw [hlast]
    rcases List.mem_map.mp hR' with ⟨R, hRmem, rfl⟩
    have hRP : R ≤ P := le_trans (σ.le_top hRmem) hTop
    simp only [hRP, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
      exact mem_mapSubgroup.mpr ⟨x, σ.le_top hRmem hx, rfl⟩
    · intro g hg x hx
      rcases mem_mapSubgroup.mp hg with ⟨g0, hg0, rfl⟩
      rcases mem_mapSubgroup.mp hx with ⟨x0, hx0, rfl⟩
      have hconj := (σ.normal_in_top R hRmem).2 g0 hg0 x0 hx0
      refine mem_mapSubgroup.mpr ⟨g0 * x0 * g0⁻¹, hconj, ?_⟩
      have hmap : φ (⟨g0, hTop hg0⟩ * ⟨x0, hRP hx0⟩ * ⟨g0, hTop hg0⟩⁻¹) =
          φ ⟨g0, hTop hg0⟩ * φ ⟨x0, hRP hx0⟩ * (φ ⟨g0, hTop hg0⟩)⁻¹ := by
        rw [map_mul, map_mul, map_inv]
      exact congrArg (fun z : Q => (z : S)) hmap

@[simp]
lemma map_length {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) :
    (σ.map φ hInj hTop).subgroups.length = σ.subgroups.length := by
  simp [map]

@[simp]
lemma map_len {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) :
    (σ.map φ hInj hTop).len = σ.len := by
  simp [len]

@[simp]
lemma map_top {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) :
    (σ.map φ hInj hTop).top = mapSubgroup φ σ.top hTop := by
  classical
  simp only [top, map, List.getLast_map]
  have hT : σ.subgroups.getLast σ.nonempty ≤ P := hTop
  simp only [hT, ↓reduceDIte]

@[simp]
lemma map_bot {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) :
    (σ.map φ hInj hTop).bot = mapSubgroup φ σ.bot (le_trans (σ.le_top σ.bot_mem) hTop) := by
  classical
  simp only [bot, map, List.head_map]
  have hB : σ.subgroups.head σ.nonempty ≤ P := le_trans (σ.le_top σ.bot_mem) hTop
  simp only [hB, ↓reduceDIte]

@[simp]
lemma map_getElem {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) {i : ℕ}
    (hi : i < (σ.map φ hInj hTop).subgroups.length) :
    (σ.map φ hInj hTop).subgroups[i]'hi =
      mapSubgroup φ (σ.subgroups[i]'(by simpa [map] using hi))
        (le_trans (σ.le_top (List.getElem_mem (by simpa [map] using hi))) hTop) := by
  classical
  simp [map, le_trans (σ.le_top (List.getElem_mem (by simpa [map] using hi))) hTop]

end NormalChain

/-! ## Normalizer fusion system `N_F(σ)` and fully `F`-normalized chains -/

namespace FusionSystemOn

variable {S : Type*} [Group S] {T : Subgroup S}

/-- The normalizer fusion system `N_F(σ)` on `N_T(σ)` (Linckelmann 2009 §5.2–5.3; KLLS 2019 §2, §4).
A morphism `φ : U →* V` between subgroups `U, V ≤ N_T(σ)` belongs to `N_F(σ)` iff it extends
to a morphism `ψ ∈ F.hom (U ⊔ Q^σ) (V ⊔ Q^σ)` preserving every `Q_i ∈ σ`. -/
def normalizerChain (F : FusionSystemOn S T) (σ : NormalChain S) (hTop : σ.top ≤ T) :
    FusionSystemOn S (σ.normalizerIn T) where
  hom U V := {φ : U →* V | U ≤ σ.normalizerIn T ∧ V ≤ σ.normalizerIn T ∧
    ∃ ψ : ↥(U ⊔ σ.top) →* ↥(V ⊔ σ.top), ψ ∈ F.hom (U ⊔ σ.top) (V ⊔ σ.top) ∧
      (∀ u : U, (ψ ⟨u.1, Subgroup.mem_sup_left u.2⟩ : S) = (φ u : S)) ∧
      ∀ Q (hQ : Q ∈ σ.subgroups), mapSubgroup ψ Q (le_trans (σ.le_top hQ) le_sup_right) = Q}
  hom_le h := ⟨h.1, h.2.1⟩
  hom_inj := by
    rintro U V φ ⟨_, _, ψ, hψ, hExt, _⟩ x y hxy
    have h1 : ψ ⟨x.1, Subgroup.mem_sup_left x.2⟩ = ψ ⟨y.1, Subgroup.mem_sup_left y.2⟩ := by
      ext
      rw [hExt x, hExt y, hxy]
    have h2 := F.hom_inj hψ h1
    exact Subtype.ext (congrArg (fun z : ↥(U ⊔ σ.top) => (z : S)) h2)
  id_mem := by
    intro P hP
    refine ⟨hP, hP, MonoidHom.id _, F.id_mem (sup_le (le_trans hP (σ.normalizerIn_le T)) hTop),
      fun _ => rfl, fun Q _ => ?_⟩
    ext y
    simp [mem_mapSubgroup]
  comp_mem := by
    rintro P Q R φ₁ φ₂ ⟨hP, hQ, ψ₁, hψ₁, hExt₁, hPres₁⟩ ⟨_, hR, ψ₂, hψ₂, hExt₂, hPres₂⟩
    refine ⟨hP, hR, ψ₂.comp ψ₁, F.comp_mem hψ₁ hψ₂, ?_, ?_⟩
    · intro u
      have h1 : ψ₁ ⟨u.1, Subgroup.mem_sup_left u.2⟩ = ⟨(φ₁ u).1, Subgroup.mem_sup_left (φ₁ u).2⟩ :=
        Subtype.ext (hExt₁ u)
      change (ψ₂ (ψ₁ ⟨u.1, Subgroup.mem_sup_left u.2⟩) : S) = (φ₂ (φ₁ u) : S)
      rw [h1, hExt₂ (φ₁ u)]
    · intro K hK
      ext y
      rw [mem_mapSubgroup]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h1 : (ψ₁ ⟨x, le_trans (σ.le_top hK) le_sup_right hx⟩ : S) ∈ K :=
          mem_of_mapSubgroup_eq (hPres₁ K hK) hx
        exact mem_of_mapSubgroup_eq (hPres₂ K hK) h1
      · intro hy
        rw [← hPres₂ K hK] at hy
        rcases mem_mapSubgroup.mp hy with ⟨z, hzK, rfl⟩
        have hz := hzK
        rw [← hPres₁ K hK] at hz
        rcases mem_mapSubgroup.mp hz with ⟨x, hx, hzx⟩
        refine ⟨x, hx, ?_⟩
        change (ψ₂ (ψ₁ ⟨x, le_trans (σ.le_top hK) le_sup_right hx⟩) : S) =
          (ψ₂ ⟨z, le_trans (σ.le_top hK) le_sup_right hzK⟩ : S)
        exact congrArg (fun u : ↥(Q ⊔ σ.top) => (ψ₂ u : S)) (Subtype.ext hzx)
  incl_mem := by
    intro P Q hPQ hQ
    have hP : P ≤ σ.normalizerIn T := le_trans hPQ hQ
    refine ⟨hP, hQ, Subgroup.inclusion (sup_le_sup_right hPQ σ.top),
      F.incl_mem (sup_le_sup_right hPQ σ.top)
        (sup_le (le_trans hQ (σ.normalizerIn_le T)) hTop),
      fun _ => rfl, fun K _ => ?_⟩
    ext y
    simp [mem_mapSubgroup]
  conj_mem := by
    intro g hg P Q hP hQ hConj
    have hgT : g ∈ T := hg.1
    have hPT : P ⊔ σ.top ≤ T := sup_le (le_trans hP (σ.normalizerIn_le T)) hTop
    have hQT : Q ⊔ σ.top ≤ T := sup_le (le_trans hQ (σ.normalizerIn_le T)) hTop
    have hConjSup : ∀ x ∈ P ⊔ σ.top, g * x * g⁻¹ ∈ Q ⊔ σ.top := by
      intro x hx
      refine sup_induction (p := fun y _ => g * y * g⁻¹ ∈ Q ⊔ σ.top)
        (fun a ha => Subgroup.mem_sup_left (hConj a ha))
        (fun b hb => Subgroup.mem_sup_right ((hg.2 σ.top σ.top_mem b).mpr hb))
        (by simp)
        (fun a b _ _ ha hb => by
          have hmul : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [hmul]
          exact (Q ⊔ σ.top).mul_mem ha hb)
        (fun a _ ha => by
          have hinv : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [hinv]
          exact (Q ⊔ σ.top).inv_mem ha)
        hx
    refine ⟨hP, hQ, conjHom g hConjSup, F.conj_mem g hgT hPT hQT hConjSup, fun _ => rfl, ?_⟩
    intro K hK
    ext y
    rw [mem_mapSubgroup]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hg.2 K hK x).mpr hx
    · intro hy
      refine ⟨g⁻¹ * y * g, ?_, by simp [conjHom]; group⟩
      have h1 := (hg.2 K hK (g⁻¹ * y * g)).mp
      have h2 : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
      rw [h2] at h1
      exact h1 hy
  iso_inv_mem := by
    rintro P Q e ⟨hP, hQ, ψ, hψ, hExt, hPres⟩
    have hSurj : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      refine sup_induction
        (p := fun z hz => ∃ u : ↥(P ⊔ σ.top), ψ u = ⟨z, hz⟩)
        (fun a ha => ⟨⟨(e.symm ⟨a, ha⟩).1, Subgroup.mem_sup_left (e.symm ⟨a, ha⟩).2⟩, by
          ext; rw [hExt]; simp⟩)
        (fun b hb => by
          have hb' : b ∈ mapSubgroup ψ σ.top le_sup_right := by
            rw [hPres σ.top σ.top_mem]; exact hb
          rcases mem_mapSubgroup.mp hb' with ⟨x, hx, rfl⟩
          exact ⟨⟨x, Subgroup.mem_sup_right hx⟩, rfl⟩)
        ⟨1, map_one ψ⟩
        (fun a b _ _ ⟨u1, hu1⟩ ⟨u2, hu2⟩ => ⟨u1 * u2, by rw [map_mul, hu1, hu2]; rfl⟩)
        (fun a _ ⟨u, hu⟩ => ⟨u⁻¹, by rw [map_inv, hu]; rfl⟩)
        hy
    let eSup : ↥(P ⊔ σ.top) ≃* ↥(Q ⊔ σ.top) := MulEquiv.ofBijective ψ ⟨F.hom_inj hψ, hSurj⟩
    refine ⟨hQ, hP, eSup.symm.toMonoidHom, F.iso_inv_mem eSup hψ, ?_, ?_⟩
    · intro v
      have h1 : ψ ⟨(e.symm v).1, Subgroup.mem_sup_left (e.symm v).2⟩ =
          ⟨v.1, Subgroup.mem_sup_left v.2⟩ := by
        ext
        rw [hExt]
        simp
      have h2 : eSup.symm ⟨v.1, Subgroup.mem_sup_left v.2⟩ =
          ⟨(e.symm v).1, Subgroup.mem_sup_left (e.symm v).2⟩ :=
        eSup.symm_apply_eq.mpr h1.symm
      exact congrArg Subtype.val h2
    · intro K hK
      ext x
      rw [mem_mapSubgroup]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ mapSubgroup ψ K (le_trans (σ.le_top hK) le_sup_right) := by
          rw [hPres K hK]; exact hy
        rcases mem_mapSubgroup.mp hy' with ⟨x0, hx0, hxy⟩
        have heq : eSup ⟨x0, le_trans (σ.le_top hK) le_sup_right hx0⟩ =
            ⟨y, le_trans (σ.le_top hK) le_sup_right hy⟩ := Subtype.ext hxy
        have hsym := eSup.symm_apply_eq.mpr heq.symm
        change (eSup.symm ⟨y, le_trans (σ.le_top hK) le_sup_right hy⟩ : S) ∈ K
        rw [hsym]
        exact hx0
      · intro hx
        have hy : (ψ ⟨x, le_trans (σ.le_top hK) le_sup_right hx⟩ : S) ∈ K :=
          mem_of_mapSubgroup_eq (hPres K hK) hx
        refine ⟨(ψ ⟨x, le_trans (σ.le_top hK) le_sup_right hx⟩ : S), hy, ?_⟩
        change (eSup.symm (eSup ⟨x, le_trans (σ.le_top hK) le_sup_right hx⟩) : S) = x
        simp
  restrict_mem := by
    rintro P P' Q Q' φ hP' hQ' hIm ⟨hP, _, ψ, hψ, hExt, hPres⟩
    have hSupIm : ∀ x (hx : x ∈ P' ⊔ σ.top),
        (ψ ⟨x, sup_le_sup_right hP' σ.top hx⟩ : S) ∈ Q' ⊔ σ.top := by
      intro x hx
      refine sup_induction
        (p := fun y hy => (ψ ⟨y, sup_le_sup_right hP' σ.top hy⟩ : S) ∈ Q' ⊔ σ.top)
        (fun a ha => Subgroup.mem_sup_left (by rw [hExt ⟨a, hP' ha⟩]; exact hIm a ha))
        (fun b hb => Subgroup.mem_sup_right (mem_of_mapSubgroup_eq (hPres σ.top σ.top_mem) hb))
        (by change (ψ 1 : S) ∈ Q' ⊔ σ.top; simp)
        (fun a b ha hb iha ihb => by
          change (ψ (⟨a, sup_le_sup_right hP' σ.top ha⟩ * ⟨b, sup_le_sup_right hP' σ.top hb⟩) : S) ∈ _
          rw [map_mul]
          exact (Q' ⊔ σ.top).mul_mem iha ihb)
        (fun a ha iha => by
          change (ψ ⟨a, sup_le_sup_right hP' σ.top ha⟩⁻¹ : S) ∈ _
          rw [map_inv]
          exact (Q' ⊔ σ.top).inv_mem iha)
        hx
    refine ⟨le_trans hP' hP, hQ', restrictHom ψ (sup_le_sup_right hP' σ.top) hSupIm,
      F.restrict_mem (sup_le_sup_right hP' σ.top)
        (sup_le (le_trans hQ' (σ.normalizerIn_le T)) hTop) hSupIm hψ,
      fun u => hExt ⟨u.1, hP' u.2⟩, ?_⟩
    intro K hK
    ext y
    have hiff : y ∈ mapSubgroup ψ K (le_trans (σ.le_top hK) le_sup_right) ↔ y ∈ K := by
      rw [hPres K hK]
    rw [← hiff, mem_mapSubgroup, mem_mapSubgroup]
    rfl

/-- Normalizer of a single non-trivial subgroup `Q ≤ T`: `N_F(Q) = N_F((Q))`. -/
def normalizerSub (F : FusionSystemOn S T) (Q : Subgroup S) (hQ : Q ≠ ⊥) (hQT : Q ≤ T) :
    FusionSystemOn S ((NormalChain.singleton Q hQ).normalizerIn T) :=
  F.normalizerChain (NormalChain.singleton Q hQ) hQT

/-- Two normal chains `σ, τ` (with tops in `T`) are `F`-isomorphic if there is an `F`-isomorphism
`e : σ.top ≃* τ.top` carrying `σ` term-by-term onto `τ`. -/
def ChainIso (F : FusionSystemOn S T) (σ τ : NormalChain S) : Prop :=
  ∃ e : σ.top ≃* τ.top, F.IsIso e ∧
    σ.map e.toMonoidHom (NormalChain.mulEquiv_hom_inj e) le_rfl = τ

lemma chainIso_refl (F : FusionSystemOn S T) (σ : NormalChain S) (hTop : σ.top ≤ T) :
    F.ChainIso σ σ := by
  classical
  refine ⟨MulEquiv.refl σ.top, F.id_mem hTop, ?_⟩
  apply NormalChain.ext
  simp only [NormalChain.map]
  conv_rhs => rw [← List.map_id σ.subgroups]
  apply List.map_congr_left
  intro R hR
  simp only [σ.le_top hR, ↓reduceDIte]
  ext y
  simp [mem_mapSubgroup]

/-- Recursive definition of a fully `F`-normalized normal chain (Linckelmann 2009 §5.2–5.3;
KLLS 2019 §2): `Q_0` is fully `F`-normalized, and if `|σ| ≥ 1` then `σ_{≥ 1}` is
fully `N_F(Q_0)`-normalized. -/
def IsFullyNormalizedChain [Fintype S] :
    ∀ (n : ℕ) {T : Subgroup S} (_F : FusionSystemOn S T) (σ : NormalChain S),
      σ.len = n → Prop
  | 0, T, F, σ, _ => σ.top ≤ T ∧ F.IsFullyNormalized σ.bot
  | n + 1, T, F, σ, hLen =>
    ∃ (hTop : σ.top ≤ T),
      F.IsFullyNormalized σ.bot ∧
      (σ.tail (by omega)).top ≤ (NormalChain.singleton σ.bot (σ.nontrivial_mem _ σ.bot_mem)).normalizerIn T ∧
      IsFullyNormalizedChain n
        (F.normalizerSub σ.bot (σ.nontrivial_mem _ σ.bot_mem) (le_trans (σ.le_top σ.bot_mem) hTop))
        (σ.tail (by omega))
        (by have := σ.tail_len (by omega); omega)

/-! ## Local invariants with compatible-family data -/

/-- A twisting-parameter system `K` on subgroups of `S` equipped with pullback along group
isomorphisms (modeling `H^2(Out(P), k^×)` or Külshammer–Puig compatible families). -/
structure TwistingSystem (S : Type*) [Group S] where
  ClassAt : Subgroup S → Type*
  pullback : ∀ {P Q : Subgroup S}, (P ≃* Q) → ClassAt Q → ClassAt P

/-- An `F`-compatible family `α` in a twisting system `K` (KLLS 2019, Definition 4.1):
for every `F`-isomorphism `e : P ≃* Q`, `K.pullback e (α Q) = α P`. -/
structure CompatibleFamily {S : Type*} [Group S] {T : Subgroup S}
    (F : FusionSystemOn S T) (K : TwistingSystem S) where
  atSub : ∀ (P : Subgroup S), K.ClassAt P
  compat : ∀ {P Q : Subgroup S} (e : P ≃* Q), F.IsIso e →
    K.pullback e (atSub Q) = atSub P

/-- Restriction of an `F`-compatible family `α` to a normalizer fusion system `N_F(σ)`
(KLLS 2019, Proposition 4.6(3)): on every `P` containing `σ.top`, the component is the
restriction of `α_P` along `Out_{N_F(σ)}(P) ↪ Out_F(P)`. -/
def CompatibleFamily.restrictToChain {S : Type*} [Group S] {T : Subgroup S}
    {F : FusionSystemOn S T} {K : TwistingSystem S}
    (α : CompatibleFamily F K) (σ : NormalChain S) (hTop : σ.top ≤ T) :
    CompatibleFamily (F.normalizerChain σ hTop) K where
  atSub := α.atSub
  compat := by
    intro P Q e he
    rcases he with ⟨_, hQ, ψ, hψ, hExt, _⟩
    have heF : F.IsIso e := by
      have hIm : ∀ x (hx : x ∈ P), (ψ ⟨x, Subgroup.mem_sup_left hx⟩ : S) ∈ Q := by
        intro x hx
        rw [hExt ⟨x, hx⟩]
        exact (e ⟨x, hx⟩).2
      have hQT : Q ≤ T := le_trans hQ (σ.normalizerIn_le T)
      have hres := F.restrict_mem le_sup_left hQT hIm hψ
      have heq : restrictHom ψ le_sup_left hIm = e.toMonoidHom := by
        ext x
        exact hExt x
      change e.toMonoidHom ∈ F.hom P Q
      rw [← heq]
      exact hres
    exact α.compat e heF

/-- A local invariant `Ψ` on triples `(P, Aut_E(P), β)` with values in an abelian group `A`,
satisfying:
1. **Radical vanishing**: whenever `O_p(Out_E(P)) ≠ 1`, `Ψ(E, P, β) = 0`.
2. **Isomorphism invariance**: any group isomorphism `e : P₁ ≃* P₂` conjugating `Aut_{E₁}(P₁)`
   onto `Aut_{E₂}(P₂)` preserves `Ψ` under pullback of the twisting class. -/
structure LocalInvariant (p : ℕ) (S : Type*) [Group S] (K : TwistingSystem S)
    (A : Type*) [AddCommGroup A] where
  eval : ∀ {T : Subgroup S} (_E : FusionSystemOn S T) (P : Subgroup S) (_hP : P ≤ T),
    K.ClassAt P → A
  vanish_of_not_radical :
    ∀ {T : Subgroup S} (E : FusionSystemOn S T) (P : Subgroup S) (hP : P ≤ T) (β : K.ClassAt P),
      ¬ E.IsRadical p P hP → eval E P hP β = 0
  iso_invariant :
    ∀ {T₁ T₂ : Subgroup S} (E₁ : FusionSystemOn S T₁) (E₂ : FusionSystemOn S T₂)
      {P₁ P₂ : Subgroup S} (hP₁ : P₁ ≤ T₁) (hP₂ : P₂ ≤ T₂)
      (β₂ : K.ClassAt P₂) (e : P₁ ≃* P₂),
      (∀ γ : P₁ ≃* P₁, γ ∈ E₁.AutGroup P₁ hP₁ ↔
        (e.symm.trans (γ.trans e)) ∈ E₂.AutGroup P₂ hP₂) →
      eval E₁ P₁ hP₁ (K.pullback e β₂) = eval E₂ P₂ hP₂ β₂

end FusionSystemOn

end TruthMines.FusionSystemDadeCancellation
