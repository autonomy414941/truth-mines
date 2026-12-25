module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Sylow
public import TruthMines.Results.FusionSystemDadeCancellation.Statement.Defs

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FusionSystemDadeCancellation

variable {S : Type*} [Group S] {T : Subgroup S}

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

lemma mapSubgroup_le {P Q : Subgroup S} (φ : P →* Q) (R : Subgroup S) (hR : R ≤ P) :
    mapSubgroup φ R hR ≤ Q := by
  intro y hy
  rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
  exact (φ ⟨x, hR hx⟩).2

lemma normalizerIn_le (T Q : Subgroup S) : normalizerIn T Q ≤ T :=
  fun _ hg => hg.1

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

lemma isNormalSub_iff_le_normalizerIn {Q P T : Subgroup S} (hPT : P ≤ T) :
    IsNormalSub Q P ↔ Q ≤ P ∧ P ≤ normalizerIn T Q := by
  constructor
  · rintro ⟨hQP, hN⟩
    refine ⟨hQP, fun g hg => ⟨hPT hg, fun x => ⟨fun h => ?_, fun hx => hN g hg x hx⟩⟩⟩
    have hinv := hN g⁻¹ (P.inv_mem hg) (g * x * g⁻¹) h
    simpa [mul_assoc] using hinv
  · rintro ⟨hQP, hP⟩
    exact ⟨hQP, fun g hg x hx => ((hP hg).2 x).mpr hx⟩

namespace FusionSystemOn

lemma isConjugate_refl (F : FusionSystemOn S T) {P : Subgroup S} (hP : P ≤ T) :
    F.IsConjugate P P :=
  ⟨MulEquiv.refl P, F.id_mem hP⟩

end FusionSystemOn

namespace FusionSystemOn

lemma isConjugate_symm (F : FusionSystemOn S T) {P Q : Subgroup S}
    (h : F.IsConjugate P Q) : F.IsConjugate Q P := by
  rcases h with ⟨e, he⟩
  exact ⟨e.symm, F.iso_inv_mem e he⟩

end FusionSystemOn

namespace FusionSystemOn

lemma isConjugate_trans (F : FusionSystemOn S T) {P Q R : Subgroup S}
    (h1 : F.IsConjugate P Q) (h2 : F.IsConjugate Q R) : F.IsConjugate P R := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1.trans e2, F.comp_mem he1 he2⟩

end FusionSystemOn

namespace FusionSystemOn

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

end FusionSystemOn

namespace FusionSystemOn

lemma equivImage_isIso (F : FusionSystemOn S T) {P Q : Subgroup S}
    {φ : P →* Q} (hφ : φ ∈ F.hom P Q) : F.IsIso (F.equivImage hφ) := by
  have hQ : Q ≤ T := (F.hom_le hφ).2
  exact F.restrict_mem le_rfl (le_trans (imageSubgroup_le φ) hQ)
    (fun x hx => mem_imageSubgroup.mpr ⟨⟨x, hx⟩, rfl⟩) hφ

end FusionSystemOn

namespace FusionSystemOn

lemma NPhi_le_normalizerIn (F : FusionSystemOn S T) {R P : Subgroup S} (hP : P ≤ T) (φ : R ≃* P) :
    F.NPhi hP φ ≤ normalizerIn T R :=
  fun _ hg => hg.1

end FusionSystemOn

namespace NormalChain

@[ext]
lemma ext {σ τ : NormalChain S} (h : σ.subgroups = τ.subgroups) : σ = τ := by
  cases σ
  cases τ
  simp only [NormalChain.mk.injEq]
  exact h

end NormalChain

namespace NormalChain

lemma top_ne_bot (σ : NormalChain S) : σ.top ≠ ⊥ :=
  σ.nontrivial_mem σ.top σ.top_mem

end NormalChain

namespace NormalChain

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

end NormalChain

namespace NormalChain

@[simp]
lemma singleton_len (Q : Subgroup S) (hQ : Q ≠ ⊥) : (singleton Q hQ).len = 0 := rfl

end NormalChain

namespace NormalChain

@[simp]
lemma singleton_top (Q : Subgroup S) (hQ : Q ≠ ⊥) : (singleton Q hQ).top = Q := rfl

end NormalChain

namespace NormalChain

@[simp]
lemma singleton_bot (Q : Subgroup S) (hQ : Q ≠ ⊥) : (singleton Q hQ).bot = Q := rfl

end NormalChain

namespace NormalChain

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

end NormalChain

namespace NormalChain

lemma snoc_len (σ : NormalChain S) (P : Subgroup S) (hLt : σ.top < P)
    (hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) :
    (σ.snoc P hLt hNorm).len = σ.len + 1 := by
  simp only [snoc, len, List.length_append, List.length_singleton]
  have hpos : 0 < σ.subgroups.length := List.length_pos_of_ne_nil σ.nonempty
  omega

end NormalChain

namespace NormalChain

lemma snoc_top (σ : NormalChain S) (P : Subgroup S) (hLt : σ.top < P)
    (hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) :
    (σ.snoc P hLt hNorm).top = P := by
  simp [snoc, top]

end NormalChain

namespace NormalChain

lemma snoc_bot (σ : NormalChain S) (P : Subgroup S) (hLt : σ.top < P)
    (hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) :
    (σ.snoc P hLt hNorm).bot = σ.bot := by
  simp [snoc, bot, List.head_append_of_ne_nil σ.nonempty]

end NormalChain

namespace NormalChain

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

end NormalChain

namespace NormalChain

lemma dropLast_top_lt (σ : NormalChain S) (hLen : 0 < σ.len) :
    (σ.dropLast hLen).top < σ.top := by
  have hsplit := List.dropLast_append_getLast σ.nonempty
  have hch := σ.strict_chain
  rw [← hsplit, List.pairwise_append] at hch
  exact hch.2.2 (σ.dropLast hLen).top (List.getLast_mem (σ.dropLast hLen).nonempty)
    σ.top (List.mem_singleton.mpr rfl)

end NormalChain

namespace NormalChain

lemma snoc_dropLast (σ : NormalChain S) (hLen : 0 < σ.len) :
    (σ.dropLast hLen).snoc σ.top (σ.dropLast_top_lt hLen)
      (fun Q hQ g hg x hx => (σ.normal_in_top Q (List.dropLast_subset σ.subgroups hQ)).2 g hg x hx) = σ := by
  ext
  simp [snoc, dropLast, top, List.dropLast_append_getLast σ.nonempty]

end NormalChain

namespace NormalChain

@[simp]
lemma map_length {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) :
    (σ.map φ hInj hTop).subgroups.length = σ.subgroups.length := by
  simp [map]

end NormalChain

namespace NormalChain

@[simp]
lemma map_len {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) :
    (σ.map φ hInj hTop).len = σ.len := by
  simp [len]

end NormalChain

namespace NormalChain

@[simp]
lemma map_top {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) :
    (σ.map φ hInj hTop).top = mapSubgroup φ σ.top hTop := by
  classical
  simp only [top, map, List.getLast_map]
  have hT : σ.subgroups.getLast σ.nonempty ≤ P := hTop
  simp only [hT, ↓reduceDIte]

end NormalChain

namespace NormalChain

@[simp]
lemma map_bot {P Q : Subgroup S} (φ : P →* Q) {hInj : Function.Injective φ}
    (σ : NormalChain S) (hTop : σ.top ≤ P) :
    (σ.map φ hInj hTop).bot = mapSubgroup φ σ.bot (le_trans (σ.le_top σ.bot_mem) hTop) := by
  classical
  simp only [bot, map, List.head_map]
  have hB : σ.subgroups.head σ.nonempty ≤ P := le_trans (σ.le_top σ.bot_mem) hTop
  simp only [hB, ↓reduceDIte]

end NormalChain

namespace NormalChain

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

namespace FusionSystemOn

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

end FusionSystemOn

end TruthMines.Results.FusionSystemDadeCancellation
