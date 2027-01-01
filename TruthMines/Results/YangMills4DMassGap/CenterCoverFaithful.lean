/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Instances.Matrix

/-! # Faithful finite-dimensional unitary representation of a central quotient

Finite character duality identifies the annihilator of a central subgroup.
Tensor products and conjugates realize generated central characters, and
the actual block sum with the adjoint representation has precisely the
specified kernel. The adjoint kernel and given faithful central-character
family are explicit representation-theoretic inputs.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open scoped BigOperators Matrix Kronecker Classical
open Matrix

variable {Z : Type} [AddCommGroup Z] [Finite Z]

/-- The characters trivial on a finite subgroup separate its quotient. -/
theorem annihilator_iff (Γ : AddSubgroup Z) (a : Z) :
    (∀ χ : AddChar (Z ⧸ Γ) ℂ, χ (QuotientAddGroup.mk' Γ a) = 1) ↔ a ∈ Γ := by
  rw [AddChar.forall_apply_eq_zero]
  exact QuotientAddGroup.eq_zero_iff a

/-- A family separating the finite center generates the full dual. -/
theorem dual_subgroup_eq_top (C : AddSubgroup (AddChar Z ℂ))
    (hsep : ∀ a : Z, (∀ χ ∈ C, χ a = 1) → a = 0) : C = ⊤ := by
  classical
  by_contra hC
  have hn : ∃ χ : AddChar Z ℂ, χ ∉ C := by
    by_contra! h
    exact hC (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨χ,hχ⟩ := hn
  have hq : QuotientAddGroup.mk' C χ ≠ 0 := fun h => hχ ((QuotientAddGroup.eq_zero_iff χ).mp h)
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hq
  let ψ' : AddChar (AddChar Z ℂ) ℂ := ψ.compAddMonoidHom (QuotientAddGroup.mk' C)
  obtain ⟨a,ha⟩ := AddChar.doubleDualEmb_bijective.surjective ψ'
  have h0 : a = 0 := hsep a (fun η hη => by
    have he := congrArg (fun ξ : AddChar (AddChar Z ℂ) ℂ => ξ η) ha
    change η a = ψ (QuotientAddGroup.mk' C η) at he
    rw [show QuotientAddGroup.mk' C η = 0 from (QuotientAddGroup.eq_zero_iff η).mpr hη,
      AddChar.map_zero_eq_one] at he
    exact he)
  apply hψ
  have he := congrArg (fun ξ : AddChar (AddChar Z ℂ) ℂ => ξ χ) ha
  change χ a = ψ (QuotientAddGroup.mk' C χ) at he
  simpa [h0] using he.symm

variable {H : Type} [Group H] [TopologicalSpace H]

/-- A genuine continuous finite-dimensional unitary representation, with a
nonempty coordinate basis. The finite basis is retained, not encoded by a
numerical character. -/
structure FiniteUnitaryRep (H : Type) [Group H] [TopologicalSpace H] where
  I : Type
  [finiteI : Fintype I]
  [decI : DecidableEq I]
  [nonemptyI : Nonempty I]
  ρ : H →* Matrix.unitaryGroup I ℂ
  cont : Continuous ρ

attribute [instance] FiniteUnitaryRep.finiteI FiniteUnitaryRep.decI FiniteUnitaryRep.nonemptyI

def FiniteUnitaryRep.trivial : FiniteUnitaryRep H where
  I := Fin 1
  ρ := 1
  cont := continuous_const

def FiniteUnitaryRep.tensor (R S : FiniteUnitaryRep H) : FiniteUnitaryRep H where
  I := R.I × S.I
  ρ :=
    { toFun := fun g => ⟨(R.ρ g).1 ⊗ₖ (S.ρ g).1, Matrix.kronecker_mem_unitary (R.ρ g).2 (S.ρ g).2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (by simp [Matrix.mul_kronecker_mul]) }
  cont := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun k => ?_
    exact ((continuous_apply k.1).comp ((continuous_apply i.1).comp R.cont.subtype_val)).mul
      ((continuous_apply k.2).comp ((continuous_apply i.2).comp S.cont.subtype_val))

def FiniteUnitaryRep.conjugate (R : FiniteUnitaryRep H) : FiniteUnitaryRep H where
  I := R.I
  ρ :=
    { toFun := fun g => Matrix.UnitaryGroup.map_star (R.ρ g)
      map_one' := Subtype.ext (by
        change ((R.ρ 1).1 : Matrix R.I R.I ℂ).map (starRingEnd ℂ) = 1
        rw [map_one,Submonoid.coe_one,Matrix.map_one] <;> simp)
      map_mul' := fun g h => Subtype.ext (by
        change ((R.ρ (g*h)).1 : Matrix R.I R.I ℂ).map (starRingEnd ℂ) =
          ((R.ρ g).1 : Matrix R.I R.I ℂ).map (starRingEnd ℂ) *
          ((R.ρ h).1 : Matrix R.I R.I ℂ).map (starRingEnd ℂ)
        rw [map_mul,Submonoid.coe_mul,Matrix.map_mul]) }
  cont := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun k => ?_
    exact continuous_star.comp ((continuous_apply k).comp ((continuous_apply i).comp R.cont.subtype_val))

def FiniteUnitaryRep.blockSum (R S : FiniteUnitaryRep H) : FiniteUnitaryRep H where
  I := R.I ⊕ S.I
  ρ :=
    { toFun := fun g => ⟨Matrix.fromBlocks (R.ρ g).1 0 0 (S.ρ g).1,by
        have hR := Matrix.mem_unitaryGroup_iff'.mp (R.ρ g).2
        have hS := Matrix.mem_unitaryGroup_iff'.mp (S.ρ g).2
        rw [Matrix.star_eq_conjTranspose] at hR hS
        rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,
          Matrix.fromBlocks_multiply]
        simp [hR,hS,Matrix.fromBlocks_one]⟩
      map_one' := Subtype.ext (by simp [Matrix.fromBlocks_one])
      map_mul' := fun g h => Subtype.ext (by
        simp [Matrix.fromBlocks_multiply]) }
  cont := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun k => ?_
    rcases i with i|i <;> rcases k with k|k
    · exact (continuous_apply k).comp ((continuous_apply i).comp R.cont.subtype_val)
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply k).comp ((continuous_apply i).comp S.cont.subtype_val)

theorem FiniteUnitaryRep.blockSum_eq_one (R S : FiniteUnitaryRep H) (g : H) :
    (R.blockSum S).ρ g = 1 ↔ R.ρ g = 1 ∧ S.ρ g = 1 := by
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    change Matrix.fromBlocks (R.ρ g).1 0 0 (S.ρ g).1 = (1 : Matrix (R.I ⊕ S.I) (R.I ⊕ S.I) ℂ) at hh
    rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_inj] at hh
    exact ⟨Subtype.ext hh.1,Subtype.ext hh.2.2.2⟩
  · rintro ⟨hR,hS⟩
    apply Subtype.ext
    change Matrix.fromBlocks (R.ρ g).1 0 0 (S.ρ g).1 = 1
    simp [hR,hS,Matrix.fromBlocks_one]

variable (z : Multiplicative Z →* H)

/-- A representation realizes an actual central character by scalar action. -/
def realizes (χ : AddChar Z ℂ) (R : FiniteUnitaryRep H) : Prop :=
  ∀ a, (R.ρ (z (Multiplicative.ofAdd a))).1 = χ a • (1 : Matrix R.I R.I ℂ)

/-- Realizable central characters are closed under multiplication and inverse
via tensor product and conjugation of unitary representations. -/
def realizedCharacters : AddSubgroup (AddChar Z ℂ) where
  carrier := {χ | ∃ R : FiniteUnitaryRep H, realizes z χ R}
  zero_mem' := ⟨FiniteUnitaryRep.trivial,fun a => by
    change (↑(1 : Matrix.unitaryGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) = (1:ℂ) • 1
    simp⟩
  add_mem' := by
    rintro χ ψ ⟨R,hR⟩ ⟨S,hS⟩
    refine ⟨R.tensor S,fun a => ?_⟩
    change (R.ρ (z (Multiplicative.ofAdd a))).1 ⊗ₖ
      (S.ρ (z (Multiplicative.ofAdd a))).1 =
      (χ+ψ) a • (1 : Matrix (R.I × S.I) (R.I × S.I) ℂ)
    rw [hR a,hS a]
    ext i j
    simp [Matrix.one_apply,Prod.ext_iff]
    split_ifs <;> simp_all
  neg_mem' := by
    rintro χ ⟨R,hR⟩
    refine ⟨R.conjugate,fun a => ?_⟩
    change ((R.ρ (z (Multiplicative.ofAdd a))).1).map star =
      (-χ) a • (1 : Matrix R.I R.I ℂ)
    rw [hR a,AddChar.neg_apply',Complex.inv_eq_conj (χ.norm_apply a)]
    ext i j
    by_cases h : i=j <;> simp [h]

theorem realizedCharacters_eq_top
    (hsep : ∀ a : Z, (∀ χ ∈ realizedCharacters z, χ a = 1) → a = 0) :
    realizedCharacters z = ⊤ :=
  dual_subgroup_eq_top _ hsep

omit [Finite Z] in
theorem realizes_eq_one_iff {χ : AddChar Z ℂ} {R : FiniteUnitaryRep H}
    (hR : realizes z χ R) (a : Z) :
    R.ρ (z (Multiplicative.ofAdd a)) = 1 ↔ χ a = 1 := by
  rw [← Subtype.coe_inj, hR a]
  constructor
  · intro h
    let i : R.I := Classical.choice R.nonemptyI
    have hh := congrArg (fun M : Matrix R.I R.I ℂ => M i i) h
    simpa using hh
  · intro h; simp [h]

/-- Exact kernel of the adjoint block plus the annihilator-character
representations. The given adjoint representation has the true center
as its kernel; the input family may be the irreducible summands of any
faithful representation. -/
theorem exists_faithful_central_quotient_rep (Γ : AddSubgroup Z)
    (Ad : FiniteUnitaryRep H)
    (hAd : ∀ g : H, Ad.ρ g = 1 ↔ ∃ a : Z, g = z (Multiplicative.ofAdd a))
    (hsep : ∀ a : Z, (∀ χ ∈ realizedCharacters z, χ a = 1) → a = 0) :
    ∃ R : FiniteUnitaryRep H, ∀ g : H,
      R.ρ g = 1 ↔ ∃ a ∈ Γ, g = z (Multiplicative.ofAdd a) := by
  have ht := realizedCharacters_eq_top z hsep
  let chars := fun χ : AddChar (Z ⧸ Γ) ℂ => χ.compAddMonoidHom (QuotientAddGroup.mk' Γ)
  have hreal (χ : AddChar (Z ⧸ Γ) ℂ) : ∃ R, realizes z (chars χ) R := by
    have hm : chars χ ∈ realizedCharacters z := by rw [ht]; trivial
    exact hm
  let Rχ := fun χ => Classical.choose (hreal χ)
  have hχ χ : realizes z (chars χ) (Rχ χ) := Classical.choose_spec (hreal χ)
  have hsum (s : Finset (AddChar (Z ⧸ Γ) ℂ)) :
      ∃ R : FiniteUnitaryRep H, ∀ g, R.ρ g = 1 ↔ Ad.ρ g = 1 ∧ ∀ χ ∈ s, (Rχ χ).ρ g = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Ad,fun g => by simp⟩
    | @insert χ s hn ih =>
      obtain ⟨R,hR⟩ := ih
      refine ⟨R.blockSum (Rχ χ),fun g => ?_⟩
      rw [FiniteUnitaryRep.blockSum_eq_one,hR]
      simp only [Finset.mem_insert,forall_eq_or_imp]
      tauto
  obtain ⟨R,hR⟩ := hsum Finset.univ
  refine ⟨R,fun g => ?_⟩
  rw [hR,hAd]
  constructor
  · rintro ⟨⟨a,rfl⟩,h⟩
    refine ⟨a,(annihilator_iff Γ a).mp ?_,rfl⟩
    intro χ
    exact (realizes_eq_one_iff z (hχ χ) a).mp (h χ (Finset.mem_univ _))
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,rfl⟩,fun χ _ => (realizes_eq_one_iff z (hχ χ) a).mpr
      ((annihilator_iff Γ a).mpr ha χ)⟩

/-- Reindex into the actual finite matrix group used by the frozen Wilson model. -/
def FiniteUnitaryRep.matrixFin (R : FiniteUnitaryRep H) :
    H →* Matrix.unitaryGroup (Fin (Fintype.card R.I)) ℂ where
  toFun g := ⟨(R.ρ g).1.submatrix (Fintype.equivFin R.I).symm (Fintype.equivFin R.I).symm,
    Matrix.submatrix_equiv_mem_unitary.mpr (R.ρ g).2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [Matrix.submatrix_mul_equiv])

theorem FiniteUnitaryRep.matrixFin_continuous (R : FiniteUnitaryRep H) :
    Continuous R.matrixFin := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun k => ?_
  exact (continuous_apply ((Fintype.equivFin R.I).symm k)).comp
    ((continuous_apply ((Fintype.equivFin R.I).symm i)).comp R.cont.subtype_val)

theorem FiniteUnitaryRep.matrixFin_eq_one (R : FiniteUnitaryRep H) (g : H) :
    R.matrixFin g = 1 ↔ R.ρ g = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    change (R.ρ g).1.submatrix (Fintype.equivFin R.I).symm (Fintype.equivFin R.I).symm = 1 at hh
    have he := congrArg (fun M : Matrix (Fin (Fintype.card R.I)) (Fin (Fintype.card R.I)) ℂ =>
      M.submatrix (Fintype.equivFin R.I) (Fintype.equivFin R.I)) hh
    simpa [Matrix.submatrix_submatrix] using he
  · intro h
    apply Subtype.ext
    change (R.ρ g).1.submatrix (Fintype.equivFin R.I).symm (Fintype.equivFin R.I).symm = 1
    simp [h]

/-- The actual compact central quotient has a faithful continuous
finite-dimensional unitary representation. The kernel hypothesis identifies
the given quotient map with the central subgroup, not merely an abstract
quotient of the dual. -/
theorem exists_faithful_quotient
    [CompactSpace H] {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    (q : H →* G) (hq : Continuous q) (hs : Function.Surjective q)
    (Γ : AddSubgroup Z)
    (hker : ∀ g : H, q g = 1 ↔ ∃ a ∈ Γ, g = z (Multiplicative.ofAdd a))
    (Ad : FiniteUnitaryRep H)
    (hAd : ∀ g : H, Ad.ρ g = 1 ↔ ∃ a : Z, g = z (Multiplicative.ofAdd a))
    (hsep : ∀ a : Z, (∀ χ ∈ realizedCharacters z, χ a = 1) → a = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ ρ : G →* Matrix.unitaryGroup (Fin n) ℂ,
      Continuous ρ ∧ Function.Injective ρ := by
  obtain ⟨R,hR⟩ := exists_faithful_central_quotient_rep z Γ Ad hAd hsep
  have hk : q.ker = R.matrixFin.ker := by
    ext g
    simp only [MonoidHom.mem_ker,FiniteUnitaryRep.matrixFin_eq_one,hR,hker]
  let ρ := q.liftOfSurjective hs ⟨R.matrixFin,hk.le⟩
  have ht (x : H) : ρ (q x) = R.matrixFin x :=
    q.liftOfRightInverse_comp_apply (Function.surjInv hs) (Function.rightInverse_surjInv hs) _ x
  have hcont : Continuous ρ := by
    apply (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr
    rw [show (⇑ρ ∘ q) = R.matrixFin from funext ht]
    exact R.matrixFin_continuous
  refine ⟨Fintype.card R.I,Fintype.card_pos_iff.mpr R.nonemptyI,ρ,hcont,?_⟩
  apply (MonoidHom.ker_eq_bot_iff ρ).mp
  apply bot_unique
  intro g hg
  obtain ⟨x,rfl⟩ := hs g
  change ρ (q x) = 1 at hg
  rw [ht] at hg
  have hm : x ∈ R.matrixFin.ker := hg
  rw [← hk] at hm
  exact hm

/-- The actual faithful family of central-character representations
separates the center, so the generation hypothesis in Proposition 1
follows from joint faithfulness, rather than being separately assumed. -/
theorem realizedCharacters_separate_of_faithful_family {ι : Type*}
    (R : ι → FiniteUnitaryRep H) (χ : ι → AddChar Z ℂ)
    (hχ : ∀ i, realizes z (χ i) (R i)) (hz : Function.Injective z)
    (hfaith : ∀ g : H, (∀ i, (R i).ρ g = 1) → g = 1) :
    ∀ a : Z, (∀ η ∈ realizedCharacters z, η a = 1) → a = 0 := by
  intro a ha
  have H := hfaith (z (Multiplicative.ofAdd a)) (fun i =>
    (realizes_eq_one_iff z (hχ i) a).mpr (ha (χ i) ⟨R i,hχ i⟩))
  have he : z (Multiplicative.ofAdd a) = z (Multiplicative.ofAdd (0:Z)) := by simpa using H
  exact congrArg Multiplicative.toAdd (hz he)

/-- Proposition 1 with the actual input family and the adjoint kernel:
the descended faithful representation has native finite matrix type. -/
theorem exists_faithful_quotient_of_family
    [CompactSpace H] {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    (q : H →* G) (hq : Continuous q) (hs : Function.Surjective q)
    (Γ : AddSubgroup Z)
    (hker : ∀ g : H, q g = 1 ↔ ∃ a ∈ Γ, g = z (Multiplicative.ofAdd a))
    (Ad : FiniteUnitaryRep H)
    (hAd : ∀ g : H, Ad.ρ g = 1 ↔ ∃ a : Z, g = z (Multiplicative.ofAdd a))
    {ι : Type*} (R : ι → FiniteUnitaryRep H) (χ : ι → AddChar Z ℂ)
    (hχ : ∀ i, realizes z (χ i) (R i)) (hz : Function.Injective z)
    (hfaith : ∀ g : H, (∀ i, (R i).ρ g = 1) → g = 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ ρ : G →* Matrix.unitaryGroup (Fin n) ℂ,
      Continuous ρ ∧ Function.Injective ρ :=
  exists_faithful_quotient z q hq hs Γ hker Ad hAd
    (realizedCharacters_separate_of_faithful_family z R χ hχ hz hfaith)

end TruthMines.Results.YangMills4DMassGap.CenterCover
