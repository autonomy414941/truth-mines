/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.CompletionEllipticNorm

/-!
# Prime-degree compositum decomposition groups

The actual decomposition group of a compositum of a prime-degree cyclic
extension is trivial or restricts isomorphically to the full cyclic
group. The completion coefficient action respects that restriction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Module
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open MulAction
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimeDecomposition
variable {F E T M : Type*} [Field F] [Field E] [Field T] [Field M]
  [NumberField F] [NumberField E] [NumberField T] [NumberField M]
  [Algebra F E] [Algebra F T] [Algebra F M] [Algebra E M] [Algebra T M]
  [IsScalarTower F E M] [IsScalarTower F T M]
  [IsGalois F E] [IsGalois T M]

omit [NumberField T] [IsGalois T M] in
/-- A decomposition subgroup of a compositum above a prime-degree cyclic
extension is either trivial or restricts isomorphically to the full
cyclic group. The lifted generator fixes the place in the other field. -/
theorem prime_decomposition (hgen : Algebra.adjoin T (Set.range (algebraMap E M)) = ⊤)
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (hp : (Module.finrank F E).Prime) (W : Place M) :
    Nat.card (stabilizer Gal(M/T) W) = 1 ∨
      ∃ τ : stabilizer Gal(M/T) W,
        TensorCompositum.restrictAut (F:=F) (E:=E) τ.val = σ ∧
        Subgroup.zpowers τ = ⊤ ∧ orderOf τ = orderOf σ ∧
        (W.comap (algebraMap E M)).comap σ.toRingHom = W.comap (algebraMap E M) := by
  classical
  let D := stabilizer Gal(M/T) W
  let r := (TensorCompositum.restrictAut (F:=F) (E:=E)).comp D.subtype
  have hri : Function.Injective r := (TensorCompositum.restrictAut_injective (F:=F) (E:=E) hgen).comp Subtype.coe_injective
  have hc : Nat.card r.range = Nat.card D := (Nat.card_congr (Equiv.ofInjective r hri)).symm
  have hdvd : Nat.card r.range ∣ Module.finrank F E := by
    rw [← IsGalois.card_aut_eq_finrank F E]
    exact r.range.card_subgroup_dvd_card
  rcases (Nat.dvd_prime hp).mp hdvd with h₁|h₂
  · exact Or.inl (hc.symm.trans h₁)
  have htop : r.range = ⊤ := Subgroup.eq_top_of_card_eq r.range
    (h₂.trans (IsGalois.card_aut_eq_finrank F E).symm)
  have hr : Function.Surjective r := MonoidHom.range_eq_top.mp htop
  obtain ⟨τ,hτ⟩ := hr σ
  refine Or.inr ⟨τ,hτ,?_,?_,?_⟩
  · apply top_unique
    intro t _
    have ht : r t ∈ Subgroup.zpowers σ := by rw [hσ]; trivial
    obtain ⟨j,hj⟩ := ht
    exact ⟨j,hri (by rw [map_zpow,hτ]; exact hj)⟩
  · rw [← hτ]
    exact (orderOf_injective r hri τ).symm
  · have hcomm : (algebraMap E M).comp σ.toRingHom =
      τ.val.toRingHom.comp (algebraMap E M) := by
      apply RingHom.ext
      intro a
      change algebraMap E M (σ a) = τ.val (algebraMap E M a)
      rw [← hτ]
      exact AlgEquiv.restrictNormal_commutes _ E _
    rw [← Place.comap_comp,hcomm,Place.comap_comp]
    have he : W.comap τ.val.toRingHom = W := Place.stabilizer_comap τ
    rw [he]

omit [NumberField F] [NumberField T] [IsGalois T M] in
/-- Compatibility of the two actual completion coefficient actions for a
lifted automorphism, using the native place maps. -/
theorem completion_restrict_naturality
    (σ : Gal(E/F)) (W : Place M) (τ : stabilizer Gal(M/T) W)
    (hτ : TensorCompositum.restrictAut (F:=F) (E:=E) τ.val = σ)
    (hσw : (W.comap (algebraMap E M)).comap σ.toRingHom = W.comap (algebraMap E M)) :
    let w := W.comap (algebraMap E M)
    (Place.map τ.val.toRingHom (Place.stabilizer_comap τ)).comp (Place.map (algebraMap E M) (rfl : W.comap (algebraMap E M) = w)) =
      (Place.map (algebraMap E M) (rfl : W.comap (algebraMap E M) = w)).comp (Place.map σ.toRingHom hσw) := by
  dsimp only
  have hcomm : (algebraMap E M).comp σ.toRingHom =
      τ.val.toRingHom.comp (algebraMap E M) := by
    apply RingHom.ext
    intro a
    change algebraMap E M (σ a) = τ.val (algebraMap E M a)
    rw [← hτ]
    exact AlgEquiv.restrictNormal_commutes _ E _
  rw [← Place.map_comp (algebraMap E M) τ.val.toRingHom rfl
    (Place.stabilizer_comap τ),
    ← Place.map_comp σ.toRingHom (algebraMap E M) hσw rfl]
  congr 1
  exact hcomm.symm

/-- If the actual decomposition subgroup is trivial, the local scalar
norm map at that place is onto. -/
theorem norm_surjective_trivial_decomposition {v : Place T} {W : Place M}
    (h : W.comap (algebraMap T M) = v)
    (hc : Nat.card (stabilizer Gal(M/T) W) = 1) :
    Function.Surjective (Place.normMap h) := by
  let := Place.mapAlgebra (algebraMap T M) h
  have hfin := Place.mapAlgebra_finite (algebraMap T M) h
  have hd : Module.finrank v.Completion W.Completion = 1 := by
    rw [Place.finrank_eq h,← Place.card_stabilizer, hc]
  let e : v.Completion ≃ₐ[v.Completion] W.Completion :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  intro x
  refine ⟨Units.map e.toMonoidHom x,Units.ext ?_⟩
  change Algebra.norm v.Completion (e x.val) = x.val
  rw [← Algebra.norm_eq_of_algEquiv e.symm (e x.val), e.symm_apply_apply,Algebra.norm_self]
  rfl
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimeDecomposition
