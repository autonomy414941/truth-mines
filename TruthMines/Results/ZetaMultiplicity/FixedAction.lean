module

public import TruthMines.Results.ZetaMultiplicity.Statement
public import TruthMines.Results.ZetaMultiplicity.Transport
public import TruthMines.Results.ZetaMultiplicity.FixedFields
import all TruthMines.Results.ZetaMultiplicity.FixedFields
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation

/-!
# Permutation identities for fixed fields of a given action

Realize all the subfields of one extension simultaneously inside the
complex numbers. This lets us transport permutation-character identities
directly to the zeta orders of the original fixed fields.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Artin NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {M G : Type} [Field M] [NumberField M] [Group G]
  (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ in
theorem subfield_degree (H : Subgroup G) :
    Nat.card H * Module.finrank ℚ (subfield ρ H) = Module.finrank ℚ M := by
  rw [mul_comm, ← Subgroup.card_map_of_injective (K := H) hρ,
    ← IntermediateField.finrank_fixedField_eq_card, Module.finrank_mul_finrank]

variable [Finite G]

include hρ in
private theorem simultaneous :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (π : GK K →* G),
      Function.Surjective π ∧ ∀ H : Subgroup G,
        ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E),
          K ≤ E ∧ GKrel K E = H.comap π ∧ zetaOrder E = zetaOrder (subfield ρ H) := by
  obtain ⟨K, L, iK, iL, π, e, hπ, hk, a, ha⟩ := field_quotient ρ hρ
  refine ⟨K, iK, π, hπ, fun H => ?_⟩
  obtain ⟨E, iE, eE, hE, hdeg⟩ := fixed_field e π hπ hk.symm H
  have he : E ≤ L := by
    apply (GKrel_le_iff e).mp
    rw [hE, ← hk]
    exact Subgroup.comap_mono (show (⊥ : Subgroup G) ≤ H from bot_le)
  let f := a.toRatAlgEquiv.toAlgHom.comp (IntermediateField.inclusion he)
  have hf (x : E) : f x ∈ subfield ρ H := by
    rw [subfield, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨σ, rfl⟩ := hπ g
    apply (ha σ (IntermediateField.inclusion he x)).mp
    have hm : σ ∈ GKrel K E := by rw [hE]; exact hg
    exact (mem_GK E).mp (mem_GKrel.mp hm) _ x.property
  let p : E →ₐ[ℚ] subfield ρ H := f.codRestrict (subfield ρ H).toSubalgebra hf
  have hd : Module.finrank ℚ E = Module.finrank ℚ (subfield ρ H) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥H))
    rw [hdeg, subfield_degree ρ hρ]
    exact a.toRatAlgEquiv.toLinearEquiv.finrank_eq
  have hs : Function.Surjective p :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := p.toLinearMap)).mp p.injective
  exact ⟨E, iE, eE, hE, zetaOrder_congr (AlgEquiv.ofBijective p ⟨p.injective, hs⟩).toRingEquiv⟩

include hρ in
theorem order_identity (H₁ H₂ H₃ H₄ : Subgroup G) (a b c d : ℕ)
    (h : ∀ g, a * fixed g H₁ + b * fixed g H₂ = c * fixed g H₃ + d * fixed g H₄) (s : ℂ) :
    (a : ℤ) * zetaOrder (subfield ρ H₁) s + b * zetaOrder (subfield ρ H₂) s =
    (c : ℤ) * zetaOrder (subfield ρ H₃) s + d * zetaOrder (subfield ρ H₄) s := by
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  let := Artin.Euler.theory
  obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
  obtain ⟨A, iA, eA, hA, zA⟩ := he H₁
  obtain ⟨B, iB, eB, hB, zB⟩ := he H₂
  obtain ⟨C, iC, eC, hC, zC⟩ := he H₃
  obtain ⟨D, iD, eD, hD, zD⟩ := he H₄
  have hc : (((permutation K A).copies a).prod ((permutation K B).copies b)).character =
      (((permutation K C).copies c).prod ((permutation K D).copies d)).character := by
    simp only [character_prod, character_copies]
    funext g
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, perm_val π hπ hA, perm_val π hπ hB,
      perm_val π hπ hC, perm_val π hπ hD]
    exact_mod_cast h (π g)
  have ha := isAdditive_ordL (K := K) ∅ s
  have hh := ha.congr hc
  simp only [ha.prod, ha.copies, permutation, order_perm eA, order_perm eB, order_perm eC,
    order_perm eD, nsmul_eq_mul, zA, zB, zC, zD] at hh
  exact hh

end TruthMines.ZetaMultiplicity
