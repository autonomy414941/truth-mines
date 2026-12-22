import CasselsFiniteTateCharacterScratch
import CasselsCyclicCarrySurjectivityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteCharacterBrauerScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Transcendence
open CasselsFiniteTateCharacterScratch CasselsBrauerBocksteinScratch
open CasselsCyclicCarryScratch CasselsCyclicCarryNormKernelScratch CasselsCyclicCarrySurjectivityScratch
open scoped BigOperators

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem finite_root_pow (χ : G →* qbarˣ) (s : G) : (χ s).val ^ Nat.card G = 1 := by
  have h : (χ s) ^ Nat.card G = 1 := by rw [← map_pow,pow_card_eq_one',map_one]
  exact (map_pow (Units.coeHom qbar) (χ s) (Nat.card G)).symm.trans
    (congrArg (fun x : qbarˣ => x.val) h)

variable [NeZero (Nat.card G)]

/-- Positive rational coordinate of a character on a genuine finite
Galois group; the denominator is automatically the group order. -/
abbrev finiteRationalCharacter (χ : G →* qbarˣ) :=
  rationalCharacter (Nat.card G) χ (finite_root_pow χ)

private abbrev q (χ : G →* qbarˣ) := rootExponent (Nat.card G) χ (finite_root_pow χ)

variable (A : Rep ℤ G) (χ : G →* qbarˣ) (hf : Function.Injective χ)

include hf in
/-- Every degree-two class for a faithful cyclic character comes from
a fixed scalar via the genuine Bockstein and scalar coefficient map. -/
theorem finite_characterBrauer_surjective (x : H2 A) :
    ∃ a : A, ∃ ha : ∀ s, A.ρ s a = a,
      x = (characterBrauer G A a ha (finiteRationalCharacter χ)).toAdd := by
  have he : Function.Bijective (q χ) := rootExponent_of_finite_order χ (finite_root_pow χ) hf
  obtain ⟨g,hg⟩ := he.2 (Multiplicative.ofAdd 1)
  obtain ⟨a,ha,heq⟩ := exists_carry_representative A (q χ) g hg (pow_card_eq_one' (x := g)) he.1 x
  exact ⟨a,ha,heq.trans (characterBrauer_eq_carry A (q χ) a ha).symm⟩

include hf in
/-- The norm criterion for the same actual cohomology classes, on any
coefficient representation endowed with the given finite group action. -/
theorem finite_characterBrauer_zero_iff_norm [Fintype G] (a : A) (ha : ∀ s, A.ρ s a = a) :
    (characterBrauer G A a ha (finiteRationalCharacter χ)).toAdd = 0 ↔
      ∃ b : A, (∑ s : G, A.ρ s b) = a := by
  have he : Function.Bijective (q χ) := rootExponent_of_finite_order χ (finite_root_pow χ) hf
  obtain ⟨g,hg⟩ := he.2 (Multiplicative.ofAdd 1)
  let U := Nat.card G
  let f (j : Fin U) := g^j.val
  have hpow (j : Fin U) : (q χ (f j)).toAdd = (j.val : ZMod U) := by
    rw [show f j = g^j.val from rfl,map_pow,hg]
    change j.val • (1 : ZMod U) = _
    simp
  have hf₂ : Function.Bijective f := by
    constructor
    · intro i j h
      apply Fin.ext
      have hb := congrArg (fun s => (q χ s).toAdd.val) h
      change ((q χ (f i)).toAdd).val = ((q χ (f j)).toAdd).val at hb
      rwa [hpow,hpow,ZMod.val_natCast_of_lt i.prop,ZMod.val_natCast_of_lt j.prop] at hb
    · intro s
      let i : Fin U := ⟨(q χ s).toAdd.val,ZMod.val_lt _⟩
      refine ⟨i,he.1 (Multiplicative.toAdd.injective ?_)⟩
      exact (hpow i).trans (ZMod.natCast_zmod_val _)
  let E := Equiv.ofBijective f hf₂
  have hsum (b : A) : (∑ j ∈ Finset.range U, A.ρ (g^j) b) = ∑ s : G, A.ρ s b := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv E _ _ (fun _ => rfl)
  have hC := characterBrauer_eq_carry A (q χ) a ha
  change (characterBrauer G A a ha (finiteRationalCharacter χ)).toAdd = _ at hC
  rw [hC]
  have h := carry_class_zero_iff_norm A (q χ) g hg a ha (pow_card_eq_one' (x := g)) he.1
  refine ⟨fun hz => ?_,fun hn => h.2 ?_⟩
  · obtain ⟨b,hb⟩ := h.1 hz
    exact ⟨b,(hsum b).symm.trans hb⟩
  · obtain ⟨b,hb⟩ := hn
    exact ⟨b,(hsum b).trans hb⟩

#print axioms finite_characterBrauer_surjective
#print axioms finite_characterBrauer_zero_iff_norm

end CasselsFiniteCharacterBrauerScratch
