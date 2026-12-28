module

public import TruthMines.Results.ZetaMultiplicity.AbelianOrders
public import TruthMines.Results.ZetaMultiplicity.EvenDegrees

/-!
# Integer averages for constituent multiplicities and zeta orders

Both sets of integers satisfy the same permutation relations. The
subgroup average formula applies to both, although only one need come
from an actual representation.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G] {m : Subgroup G → ℤ}

structure ClassAverages (m : Subgroup G → ℤ) : Prop where
  respects : RespectsFixed m
  means : ∃ f : G → ℝ, (∀ ⦃x y⦄, IsConj x y → f x = f y) ∧
    ∀ K, classMean f K = (m K : ℝ)

theorem ClassAverages.cosets [TopologicalSpace G] [DiscreteTopology G] (i : Irr ℂ G) :
    ClassAverages (fun H => ((cosetRep H).mult i : ℤ)) where
  respects := by
    intro A B C D a b c d h
    dsimp only
    exact_mod_cast mult_identity A B C D a b c d h i
  means := by
    refine ⟨fun g => (i.rep.character g).re, ?_, ?_⟩
    · intro x y he
      obtain ⟨g,hg⟩ := isConj_iff.mp he
      dsimp only
      rw [← hg,i.rep.character_conj]
    · intro K
      rw [classMean, coset_average, Int.cast_natCast, mul_div_cancel_left₀ _
        (by exact_mod_cast (Nat.card_pos (α := K)).ne')]

theorem ClassAverages.orders {M : Type} [Field M] [NumberField M]
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (s : ℂ) :
    ClassAverages (fun H => multiplicity (subfield ρ H) s) where
  respects := by
    intro A B C D a b c d h
    by_cases hz : 0 < s.re ∧ s.re < 1
    · simpa only [multiplicity, ite_eq_left hz] using order_identity ρ hρ A B C D a b c d h s
    · simp [multiplicity,hz]
  means := by
    obtain ⟨v,hv⟩ := Heilbronn.local_exists ρ hρ s
    refine ⟨fun x => (v x : ℂ).re, ?_, hv.mean⟩
    intro x y h
    dsimp only
    rw [hv.invariant h]

theorem ClassAverages.conjugate (h : ClassAverages m) (g : G) (K : Subgroup G) :
    m (K.map (MulAut.conj g).toMonoidHom) = m K := by
  obtain ⟨f,hf,hm⟩ := h.means
  apply Int.cast_injective (α := ℝ)
  let e := (MulAut.conj g).toMonoidHom
  have he : Function.Injective e := (MulAut.conj g).injective
  rw [← hm, ← hm K, classMean, classMean, Subgroup.card_map_of_injective he,
    ← Equiv.sum_comp (K.equivMapOfInjective e he).toEquiv]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact (hf (isConj_iff.mpr ⟨g, rfl⟩)).symm

namespace Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)} {a : Subgroup SL(2,F) → ℤ}

theorem TwoTori.balance (h : TwoTori H C D) (ha : ClassAverages a) {w : ℤ}
    (hw : (Nat.card (torus F) : ℤ) * w = a ⊥ - a (translations F)) :
    2 * (Nat.card H : ℤ) * a H = (Nat.card H : ℤ) * (a C + a D) -
      2 * (invCount H : ℤ) * Fintype.card F * w := by
  obtain ⟨f,hf,hm⟩ := ha.means
  have h1 : f 1 = (a ⊥ : ℝ) := by
    have := offIdentity_bot f
    rwa [offIdentity, hm, Subgroup.card_bot, Nat.cast_one, div_one, sub_eq_zero, eq_comm] at this
  have he := h.weighted f hf w (by rw [h1,hm]; exact_mod_cast hw)
  rw [hm, hm C, hm D] at he
  exact_mod_cast he

end Split
end TruthMines.ZetaMultiplicity
