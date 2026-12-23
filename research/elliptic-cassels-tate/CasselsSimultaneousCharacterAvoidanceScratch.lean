import TruthMines.Core.NumberTheory.Arith.CFT.Dual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section

namespace CasselsSimultaneousCharacterAvoidanceScratch

open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open scoped BigOperators Classical

variable {G : Type} [CommGroup G] [Finite G]

private abbrev dual := G →* (↥qbar)ˣ

private def charEval (g : G) : (dual (G := G)) →* (↥qbar)ˣ where
  toFun φ := φ g
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem eval_ker_factoring (g : G) (φ : (charEval g).ker) :
    Subgroup.zpowers g ≤ φ.val.ker := by
  rintro x ⟨n,rfl⟩
  change φ.val (g^n) = 1
  rw [map_zpow,show φ.val g = 1 from φ.prop,one_zpow]

private def evalKerEquiv (g : G) :
    (charEval g).ker ≃ (G ⧸ Subgroup.zpowers g →* (↥qbar)ˣ) where
  toFun φ := QuotientGroup.lift _ φ.val (eval_ker_factoring g φ)
  invFun ψ := ⟨ψ.comp (QuotientGroup.mk' _),by
    change ψ (g : G ⧸ Subgroup.zpowers g) = 1
    rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers g),map_one]⟩
  left_inv φ := Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv ψ := MonoidHom.ext fun u => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ u
    rfl

private theorem card_evalKer_mul (g : G) :
    Nat.card ((charEval g).ker) * orderOf g = Nat.card (dual (G := G)) := by
  rw [Nat.card_congr (evalKerEquiv g),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ Subgroup.zpowers g) qbar,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G qbar,← Nat.card_zpowers g]
  change (Subgroup.zpowers g).index * Nat.card (Subgroup.zpowers g) = Nat.card G
  rw [mul_comm,Subgroup.card_mul_index]

/-- A union bound on the actual group of characters. The archimedean
sign can be forced by including its order-two element as one test;
large-order finite Frobenius tests have arbitrarily small bad mass. -/
theorem exists_character_avoiding (I : Type) [Fintype I] (a : I → G)
    (h : ∑ i, (1 : ℚ) / orderOf (a i) < 1) :
    ∃ ψ : G →* qbar, ∀ i, ψ (a i) ≠ 1 := by
  let X := dual (G := G)
  have hCount : Nat.card X = Nat.card G :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G qbar
  have hXpos : 0 < Nat.card X := hCount.symm ▸ Nat.card_pos
  letI : Finite X := (Nat.card_pos_iff.mp hXpos).2
  letI : Fintype X := Fintype.ofFinite X
  let test (i : I) : Finset X := Finset.univ.filter (fun ψ : X => ψ (a i) = 1)
  have hsize (i : I) : ((test i).card : ℚ) = (Fintype.card X : ℚ) / orderOf (a i) := by
    let e : ((charEval (a i)).ker : Type) ≃ {x : X // x ∈ test i} :=
      Equiv.subtypeEquivRight (fun x => by simp [charEval,test])
    have hcard : Nat.card ((charEval (a i)).ker) = (test i).card := by
      rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
    have hh := card_evalKer_mul (a i)
    rw [hcard,Nat.card_eq_fintype_card] at hh
    exact (eq_div_iff (by exact_mod_cast (orderOf_pos (a i)).ne')).2 (by exact_mod_cast hh)
  have hnotcover : Finset.univ.biUnion test ≠ (Finset.univ : Finset X) := by
    intro he
    have ht : Fintype.card X ≤ ∑ i, (test i).card := by
      have hb := Finset.card_biUnion_le (s := Finset.univ) (t := test)
      rw [he,Finset.card_univ] at hb
      exact hb
    have hLt : (∑ i, ((test i).card : ℚ)) < (Fintype.card X : ℚ) := by
      simp only [hsize]
      calc
        _ = (Fintype.card X : ℚ) * ∑ i, (1 : ℚ) / orderOf (a i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [div_eq_mul_inv]
        _ < _ := by
          have hp : (0:ℚ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
          simpa only [mul_one] using mul_lt_mul_of_pos_left h hp
    exact (not_lt.mpr (by exact_mod_cast ht)) hLt
  have hn : ∃ ψ : X, ψ ∉ Finset.univ.biUnion test := by
    by_contra e
    push Not at e
    exact hnotcover (Finset.eq_univ_of_forall e)
  obtain ⟨ψ,hψ⟩ := hn
  refine ⟨(Units.coeHom _).comp ψ,fun i e => hψ ?_⟩
  exact Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,Finset.mem_filter.2 ⟨Finset.mem_univ _,Units.ext e⟩⟩

#print axioms exists_character_avoiding

end CasselsSimultaneousCharacterAvoidanceScratch
