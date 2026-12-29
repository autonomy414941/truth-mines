module

public import TruthMines.Results.ZetaMultiplicity.HeilbronnBound
public import TruthMines.Results.ZetaMultiplicity.FixedAction
import all TruthMines.Results.ZetaMultiplicity.FixedAction
public import TruthMines.Results.ZetaMultiplicity.Orders
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation

/-!
# Aramata–Brauer for the orders of Dedekind zeta functions

For any finite group of automorphisms, the order at a nontrivial
zero of the zeta function of the fixed field cannot exceed that in
the original field. We average the Heilbronn character and use the
bound coming from its cyclic restrictions.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace TruthMines.ZetaMultiplicity

namespace Heilbronn

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

section
variable [(GKrel K L).Normal] [Fintype (GK K ⧸ GKrel K L)]

omit [NumberField K] in
theorem trivial_average {A : Artin qbar (GK K)} (h : GKrel K L ≤ A.ρ.ker) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * (triv qbar (GK K)).pair A =
    ∑ y : GK K ⧸ GKrel K L, A.character y.out := by
  have hk : GKrel K L ≤ (triv qbar (GK K)).ρ.ker := fun _ _ => rfl
  rw [← pair_quotient _ _ (GKrel K L) hk h, pair_eq_sum, mul_inv_cancel_left₀]
  · apply Finset.sum_congr rfl
    intro y _
    have he := y.out_eq
    conv_lhs => rw [← he]
    rw [← QuotientGroup.mk_inv, character_quotient, character_quotient, character_triv,
      Pi.one_apply, mul_one]
  · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem theta_average (s : ℂ) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * (zetaOrder K s : qbar) =
      ∑ y : GK K ⧸ GKrel K L, theta K L s y.out := by
  have ht : (triv qbar (GK K)).ordL ∅ s = zetaOrder K s := by
    rw [← ord_one K]
    apply (isAdditive_ordL ∅ s).congr
    rw [character_triv, Char.toArtin_character]
    rfl
  have hk : GKrel K L ≤ (triv qbar (GK K)).ρ.ker := fun _ _ => rfl
  rw [← ht, (isAdditive_ordL ∅ s).decomp _ _ (contains hk), Int.cast_sum, Finset.mul_sum]
  unfold theta
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mult, pair_comm, ← mul_assoc,
    trivial_average ((mem_spectrum _).mp hi), ← Irr.character_rep, mul_comm, Finset.mul_sum]

end

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem aramata {G : Type} [Group G] [Finite G] (e : K ≤ L)
    (π : GK K →* G) (hπ : Function.Surjective π) (hk : GKrel K L = π.ker)
    {s : ℂ} (hs : s ≠ 1) : zetaOrder K s ≤ zetaOrder L s := by
  let := normal π hk
  let := Fintype.ofFinite (GK K ⧸ GKrel K L)
  let n := Nat.card (GK K ⧸ GKrel K L)
  have he := theta_average (K := K) (L := L) s
  rw [← Int.cast_natCast, ← Int.cast_mul] at he
  have hh : ‖((↑n * zetaOrder K s : ℤ) : qbar)‖ ≤ (n : ℝ) * (zetaOrder L s : ℝ) := by
    rw [he]
    apply le_trans (norm_sum_le _ _)
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun y : GK K ⧸ GKrel K L => fun _ => bound e π hπ hk hs y.out)
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, n, Nat.card_eq_fintype_card] using h
  rw [norm_integer] at hh
  have hl := le_trans (le_abs_self _) hh
  have hn : 0 < (n : ℤ) := by exact_mod_cast Nat.card_pos (α := GK K ⧸ GKrel K L)
  exact le_of_mul_le_mul_left (by exact_mod_cast hl) hn

end Heilbronn

theorem fixed_le_top {M G : Type} [Field M] [NumberField M] [Group G] [Finite G]
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (H : Subgroup G) (s : ℂ) :
    multiplicity (subfield ρ H) s ≤ multiplicity (subfield ρ ⊥) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
    obtain ⟨E, iE, eE, hE, zE⟩ := he H
    obtain ⟨L, iL, eL, hL, zL⟩ := he ⊥
    have e : E ≤ L := by
      apply (GKrel_le_iff eL).mp
      rw [hL, hE]
      exact Subgroup.comap_mono bot_le
    obtain ⟨f, hf, hk⟩ := Heilbronn.quotient_ker π hπ (L := L) hL eE hE
    simp only [multiplicity, ite_eq_left hs, ← zE, ← zL]
    exact Heilbronn.aramata e f hf hk (fun he => by simpa [he] using hs.2)
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity
