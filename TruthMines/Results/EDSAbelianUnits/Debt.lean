module

public import TruthMines.Results.EDSAbelianUnits.Questions
public import TruthMines.Results.EDSStrongLogLinear.Instance

/-! The stable-congruence induction with a strict direct charge. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits

open TruthMines.Core.Automata
open TruthMines.EDS
open TruthMines.EDS.GreenQuotient
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer
open TruthMines.Results.EDSStrongLogLinear
open TruthMines.Results.EDSStrongLogLinear.Quotients
open TruthMines.Results.EDSStrongLogLinear.Differences
open TruthMines.Results.EDSStrongLogLinear.Charts
open TruthMines.Results.EDSStrongLogLinear.SimpleHead

universe u v

def DirectCharge (α : Type v) : Prop :=
  ∀ (Q V : Type u) [Fintype Q] [DecidableEq Q]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V]
    (M : Automaton Q α) (E : Setoid Q) (hE : Stable (R := E) M)
    (π : differenceSpace E.r →ₗ[ℚ] V)
    (Δ : transitionMonoid M →* Module.End ℚ V) (D : IrreducibleBlockData.{0,u,u,u} Δ)
    [Fintype (Quotient (codeEq E π))] [Fintype (Quotient (cloudEq E π D))],
    TruthMines.Results.EDSStrongLogLinear.Instance.Compatible (Δ := Δ) M hE π → Function.Surjective π →
    HasAbelianTransitiveUnits M → M.IsSynchronizing →
    ∀ x : Q, ∃ w, w.length ≤
      2 * (Fintype.card (Quotient (codeEq E π)) - Fintype.card (Quotient (cloudEq E π D))) - 1 ∧
      CollapsesTo M (cloudEq E π D) (codeEq E π) x w

theorem collapse_by_debt (α : Type v) (hD : DirectCharge.{u,v} α) (b : ℕ) :
    ∀ (Q : Type u) [Fintype Q] [DecidableEq Q] (M : Automaton Q α)
      (E : Setoid Q) [Fintype (Quotient E)],
      Fintype.card Q - Fintype.card (Quotient E) = b →
      IdempotentClosureDS (transitionMonoid M) →
      HasAbelianTransitiveUnits M → M.IsSynchronizing → Stable (R := E) M →
      ∀ x : Q, ∃ w, w.length ≤ 2*b-1 ∧ CollapsesTo M E ⊥ x w := by
  classical
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro Q _ _ M E _ hdebt he hU hr hE x
    by_cases h0 : b = 0
    · exact ⟨[],by simp,zero_debt_collapses M (by omega) x⟩
    · have hpair : ∃ p q : Q, E.r p q ∧ p ≠ q := by
        by_contra! h
        have hN := Fintype.card_le_of_injective (Quotient.mk E)
          (fun p q hq => h p q (Quotient.exact hq))
        omega
      obtain ⟨p,q,hpq,hneq⟩ := hpair
      let : Nontrivial (differenceSpace E.r) := nontrivial_differenceSpace hpq hneq
      let S := ↥(transitionMonoid M)
      let : Finite S := Finite.of_injective (β := Q → Q) (fun t : S => t.val) Subtype.val_injective
      let B := differenceAction E (Instance.transform M) (Instance.stable_transform M hE)
      obtain ⟨U,hU',hNt,hI⟩ := exists_simple_head B
      let : Nontrivial (↥(differenceSpace E.r) ⧸ U) := hNt
      let Δ := onQuotient B U hU'
      let π := U.mkQ
      let D := irreducible_block_data Δ hI he
      have hπ : Instance.Compatible (Δ := Δ) M hE π := fun _ _ => rfl
      have hπsur : Function.Surjective π := U.mkQ_surjective
      let R := codeEq E π
      let H := cloudEq E π D
      let : Fintype (Quotient R) := Fintype.ofFinite _
      let : Fintype (Quotient H) := Fintype.ofFinite _
      let : DecidableEq (Quotient H) := Classical.decEq _
      have hRH : Finer R H := by
        intro x y h
        exact code_finer_cloud E π D h
      have hHE : Finer H E := by
        intro x y h
        exact cloud_finer E π D h
      have hH : Stable (R := H) M := Instance.stable_cloud M hE π D hπ
      let : Fintype (Quotient (descended hHE)) := Fintype.ofFinite _
      have h₁ := project_card_le hHE
      obtain ⟨r,s,hHrs,hRrs⟩ := nontrivial_cloud_edge E π (Instance.transform M)
        (Instance.stable_transform M hE) D hπ hπsur
      have h₂ := project_card_lt hRH hRrs hHrs
      have h₃ : Fintype.card (Quotient R) ≤ Fintype.card Q :=
        Fintype.card_le_of_surjective (Quotient.mk R) Quotient.exists_rep
      let d := Fintype.card (Quotient H) - Fintype.card (Quotient (descended hHE))
      have hd : d < b := by
        dsimp only [d]
        rw [descended_card]
        omega
      obtain ⟨u,hu,hu'⟩ := ih d hd (Quotient H) (quotient M hH) (descended hHE)
        rfl (eds_quotient M hH he) (hU.quotient hH)
        (sync_quotient M hH hr) (descended_stable M hHE hH hE) (Quotient.mk H x)
      dsimp only [d] at hu
      rw [descended_card] at hu
      obtain ⟨v,hv,hv'⟩ := hD Q _ M E hE π Δ D hπ hπsur hU hr (M.eval x u)
      have hdR : Fintype.card Q - Fintype.card (Quotient R) < b := by omega
      obtain ⟨w,hw,hw'⟩ := ih _ hdR Q M R rfl he hU hr (Instance.stable_code M hE π hπ)
        (M.eval (M.eval x u) v)
      refine ⟨(u ++ v) ++ w,?_,collapse_three M (collapse_lift M hHE hH hu') hv' hw'⟩
      change v.length ≤ 2*(Fintype.card (Quotient R) - Fintype.card (Quotient H))-1 at hv
      simp only [List.length_append]
      omega

theorem reset_bound_of_direct (hD : ∀ α : Type v, DirectCharge.{u,v} α) :
    AbelianUnitsEDSResetBound.{u,v} := by
  classical
  intro Q α _ _ _ _ M he hU hr
  let n := Fintype.card Q
  let E : Setoid Q := ⊤
  let : Fintype (Quotient E) := Fintype.ofFinite _
  obtain ⟨x⟩ := ‹Nonempty Q›
  let : Subsingleton (Quotient E) := ⟨fun p q =>
    Quotient.inductionOn₂ p q (fun _ _ => Quotient.sound trivial)⟩
  let : Unique (Quotient E) := uniqueOfSubsingleton (Quotient.mk E x)
  have hc : Fintype.card (Quotient E) = 1 := Fintype.card_unique
  have hstab : Stable (R := E) M := fun _ _ _ _ => trivial
  obtain ⟨w,hw,hkill⟩ := collapse_by_debt α (hD α) (n - Fintype.card (Quotient E)) Q M E
    rfl (toBlockEDS he) hU hr hstab x
  rw [hc] at hw
  have hReset : M.IsResetWord w := ⟨M.eval x w, fun y => (hkill y trivial).symm⟩
  exact (M.resetThreshold_le_of_isResetWord hReset).trans (by omega)

end TruthMines.Results.EDSAbelianUnits
