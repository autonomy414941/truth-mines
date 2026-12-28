module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleTest

/-! Preserve accepted schedule data while the independent binary
seed cursor advances through the complete finite word enumeration. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression

def seedRoles : RadixMachine.Roles Scalar where
  toFun j := ⟨221+j.val,by have := j.isLt; omega⟩
  inj' := by intro i j h; apply Fin.ext; have he := congrArg Fin.val h; change 221+i.val=221+j.val at he; omega

theorem seedRoles_stable (i : Fin 9) : prepStable (seedRoles i) := by
  right; right
  change 220<221+i.val
  omega

theorem ScheduleSource.reframeCursor {d k Q s dv de b B : ℕ} {G : Sparsification.ClauseFamily (Fin d×Bool)}
    {M N : Registers Scalar Buffer} (h : ScheduleSource (k:=k) G Q s dv de b B M)
    (hNb : BoundedLanguage.Bounded B N) (hf : RadixMachine.SamePayload seedRoles seedBuffer M N) :
    ScheduleSource (k:=k) G Q s dv de b B N := by
  refine ⟨⟨hNb,?_,?_,?_,?_,?_,?_,h.widths.vbound,h.widths.ebound,h.widths.vpow,h.widths.epow⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hf.1 _ (by decide)).trans h.widths.variables'
  · exact (hf.1 _ (by decide)).trans h.widths.factors
  · exact (hf.1 _ (by decide)).trans h.widths.vwidth
  · exact (hf.1 _ (by decide)).trans h.widths.ewidth
  · exact (hf.1 _ (by decide)).trans h.widths.firstLength
  · exact (hf.1 _ (by decide)).trans h.widths.length
  · exact (hf.1 _ (by decide)).trans h.one'
  · exact (hf.1 _ (by decide)).trans h.literals
  · exact (hf.1 _ (by decide)).trans h.span
  · exact (hf.1 _ (by decide)).trans h.count
  · exact (hf.1 _ (by decide)).trans h.copies'
  · rw [hf.2 _ (by decide)]; exact h.family'
  · rw [hf.2 _ (by decide)]; exact h.active

theorem ScheduleTables.reframeCursor {d k Q g : ℕ} {hd : 0<d} {hg : 0<g}
    {G : Sparsification.ClauseFamily (Fin d×Bool)} {vs : Fin d→Fin Q→Fin g} {es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g}
    {M N : Registers Scalar Buffer} (h : ScheduleTables hd hg G vs es M)
    (hf : RadixMachine.SamePayload seedRoles seedBuffer M N) : ScheduleTables hd hg G vs es N := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hf.2 _ (by decide)]; exact h.vTable
  · rw [hf.2 _ (by decide)]; exact h.eTable
  · rw [hf.2 _ (by decide)]; exact h.label
  · rw [hf.2 _ (by decide)]; exact h.incidenceCounts
  · rw [hf.2 _ (by decide)]; exact h.rankLength
  · rw [hf.2 _ (by decide)]; exact h.rankValue
  · rw [hf.2 _ (by decide)]; exact h.groupRanks'
  · rw [hf.2 _ (by decide)]; exact h.groupCounts

theorem seedReady_afterTables {M N : Registers Scalar Buffer} {B len : ℕ} {xs : List ℕ}
    (h : RadixMachine.Ready seedRoles seedBuffer seedTotalLen B 2 len len xs M)
    (hN : BoundedLanguage.Bounded B N) (hf : AuxFrame tablesWritten M N) :
    RadixMachine.Ready seedRoles seedBuffer seedTotalLen B 2 len len xs N :=
  ⟨⟨hN,(hf.array _ (by decide)).trans h.data.digits,
    (hf.scalar _ (seedRoles_stable 2)).trans h.data.free,
    (hf.scalar _ (seedRoles_stable 4)).trans h.data.done,
    (hf.scalar _ (seedRoles_stable 5)).trans h.data.radix,
    (hf.scalar _ (seedRoles_stable 6)).trans h.data.one,h.data.valid,h.data.capacity⟩,
    h.length,(hf.scalar _ (by decide)).trans h.length_reg,h.weight⟩

theorem seedReady_afterTest {M N : Registers Scalar Buffer} {B len : ℕ} {xs : List ℕ}
    (h : RadixMachine.Ready seedRoles seedBuffer seedTotalLen B 2 len len xs M)
    (hN : BoundedLanguage.Bounded B N) (hf : TestFrame M N) :
    RadixMachine.Ready seedRoles seedBuffer seedTotalLen B 2 len len xs N :=
  ⟨⟨hN,(congrFun hf.array _).trans h.data.digits,
    (hf.scalar _ (seedRoles_stable 2) (by decide)).trans h.data.free,
    (hf.scalar _ (seedRoles_stable 4) (by decide)).trans h.data.done,
    (hf.scalar _ (seedRoles_stable 5) (by decide)).trans h.data.radix,
    (hf.scalar _ (seedRoles_stable 6) (by decide)).trans h.data.one,h.data.valid,h.data.capacity⟩,
    h.length,(hf.scalar _ (by decide) (by decide)).trans h.length_reg,h.weight⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
