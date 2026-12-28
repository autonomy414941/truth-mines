module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafClause

/-! Exact factor membership and fixed-schedule group selection.
The product over the physical code range equals the product over
the original clause family. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped BigOperators Polynomial Classical

def factorRem : Scalar := 46
def groupSelected : Scalar := 47

def activeGroupFactor {d k Q g b R : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    (c : Fin ((clauseBase (2*d))^k)) : Prop :=
  c.val∈familyCodes k (indexedFamily C.G) ∧ C.es c G.t=G.a

instance {d k Q g b R : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    (c : Fin ((clauseBase (2*d))^k)) : Decidable (activeGroupFactor G c) := by
  unfold activeGroupFactor
  infer_instance

noncomputable def groupFactor {d k Q g b R : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    (p : ℕ) (c : Fin ((clauseBase (2*d))^k)) : Polynomial (ZMod p) :=
  if h : c.val∈familyCodes k (indexedFamily C.G) then
    if C.es c G.t=G.a then
      scaledClauseFactor (familyIncidences C.G) ((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p)
        (G.shift p) ((factorSlotEquiv C.G C.hw).symm ⟨c,h⟩)
    else 1
  else 1

theorem groupFactor_active {d k Q g b R p : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    (c : Fin ((clauseBase (2*d))^k)) (h : activeGroupFactor G c) :
    groupFactor G p c=scaledClauseFactor (familyIncidences C.G) ((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p)
      (G.shift p) ((factorSlotEquiv C.G C.hw).symm ⟨c,h.1⟩) := by
  unfold groupFactor
  rw [dite_eq_left h.1,ite_eq_left h.2]

theorem groupFactor_inactive {d k Q g b R p : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    (c : Fin ((clauseBase (2*d))^k)) (h : ¬activeGroupFactor G c) : groupFactor G p c=1 := by
  unfold groupFactor
  by_cases ha : c.val∈familyCodes k (indexedFamily C.G)
  · rw [dite_eq_left ha,ite_eq_right (fun he => h ⟨ha,he⟩)]
  · exact dite_eq_right ha

theorem groupFactor_prod {d k Q g b R p : ℕ} {C : Context d k Q g b} (G : GroupContext C R) :
    (∏ c,groupFactor G p c)=ringGroupProduct (S:=ZMod p) (familyIncidences C.G) C.L R G.t G.U G.a G.x G.y := by
  let f (c : ClauseIndex C.G) : Polynomial (ZMod p) :=
    if C.es (factorCode C.G C.hw c) G.t=G.a then
      scaledClauseFactor (familyIncidences C.G) ((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p) (G.shift p) c
    else 1
  have hf : ∀ c,f c=groupFactor G p (factorCode C.G C.hw c) := by
    intro c
    have ha : (factorCode C.G C.hw c).val∈familyCodes k (indexedFamily C.G) := (factorSlot C.G C.hw c).prop
    unfold groupFactor f
    rw [dite_eq_left ha]
    have he : (factorSlotEquiv C.G C.hw).symm ⟨factorCode C.G C.hw c,ha⟩=c :=
      (factorSlotEquiv C.G C.hw).symm_apply_apply c
    rw [he]
  have he := factorProd C.G C.hw f (groupFactor G p) hf
  have hs : (∏ c,if c.val∈familyCodes k (indexedFamily C.G) then groupFactor G p c else 1)=
      ∏ c,groupFactor G p c := by
    apply prod_congr rfl
    intro c _
    by_cases ha : c.val∈familyCodes k (indexedFamily C.G)
    · simp [ha]
    · rw [ite_eq_right ha,groupFactor_inactive G c (fun h => ha h.1)]
  rw [hs] at he
  rw [←he]
  unfold ringGroupProduct
  rw [prod_filter]
  rfl

def groupColorAddr (t : ℕ) : Expr Scalar Buffer :=
  .binary .add (.binary .mul (.constant t) (.reg factorCount)) (.reg clause)

def groupFactorGuard (t : ℕ) : Expr Scalar Buffer :=
  .binary .mul (.lookup family (.reg clause)) (.binary .eq (.lookup factorColors (groupColorAddr t)) (.reg group))

theorem groupFactorGuard_eval {d k Q g b R p J B : ℕ} {C : Context d k Q g b} {G : GroupContext C R}
    {M : Registers Scalar Buffer} (h : InputData C G p J B M)
    (hf : FamilyBits k (indexedFamily C.G) (M.array family))
    (c : Fin ((clauseBase (2*d))^k)) (hc : M.scalar clause=c.val) :
    (groupFactorGuard G.t.val).Good B M ∧ (groupFactorGuard G.t.val).eval M=(decide (activeGroupFactor G c)).toNat := by
  have hFam : ArraySpec (fun c : Fin ((clauseBase (2*d))^k) => if c.val∈familyCodes k (indexedFamily C.G) then 1 else 0)
      (M.array family) := ⟨hf.length,fun c => hf.value c.val (by rw [hf.length]; exact c.isLt)⟩
  obtain ⟨hFG,hFV⟩ := lookup_index M B family clause h.bounded hFam c hc
  have hTab : ArraySpec (tableAt (show 0<(clauseBase (2*d))^k by unfold clauseBase; positivity) C.es) (M.array factorColors) := by
    simpa [LiteralPolynomialMachine.referenceState,LiteralPolynomialMachine.prepared,literalRoles,
      shiftRoles,shiftCoeffRoles,localRoles] using h.reference.addresses.eTable
  have hLen := h.bounded.length factorColors
  rw [hTab.length] at hLen
  have hT := (tableIndex G.t c).isLt
  have hAddr : (groupColorAddr G.t.val).eval M=(tableIndex G.t c).val := by
    simp [groupColorAddr,tableIndex,Expr.eval,Op.eval,h.factors,hc]
  have hMul : G.t.val*((clauseBase (2*d))^k)≤B :=
    (Nat.mul_le_mul_right _ G.t.isLt.le).trans hLen
  have hAG : (groupColorAddr G.t.val).Good B M := by
    refine ⟨⟨G.t.isLt.le.trans h.boundQ,h.bounded.scalar _,?_⟩,h.bounded.scalar _,?_⟩
    · simpa [Expr.eval,Op.eval,h.factors] using hMul
    · change (groupColorAddr G.t.val).eval M≤B
      rw [hAddr]; exact hT.le.trans hLen
  have hCG : (Expr.lookup factorColors (groupColorAddr G.t.val)).Good B M := by
    refine ⟨hAG,by rw [hAddr,hTab.length]; exact hT,?_⟩
    change (M.array factorColors)[(groupColorAddr G.t.val).eval M]?.getD 0≤B
    rw [hAddr,hTab.value,tableAt_index]
    exact (C.es c G.t).isLt.le.trans h.boundG
  have hCV : (Expr.lookup factorColors (groupColorAddr G.t.val)).eval M=(C.es c G.t).val := by
    change (M.array factorColors)[(groupColorAddr G.t.val).eval M]?.getD 0=_
    rw [hAddr,hTab.value,tableAt_index]
  have hOne : 1≤B := h.one' ▸ h.bounded.scalar one
  have hEq := eq_good (.lookup factorColors (groupColorAddr G.t.val)) (.reg group) M B hCG (h.bounded.scalar _) hOne
  have hEqV : (Expr.binary .eq (.lookup factorColors (groupColorAddr G.t.val)) (.reg group)).eval M =
      (decide (C.es c G.t=G.a)).toNat := by
    change (if (Expr.lookup factorColors (groupColorAddr G.t.val)).eval M=M.scalar group then 1 else 0)=_
    rw [hCV,h.group']
    by_cases he : C.es c G.t=G.a
    · simp [he]
    · have hn : (C.es c G.t).val≠G.a.val := fun h' => he (Fin.ext h')
      simp [he,hn]
  have hVal : (groupFactorGuard G.t.val).eval M=(decide (activeGroupFactor G c)).toNat := by
    change (Expr.lookup family (.reg clause) : Expr Scalar Buffer).eval M*
      (Expr.binary .eq (.lookup factorColors (groupColorAddr G.t.val)) (.reg group)).eval M=_
    rw [hFV,hEqV]
    unfold activeGroupFactor
    by_cases h1 : c.val∈familyCodes k (indexedFamily C.G) <;> by_cases h2 : C.es c G.t=G.a <;> simp [h1,h2]
  exact ⟨⟨hFG,hEq,by change (groupFactorGuard G.t.val).eval M≤B; rw [hVal]; cases decide (activeGroupFactor G c) <;> simp [hOne]⟩,hVal⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
