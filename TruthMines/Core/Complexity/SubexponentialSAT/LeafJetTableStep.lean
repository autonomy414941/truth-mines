module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafJetEvaluation

/-! Store one computed jet at its exact node and degree address in the
actual flat interpolation table. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial LabelExpression
open scoped Polynomial Classical

noncomputable def jetTableValue {d k Q g b : ℕ} (C : Context d k Q g b) (R p J : ℕ) (i : Fin (Q*J)) : ℕ :=
  let (t,j) := (anyPairEquiv Q J).symm i
  (ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j.val).val

theorem jetTableValue_index {d k Q g b : ℕ} (C : Context d k Q g b) (R p J : ℕ) (t : Fin Q) (j : Fin J) :
    jetTableValue C R p J (tableIndex t j)=(ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j.val).val := by
  have he : anyPairEquiv Q J (t,j)=tableIndex t j := by
    apply Fin.ext
    rfl
  unfold jetTableValue
  rw [←he,Equiv.symm_apply_apply]

def jetRem : Scalar := 109

def jetAddress (t : ℕ) : Expr Scalar Buffer :=
  .binary .add (.binary .mul (.constant t) (.reg polyLength)) (.reg jetDegree)
def jetSave (t : ℕ) : Stmt Scalar Buffer :=
  .put jets (jetAddress t) (.reg jetAccumulator)
def jetTableStep (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (jetEvaluate Q g R t E) (jetSave t)

noncomputable def jetTableStepCost {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (J j : ℕ) : ℕ :=
  jetEvaluateCost C R t J j+(jetAddress t.val).slots+2

structure JetTableFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,108<s.val→N.scalar s=M.scalar s
  array : ∀ a,a≠support→a∉jetWritten→a≠jets→N.array a=M.array a

theorem jetTableStep_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q)
    (j : Fin J) (M : Registers Scalar Buffer) (h : JetInput C R p J B M) (hD : M.scalar jetDegree=j.val)
    (hT : FilledPrefix (jetTableValue C R p J) (tableIndex t j).val (M.array jets)) :
    ∃ N u,u≤jetTableStepCost C R t J j.val ∧ Run B (jetTableStep Q g R t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      JetInput C R p J B N ∧ FilledPrefix (jetTableValue C R p J) ((tableIndex t j).val+1) (N.array jets) ∧
      N.scalar jetDegree=j.val ∧ JetTableFrame M N := by
  obtain ⟨V,u,hu,hV,hVD,hVF⟩ := jetEvaluate_run C t M h hD j.isLt
  have hVT : FilledPrefix (jetTableValue C R p J) (tableIndex t j).val (V.array jets) := by
    rw [hVF.array jets (by decide) (by decide)]; exact hT
  have hVal : (jetAddress t.val).eval V=(tableIndex t j).val := by
    simp [jetAddress,Expr.eval,Op.eval,hVD.base.length,hVD.degree,tableIndex]
  have hLen := hVD.base.bounded.length jets
  rw [hVT.length] at hLen
  have hIdx := (tableIndex t j).isLt
  have hGood : (jetAddress t.val).Good B V := by
    refine ⟨⟨t.isLt.le.trans hVD.base.boundQ,hVD.base.bounded.scalar polyLength,?_⟩,hVD.base.bounded.scalar jetDegree,?_⟩
    · change t.val*V.scalar polyLength≤B
      rw [hVD.base.length]
      exact (Nat.mul_le_mul_right _ t.isLt.le).trans hLen
    · change (jetAddress t.val).eval V≤B
      rw [hVal]; exact hIdx.le.trans hLen
  have hAcc : V.scalar jetAccumulator=jetTableValue C R p J (tableIndex t j) := by
    rw [jetTableValue_index]; exact hVD.accu
  have hAddr : (jetAddress t.val).eval V<(V.array jets).length := by rw [hVal,hVT.length]; exact hIdx
  let N := V.setArray jets ((V.array jets).set (tableIndex t j).val (jetTableValue C R p J (tableIndex t j)))
  have hN : Run B (jetSave t.val) V N ((jetAddress t.val).slots+2) := by
    simpa only [jetSave,N,hVal,Expr.eval,hAcc,Expr.slots,show (1+1:ℕ)=2 from rfl] using
      Run.put V jets (jetAddress t.val) (.reg jetAccumulator) hGood (hVD.base.bounded.scalar _) hAddr
  have hNB := hVD.base.reframe (hN.bounded hVD.base.bounded) ⟨fun _ _ => rfl,
    fun a ha => Registers.array_set_ne _ (baseArray_ne (by decide : jets∉baseArrays) a ha) _⟩
  have hNArr (a : Buffer) (ha : a≠jets) : N.array a=V.array a := Registers.array_set_ne _ ha _
  refine ⟨N,u+((jetAddress t.val).slots+2),by unfold jetTableStepCost; omega,Run.seq hV hN,?_,?_,hVD.degree,?_⟩
  · refine ⟨hNB,?_,?_,?_,?_,hVD.boundCopies,hVD.boundModes,hVD.boundWord⟩
    · simpa [hNArr groupCountTable (by decide)] using hVD.counts
    · simpa [hNArr assignment (by decide)] using hVD.assignmentLength
    · simpa [hNArr assignment (by decide)] using hVD.assignmentBits
    · intro a ha
      have hn : a≠jets := by
        simp only [supportWork,measurementWork,groupWork,assignmentScratch,groupScratch,scratchBuffers,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
      exact (hVD.work a ha).reframe (hNArr a hn)
  · exact hVT.extend hIdx
  · exact ⟨fun s hs => hVF.scalar s hs,fun a h1 h2 h3 => (hNArr a h3).trans (hVF.array a h1 h2)⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
