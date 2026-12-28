module

public import TruthMines.Core.Complexity.SubexponentialSAT.LiteralPolynomialMachine

/-! A reference input datum can be retargeted to any other occupied
incidence after the exact target registers have been specified.
This is a proof-only operation: the runtime program uses TargetLoad. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LiteralPolynomialMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def inputScalars (r : Roles S A) : List S :=
  [r.shift.base.base.addr.literals,r.shift.base.base.addr.vcount,r.shift.base.base.addr.fcount,
   r.shift.base.base.group,r.shift.base.base.modulus]

noncomputable def referenceState {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (i : LiteralIndex G) (w : Fin ((clauseBase (2*d))^k*(2*d))) (M : Registers S A) : Registers S A :=
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  (prepared r M (labelPack hg (L.label i)).val (L.copy i).val (es (factorCode G hw i.1) t).val).setScalar
    r.shift.base.base.addr.idx w.val

omit [DecidableEq A] in
theorem retarget {d k Q g b p : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i j : LiteralIndex G) (R : ℕ) (M N : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : LocalFormMachine.Data (p:=p) hd hg r.shift.base.base G hw vs es hCounts t a x suffix i R
      (referenceState hd hg r G hw vs es hCounts t i w M) B w)
    (hN : BoundedLanguage.Bounded B N) (hD : (g*g)^Q≤B) (hb : b≤B) (hgB : g≤B)
    (hne : ∀ s∈inputScalars r,s∉targets r ∧ s≠r.shift.base.base.addr.idx)
    (hTarget : Function.Injective (TargetLoad.controls r.shift.base.base r.slot))
    (hTargetIdx : r.shift.base.base.addr.idx∉targets r)
    (hScalar : ∀ s∈inputScalars r,N.scalar s=M.scalar s)
    (hArray : ∀ a∈LocalFormMachine.staticArrays r.shift.base.base,N.array a=M.array a) :
    LocalFormMachine.Data (p:=p) hd hg r.shift.base.base G hw vs es hCounts t a x suffix j R
      (referenceState hd hg r G hw vs es hCounts t j w N) B w := by
  let base := r.shift.base.base
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let V := referenceState hd hg r G hw vs es hCounts t j w N
  have hwB : w.val≤B := h.addresses.idx ▸ h.addresses.bounded.scalar _
  have hV : BoundedLanguage.Bounded B V :=
    (((hN.setScalar base.targetLabel _ ((labelPack hg (L.label j)).isLt.le.trans hD)).setScalar base.targetCopy _
      ((L.copy j).isLt.le.trans hb)).setScalar base.targetColor _ ((es (factorCode G hw j.1) t).isLt.le.trans hgB)).setScalar _ _ hwB
  have hSS (s : S) (hs : s∈inputScalars r) : V.scalar s=(referenceState hd hg r G hw vs es hCounts t i w M).scalar s := by
    have hh := hne s hs
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
    simp only [V,referenceState,prepared,Registers.scalar_set_ne _ hh.1.1,Registers.scalar_set_ne _ hh.1.2.1,
      Registers.scalar_set_ne _ hh.1.2.2,Registers.scalar_set_ne _ hh.2]
    exact hScalar s hs
  have hAA (z : A) (hz : z∈LocalFormMachine.staticArrays r.shift.base.base) :
      (referenceState hd hg r G hw vs es hCounts t j w N).array z=(referenceState hd hg r G hw vs es hCounts t i w M).array z := hArray z hz
  have hNe {i j : Fin 6} (hne : i≠j) : TargetLoad.controls base r.slot i≠TargetLoad.controls base r.slot j :=
    fun he => hne (hTarget he)
  have hLC : r.shift.base.base.targetLabel≠r.shift.base.base.targetCopy := hNe (by decide : (1:Fin 6)≠2)
  have hLT : r.shift.base.base.targetLabel≠r.shift.base.base.targetColor := hNe (by decide : (1:Fin 6)≠3)
  have hCT : r.shift.base.base.targetCopy≠r.shift.base.base.targetColor := hNe (by decide : (2:Fin 6)≠3)
  have hIdx := hTargetIdx
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false,not_or] at hIdx
  refine ⟨⟨hV,?_,?_,by simp [referenceState],?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [hAA r.shift.base.base.vc (by simp [LocalFormMachine.staticArrays])] using h.addresses.vTable
  · simpa [hAA r.shift.base.base.ec (by simp [LocalFormMachine.staticArrays])] using h.addresses.eTable
  · exact (hSS _ (by simp [inputScalars])).trans h.addresses.literals
  · exact (hSS _ (by simp [inputScalars])).trans h.addresses.vcount
  · exact (hSS _ (by simp [inputScalars])).trans h.addresses.fcount
  · simp [referenceState,prepared,Registers.scalar_set_ne _ hLC,Registers.scalar_set_ne _ hLT,
      Registers.scalar_set_ne _ (Ne.symm hIdx.1)]
  · simp [referenceState,prepared,Registers.scalar_set_ne _ hCT,Registers.scalar_set_ne _ (Ne.symm hIdx.2.1)]
  · simp [referenceState,prepared,Registers.scalar_set_ne _ (Ne.symm hIdx.2.2)]
  · exact (hSS _ (by simp [inputScalars])).trans h.group
  · exact (hSS _ (by simp [inputScalars])).trans h.prime
  · simpa [hAA r.shift.base.base.active (by simp [LocalFormMachine.staticArrays])] using h.active
  · simpa [hAA r.shift.base.base.label (by simp [LocalFormMachine.staticArrays])] using h.label
  · simpa [hAA r.shift.base.base.ranks (by simp [LocalFormMachine.staticArrays])] using h.rankLength
  · simpa [hAA r.shift.base.base.ranks (by simp [LocalFormMachine.staticArrays])] using h.rankValue
  · simpa [hAA r.shift.base.base.groupRanks (by simp [LocalFormMachine.staticArrays])] using h.groupRanks
  · simpa [hAA r.shift.base.base.digits (by simp [LocalFormMachine.staticArrays])] using h.digits
  · simpa [hAA r.shift.base.base.magnitudes (by simp [LocalFormMachine.staticArrays])] using h.magnitudes
  · simpa [hAA r.shift.base.base.signs (by simp [LocalFormMachine.staticArrays])] using h.signs

end TruthMines.Core.Complexity.SubexponentialSAT.LiteralPolynomialMachine
