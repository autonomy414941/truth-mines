module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReductionBranch
public import TruthMines.Core.Complexity.SubexponentialSAT.CanonicalTree

/-! Actual deterministic replay of a branch word. The buffer and
selector retain no exponentially large list of leaves. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplay

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

inductive Reg
  | reduce (x : RegisterReduction.Reg)
  | control (i : Fin 5)
  deriving DecidableEq, Fintype

abbrev Roles (S : Type) := Reg ↪ S

def reduceEmb : RegisterReduction.Reg ↪ Reg :=
  ⟨Reg.reduce,fun _ _ h => Reg.reduce.inj h⟩

def reduceRoles (r : Roles S) : RegisterReduction.Roles S := reduceEmb.trans r

omit [DecidableEq S] in
@[simp] theorem reduceRoles_apply (r : Roles S) (x : RegisterReduction.Reg) :
    reduceRoles r x=r (.reduce x) := rfl

omit [DecidableEq S] in
theorem ne (r : Roles S) {x y : Reg} (h : x≠y) : r x≠r y := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {x y : Reg} (h : x≠y) (v : ℕ) :
    (M.setScalar (r y) v).scalar (r x)=M.scalar (r x) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def branchCode : FlowerBranch → ℕ | .heart => 0 | .petals => 1

structure ControlData (r : Roles S) (M : Registers S A) (mask : A) (B : ℕ) (word : List FlowerBranch) : Prop where
  bound : ∀ i : Fin 5, M.scalar (r (.control i))≤B
  maskLength : (M.array mask).length≤B
  maskBound : ∀ x∈M.array mask, x≤1
  index : M.scalar (r (.control 0))≤(M.array mask).length
  suffix : (M.array mask).drop (M.scalar (r (.control 0)))=word.map branchCode
  remaining : M.scalar (r (.control 1))=word.length
  running : M.scalar (r (.control 2))=1

omit [DecidableEq S] [DecidableEq A] in
theorem ControlData.congr {r : Roles S} {M N : Registers S A} {mask : A} {B : ℕ} {word : List FlowerBranch}
    (h : ControlData r M mask B word) (hs : ∀ i : Fin 5, N.scalar (r (.control i))=M.scalar (r (.control i)))
    (ha : N.array mask=M.array mask) : ControlData r N mask B word := by
  constructor
  · intro i; rw [hs]; exact h.bound i
  · simpa [ha] using h.maskLength
  · simpa [ha] using h.maskBound
  · simpa [ha,hs] using h.index
  · simpa [ha,hs] using h.suffix
  · simpa [hs] using h.remaining
  · simpa [hs] using h.running

structure StateData (r : Roles S) (M : Registers S A) (cur scratch mask : A) (B m k : ℕ)
    (F : ClauseFamily (Fin m)) (word : List FlowerBranch) : Prop where
  reduction : RegisterReduction.Data (reduceRoles r) M B m k
  family : FamilyBits k F (M.array cur)
  buffer : RegisterReduction.Buffer m k (M.array scratch)
  control : ControlData r M mask B word

def stopTrue (r : Roles S) : RegCmd S A :=
  .seq (.clear (r (.control 3))) (.seq (.inc (r (.control 3))) (.clear (r (.control 2))))

def stopFalse (r : Roles S) : RegCmd S A :=
  .seq (.clear (r (.control 3))) (.clear (r (.control 2)))

def advance (r : Roles S) : RegCmd S A :=
  .seq (.inc (r (.control 0))) (.dec (r (.control 1)))

def takeBranch (r : Roles S) (cur scratch mask : A) (k : ℕ) : RegCmd S A :=
  .seq (.get mask (r (.control 0)) (r (.control 4)) (ne r (by decide)))
    (.seq (.ifNonzero (r (.control 4))
      (RegisterReduction.child (reduceRoles r) cur scratch k .petals)
      (RegisterReduction.child (reduceRoles r) cur scratch k .heart)) (advance r))

def handle (r : Roles S) (cur scratch mask : A) (k : ℕ) : RegCmd S A :=
  .ifNonzero (r (.reduce (.flower 34)))
    (.ifNonzero (r (.control 1)) (takeBranch r cur scratch mask k) (stopFalse r))
    (stopTrue r)

def body (r : Roles S) (cur scratch mask : A) (k : ℕ) (threshold : ℕ→ℕ) : RegCmd S A :=
  .seq (RegisterReduction.findFlower (reduceRoles r) cur k threshold) (handle r cur scratch mask k)

def replay (r : Roles S) (cur scratch mask : A) (k : ℕ) (threshold : ℕ→ℕ) : RegCmd S A :=
  .whileNonzero (r (.control 2)) (body r cur scratch mask k threshold)

def replayCost (B m k : ℕ) : ℕ :=
  RegisterReduction.findCost B m k+RegisterReduction.childCost B m k+60*(B+3)

theorem findState_exec (r : Roles S) (cur scratch mask : A) (k B m : ℕ) (threshold : ℕ→ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ c∈F, c.card≤k) (hpos : ∀ i, 0<threshold i)
    (hTB : ∀ i≤k, threshold i≤B) (hkB : k≤B) (M : Registers S A) (word : List FlowerBranch)
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : StateData r M cur scratch mask B m k F word) :
    ∃ N t, t≤RegisterReduction.findCost B m k ∧
      RegExec (RegisterReduction.findFlower (reduceRoles r) cur k threshold) M N t ∧
      StateData r N cur scratch mask B m k F word ∧
      ((N.scalar (r (.reduce (.flower 34)))=0 ∧ ¬Nonempty (Flower F threshold)) ∨
        (N.scalar (r (.reduce (.flower 34)))=1 ∧ RegisterFlower.EncodedChosen k F threshold
          (N.scalar (r (.reduce (.flower 23)))) (N.scalar (r (.reduce (.flower 36))))
          (N.scalar (r (.reduce (.flower 35)))))) := by
  obtain ⟨N,t,ht,hN,hR,hF,hs⟩ := RegisterReduction.findFlower_exec (reduceRoles r) cur k B m threshold
    F hw hpos hTB hkB M h.family hB hmB h.reduction
  have ha (a : A) : N.array a=M.array a :=
    hN.array_preserved a (RegisterReduction.findFlower_writesArray _ cur k threshold a)
  have hc (i : Fin 5) : N.scalar (r (.control i))=M.scalar (r (.control i)) :=
    hN.scalar_preserved _ (RegisterReduction.findFlower_writesScalar _ cur k threshold _
      (fun j => ne r (by change Reg.reduce (.flower j) ≠ Reg.control i; simp)))
  exact ⟨N,t,ht,hN,⟨hR,hF,by simpa [ha] using h.buffer,h.control.congr hc (ha mask)⟩,hs⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplay
