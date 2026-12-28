module

public import TruthMines.Core.Complexity.SubexponentialSAT.TruthMarkerLoop

/-! Actual all-clause acceptance scan. A code with no active literal
has a zero truth marker, so an occupied empty clause is rejected. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ClauseAcceptance

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open BoundedLanguage Sparsification

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 4 ↪ S
-- clause-code index, remaining, one, accumulated acceptance

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 4} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 4} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def acceptsPrefix {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool)
    (j : ℕ) : Prop :=
  ∀ c : Fin ((clauseBase (2*d))^k),c.val < j → c.val∈familyCodes k (indexedFamily G)→
    truthPrefix hd G x ((clauseBase (2*d))^k*(2*d)) c

instance {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool) (j : ℕ) :
    Decidable (acceptsPrefix (k:=k) hd G x j) := by unfold acceptsPrefix; infer_instance

theorem acceptsPrefix_succ {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool)
    (j : ℕ) (hj : j < (clauseBase (2*d))^k) :
    acceptsPrefix (k:=k) hd G x (j+1) ↔ acceptsPrefix (k:=k) hd G x j ∧
      (j∈familyCodes k (indexedFamily G)→truthPrefix hd G x ((clauseBase (2*d))^k*(2*d)) ⟨j,hj⟩) := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (by omega),h ⟨j,hj⟩ (by simp)⟩
  · rintro ⟨h,ht⟩ c hc hp
    by_cases he : c.val=j
    · have hce : c=⟨j,hj⟩ := Fin.ext he
      subst c
      exact ht hp
    · exact h c (by omega) hp

def acceptExpr (r : Roles S) (family flags : A) : Expr S A :=
  .binary .mul (.reg (r 3)) (.binary .sub (.constant 1)
    (.binary .mul (.lookup family (.reg (r 0))) (.binary .sub (.constant 1) (.lookup flags (.reg (r 0))))))
def step (r : Roles S) (family flags : A) : Stmt S A := .set (r 3) (acceptExpr r family flags)

structure Data {d k : ℕ} (hd : 0 < d) (r : Roles S) (family flags : A)
    (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool) (M : Registers S A) (B j : ℕ) : Prop where
  bounded : Bounded B M
  family : FamilyBits k (indexedFamily G) (M.array family)
  markers : ArraySpec (fun c : Fin ((clauseBase (2*d))^k) => if truthPrefix (k:=k) hd G x ((clauseBase (2*d))^k*(2*d)) c then 1 else 0) (M.array flags)
  one : M.scalar (r 2)=1
  acc : M.scalar (r 3)=(if acceptsPrefix (k:=k) hd G x j then 1 else 0)

theorem step_run {d k : ℕ} (hd : 0 < d) (r : Roles S) (family flags : A) (G : ClauseFamily (Fin d×Bool))
    (x : Fin d→Bool) (M : Registers S A) (B j : ℕ) (hj : j < (clauseBase (2*d))^k)
    (hI : M.scalar (r 0)=j) (hR : M.scalar (r 1)=(clauseBase (2*d))^k-j)
    (h : Data (k:=k) hd r family flags G x M B j) :
    ∃ N t,t≤15 ∧ Run B (step r family flags) M N t ∧ N.scalar (r 0)=j ∧
      N.scalar (r 1)=(clauseBase (2*d))^k-j ∧ Data (k:=k) hd r family flags G x N B (j+1) := by
  let c : Fin ((clauseBase (2*d))^k) := ⟨j,hj⟩
  have hB : 1≤B := h.one ▸ h.bounded.scalar (r 2)
  have hFam : ArraySpec (fun c : Fin ((clauseBase (2*d))^k) => if c.val∈familyCodes k (indexedFamily G) then 1 else 0)
      (M.array family) :=
    ⟨h.family.length,fun c => h.family.value c.val (by rw [h.family.length]; exact c.isLt)⟩
  obtain ⟨hgF,hF⟩ := lookup_index M B family (r 0) h.bounded hFam c hI
  obtain ⟨hgT,hT⟩ := lookup_index M B flags (r 0) h.bounded h.markers c hI
  have hAcc : M.scalar (r 3)≤1 := by rw [h.acc]; split <;> omega
  have hF1 : (Expr.lookup family (.reg (r 0))).eval M≤1 := by rw [hF]; split <;> omega
  have hT1 : (Expr.lookup flags (.reg (r 0))).eval M≤1 := by rw [hT]; split <;> omega
  let u : Expr S A := .binary .sub (.constant 1) (.lookup flags (.reg (r 0)))
  let v : Expr S A := .binary .mul (.lookup family (.reg (r 0))) u
  let w : Expr S A := .binary .sub (.constant 1) v
  have hu : u.eval M≤1 := Nat.sub_le _ _
  have hv : v.eval M≤1 := (Nat.mul_le_mul hF1 hu).trans_eq (by simp)
  have hw : w.eval M≤1 := Nat.sub_le _ _
  have huG : u.Good B M := ⟨hB,hgT,hu.trans hB⟩
  have hvG : v.Good B M := ⟨hgF,huG,hv.trans hB⟩
  have hwG : w.Good B M := ⟨hB,hvG,hw.trans hB⟩
  have hg : (acceptExpr r family flags).Good B M :=
    ⟨h.bounded.scalar _,hwG,(Nat.mul_le_mul hAcc hw).trans (by simpa using hB)⟩
  have he : (acceptExpr r family flags).eval M=if acceptsPrefix (k:=k) hd G x (j+1) then 1 else 0 := by
    simp only [acceptExpr,Expr.eval,Op.eval,h.acc]
    change (if acceptsPrefix (k:=k) hd G x j then 1 else 0)*
      (1-((Expr.lookup family (.reg (r 0))).eval M)*(1-(Expr.lookup flags (.reg (r 0))).eval M))=_
    simp only [hF,hT,acceptsPrefix_succ hd G x j hj]
    change (if acceptsPrefix (k:=k) hd G x j then 1 else 0)*
      (1-(if j∈familyCodes k (indexedFamily G) then 1 else 0)*
        (1-(if truthPrefix hd G x ((clauseBase (2*d))^k*(2*d)) ⟨j,hj⟩ then 1 else 0)))=_
    by_cases ha : acceptsPrefix (k:=k) hd G x j <;> by_cases hb : j∈familyCodes k (indexedFamily G) <;>
      by_cases hc : truthPrefix hd G x ((clauseBase (2*d))^k*(2*d)) ⟨j,hj⟩ <;> simp [ha,hb,hc]
  let N := M.setScalar (r 3) (if acceptsPrefix (k:=k) hd G x (j+1) then 1 else 0)
  have hN : Run B (step r family flags) M N ((acceptExpr r family flags).slots+1) := by
    simpa only [step,N,he] using Run.set M (r 3) _ hg
  exact ⟨N,_,by norm_num [acceptExpr,Expr.slots],hN,by simp [N,hI],by simp [N,hR],
    ⟨hN.bounded h.bounded,h.family,h.markers,by simp [N,h.one],by simp [N]⟩⟩

def loop (r : Roles S) (family flags : A) : Stmt S A :=
  Expression.forRange (r 0) (r 1) (r 2) (step r family flags)

theorem loop_run {d k : ℕ} (hd : 0 < d) (r : Roles S) (family flags : A) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (x : Fin d→Bool) (M : Registers S A) (B : ℕ)
    (hI : M.scalar (r 0)=0) (hR : M.scalar (r 1)=(clauseBase (2*d))^k)
    (h : Data (k:=k) hd r family flags G x M B 0) :
    ∃ N t,t≤24*((clauseBase (2*d))^k)+1 ∧ Run B (loop r family flags) M N t ∧
      Data (k:=k) hd r family flags G x N B ((clauseBase (2*d))^k) ∧
      (N.scalar (r 3)=1↔Covers G (trueLiterals x)) := by
  let E := (clauseBase (2*d))^k
  let I (j : ℕ) (N : Registers S A) := Data (k:=k) hd r family flags G x N B j
  have hEB : E≤B := by change (clauseBase (2*d))^k≤B; rw [← hR]; exact h.bounded.scalar (r 1)
  have hbody : ∀ j < E,∀ M : Registers S A,M.scalar (r 0)=j→M.scalar (r 1)=E-j→M.scalar (r 2)=1→
      Bounded B M→I j M→
      ∃ N t,t≤15 ∧ Run B (step r family flags) M N t ∧ N.scalar (r 0)=j ∧ N.scalar (r 1)=E-j ∧
        N.scalar (r 2)=1 ∧ I (j+1) ((N.setScalar (r 0) (j+1)).setScalar (r 1) (E-(j+1))) := by
    intro j hj M hj' hr _ _ hDat
    obtain ⟨N,t,ht,hN,hNi,hNr,hD⟩ := step_run hd r family flags G x M B j hj hj' hr hDat
    have hU := (hD.bounded.setScalar (r 0) (j+1) (by omega)).setScalar (r 1) (E-(j+1)) (by omega)
    exact ⟨N,t,ht,hN,hNi,hNr,hD.one,⟨hU,hD.family,hD.markers,by simp [hD.one],by simp [hD.acc]⟩⟩
  obtain ⟨N,t,ht,hN,_,_,_,hD⟩ := Expression.forRange_run (r 0) (r 1) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r family flags)
    B E 15 hEB I hbody M 0 (by omega) hI (by simpa [E]) h.one h.bounded h
  refine ⟨N,t,by simpa [E] using ht,hN,hD,?_⟩
  rw [hD.acc,covers_iff_truthMarkers hd G hw x]
  simp [acceptsPrefix,E]

end TruthMines.Core.Complexity.SubexponentialSAT.ClauseAcceptance
