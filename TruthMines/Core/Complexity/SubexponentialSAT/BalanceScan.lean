module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionForRange
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionArraySpec

/-! A bounded count-table scan tests the simultaneous balancing
inequalities using integer arithmetic. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BalanceScan

open FiniteStackTM2.Structured BoundedLanguage BoundedLanguage.Expression RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 6 ↪ S
-- index, remaining, one, accumulator, multiplier, upper bound

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 6} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 6} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def goodPrefix {n : ℕ} (f : Fin n→ℕ) (m c j : ℕ) : Prop :=
  ∀ i : Fin n,i.val < j→f i*m≤c

instance {n : ℕ} (f : Fin n→ℕ) (m c j : ℕ) : Decidable (goodPrefix f m c j) := by
  unfold goodPrefix
  infer_instance

theorem goodPrefix_succ {n : ℕ} (f : Fin n→ℕ) (m c j : ℕ) (hj : j < n) :
    goodPrefix f m c (j+1)↔goodPrefix f m c j ∧ f ⟨j,hj⟩*m≤c := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega),h ⟨j,hj⟩ (by simp)⟩
  · rintro ⟨h,hj'⟩ i hi
    by_cases he : i.val=j
    · have hi' : i=⟨j,hj⟩ := Fin.ext he
      simpa [hi'] using hj'
    · exact h i (by omega)

def expr (r : Roles S) (counts : A) : Expr S A :=
  .binary .mul (.reg (r 3)) (.binary .le
    (.binary .mul (.lookup counts (.reg (r 0))) (.reg (r 4))) (.reg (r 5)))

def step (r : Roles S) (counts : A) : Stmt S A := .set (r 3) (expr r counts)

structure Data {n : ℕ} (r : Roles S) (counts : A) (f : Fin n→ℕ) (m c : ℕ)
    (M : Registers S A) (B j : ℕ) : Prop where
  bounded : Bounded B M
  countData : ArraySpec f (M.array counts)
  cap : ∀ i, f i*m≤B
  one : M.scalar (r 2)=1
  mul : M.scalar (r 4)=m
  upper : M.scalar (r 5)=c
  acc : M.scalar (r 3)=(if goodPrefix f m c j then 1 else 0)

theorem step_run {n : ℕ} (r : Roles S) (counts : A) (f : Fin n→ℕ) (m c : ℕ)
    (M : Registers S A) (B j : ℕ) (hj : j < n) (hI : M.scalar (r 0)=j) (hR : M.scalar (r 1)=n-j)
    (h : Data r counts f m c M B j) :
    ∃ N t,t≤12 ∧ Run B (step r counts) M N t ∧ N.scalar (r 0)=j ∧ N.scalar (r 1)=n-j ∧
      Data r counts f m c N B (j+1) := by
  let i : Fin n := ⟨j,hj⟩
  obtain ⟨hg,hv⟩ := lookup_index M B counts (r 0) h.bounded h.countData i hI
  have hB : 1≤B := h.one ▸ h.bounded.scalar (r 2)
  let u : Expr S A := .binary .mul (.lookup counts (.reg (r 0))) (.reg (r 4))
  let v : Expr S A := .binary .le u (.reg (r 5))
  have hu : u.eval M=f i*m := by
    change (Expr.lookup counts (.reg (r 0))).eval M*M.scalar (r 4)=_
    rw [hv,h.mul]
  have hv' : v.eval M=if f i*m≤c then 1 else 0 := by
    change (if u.eval M≤M.scalar (r 5) then 1 else 0)=_
    rw [hu,h.upper]
  have hv1 : v.eval M≤1 := by rw [hv']; split <;> omega
  have hacc : M.scalar (r 3)≤1 := by rw [h.acc]; split <;> omega
  have huG : u.Good B M := ⟨hg,h.bounded.scalar _,by change u.eval M≤B; rw [hu]; exact h.cap i⟩
  have hvG : v.Good B M := ⟨huG,h.bounded.scalar _,hv1.trans hB⟩
  have hE : (expr r counts).Good B M :=
    ⟨h.bounded.scalar _,hvG,(Nat.mul_le_mul hacc hv1).trans (by simpa using hB)⟩
  have he : (expr r counts).eval M=if goodPrefix f m c (j+1) then 1 else 0 := by
    change M.scalar (r 3)*v.eval M=_
    rw [hv',h.acc]
    simp only [goodPrefix_succ f m c j hj]
    by_cases hp : goodPrefix f m c j <;> by_cases hi : f i*m≤c <;> simp [hp,hi,i] at *
  let N := M.setScalar (r 3) (if goodPrefix f m c (j+1) then 1 else 0)
  have hN : Run B (step r counts) M N ((expr r counts).slots+1) := by
    simpa only [step,N,he] using Run.set M (r 3) _ hE
  exact ⟨N,_,by norm_num [expr,Expr.slots],hN,by simp [N,hI],by simp [N,hR],
    ⟨hN.bounded h.bounded,h.countData,h.cap,by simp [N,h.one],by simp [N,h.mul],by simp [N,h.upper],by simp [N]⟩⟩

def loop (r : Roles S) (counts : A) : Stmt S A :=
  Expression.forRange (r 0) (r 1) (r 2) (step r counts)

theorem loop_run {n : ℕ} (r : Roles S) (counts : A) (f : Fin n→ℕ) (m c : ℕ)
    (M : Registers S A) (B : ℕ) (hI : M.scalar (r 0)=0) (hR : M.scalar (r 1)=n)
    (h : Data r counts f m c M B 0) :
    ∃ N t,t≤21*n+1 ∧ Run B (loop r counts) M N t ∧ Data r counts f m c N B n ∧
      (N.scalar (r 3)=1↔∀ i,f i*m≤c) := by
  let I (j : ℕ) (P : Registers S A) := Data r counts f m c P B j
  have hnB : n≤B := hR ▸ h.bounded.scalar (r 1)
  have hbody : ∀ j < n,∀ M : Registers S A,M.scalar (r 0)=j→M.scalar (r 1)=n-j→M.scalar (r 2)=1→
      Bounded B M→I j M→
      ∃ N t,t≤12 ∧ Run B (step r counts) M N t ∧ N.scalar (r 0)=j ∧ N.scalar (r 1)=n-j ∧
        N.scalar (r 2)=1 ∧ I (j+1) ((N.setScalar (r 0) (j+1)).setScalar (r 1) (n-(j+1))) := by
    intro j hj M hj' hr _ _ hD
    obtain ⟨N,t,ht,hN,hNi,hNr,hDat⟩ := step_run r counts f m c M B j hj hj' hr hD
    have hU := (hDat.bounded.setScalar (r 0) (j+1) (by omega)).setScalar (r 1) (n-(j+1)) (by omega)
    exact ⟨N,t,ht,hN,hNi,hNr,hDat.one,⟨hU,hDat.countData,hDat.cap,by simp [hDat.one],
      by simp [hDat.mul],by simp [hDat.upper],by simp [hDat.acc]⟩⟩
  obtain ⟨N,t,ht,hN,_,_,_,hD⟩ := Expression.forRange_run (r 0) (r 1) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r counts)
    B n 12 hnB I hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  refine ⟨N,t,by simpa using ht,hN,hD,?_⟩
  rw [hD.acc]
  simp [goodPrefix]

end TruthMines.Core.Complexity.SubexponentialSAT.BalanceScan
