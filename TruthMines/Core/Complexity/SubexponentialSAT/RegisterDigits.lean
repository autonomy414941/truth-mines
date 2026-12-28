module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterDivision
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterEquality
public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseEncoding

/-! Actual bounded positional-digit scan for clause membership. It
uses Euclidean quotient/remainder on polynomially bounded clause
codes, and scans exactly the fixed number of digits. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterDigits

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Code, base, quotient scratch, division flag/scratch, query digit,
seen flag, equality flag/scratch. -/
abbrev Roles (S : Type) := Fin 9 ↪ S

omit [DecidableEq S] in
theorem role_ne (r : Roles S) {i j : Fin 9} (h : i ≠ j) : r i ≠ r j :=
  fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_role_ne (M : Registers S A) (r : Roles S) {i j : Fin 9}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

attribute [local simp] set_role_ne

def divRoles (r : Roles S) : RegisterDivision.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem divRoles_zero (r : Roles S) : divRoles r 0 = r 0 := rfl
omit [DecidableEq S] in
@[simp] theorem divRoles_one (r : Roles S) : divRoles r 1 = r 1 := rfl
omit [DecidableEq S] in
@[simp] theorem divRoles_two (r : Roles S) : divRoles r 2 = r 2 := rfl
omit [DecidableEq S] in
@[simp] theorem divRoles_three (r : Roles S) : divRoles r 3 = r 3 := rfl
omit [DecidableEq S] in
@[simp] theorem divRoles_four (r : Roles S) : divRoles r 4 = r 4 := rfl

def digitStep (r : Roles S) : RegCmd S A :=
  .seq (RegisterDivision.divide (divRoles r))
    (.seq (markEQ (r 0) (r 5) (r 7) (r 8) (role_ne r (by decide)) (role_ne r (by decide)))
      (.seq (.ifNonzero (r 7) (setConstant (r 6) 1) .skip)
        (.seq (.copy (r 2) (r 0) (role_ne r (by decide))) (.clear (r 2)))))

def containsDigits (r : Roles S) : ℕ → RegCmd S A
  | 0 => .skip
  | k+1 => .seq (digitStep r) (containsDigits r k)

structure Data (r : Roles S) (M : Registers S A) (B : ℕ) : Prop where
  code : M.scalar (r 0) ≤ B
  base : M.scalar (r 1) ≤ B
  base_pos : 0 < M.scalar (r 1)
  quotient_zero : M.scalar (r 2) = 0
  divflag_zero : M.scalar (r 3) = 0
  divtmp_zero : M.scalar (r 4) = 0
  query : M.scalar (r 5) ≤ B
  seen : M.scalar (r 6) ≤ 1
  eqflag : M.scalar (r 7) ≤ 1
  eqtmp_zero : M.scalar (r 8) = 0

private theorem div_preserves (r : Roles S) {M N : Registers S A} {t : ℕ}
    (h : RegExec (RegisterDivision.divide (divRoles r)) M N t) (i : Fin 9)
    (hi : 5 ≤ i.val) : N.scalar (r i) = M.scalar (r i) := by
  apply RegExec.scalar_preserved h
  have hn (j : Fin 9) (hj : j.val < 5) : r j ≠ r i :=
    role_ne r (fun he => by rw [he] at hj; omega)
  simp [RegisterDivision.divide,RegisterDivision.loop,markGE,RegCmd.writesScalar,
    hn _ (by decide : (0:Fin 9).val < 5),hn _ (by decide : (2:Fin 9).val < 5),
    hn _ (by decide : (3:Fin 9).val < 5),hn _ (by decide : (4:Fin 9).val < 5)]

/-- One digit of the actual division loop. Every live arithmetic value
is polynomially bounded by B and all auxiliary registers are restored. -/
theorem digitStep_exec (r : Roles S) (M : Registers S A) (B : ℕ) (h : Data r M B) :
    ∃ N t, t ≤ 200*(B+3)*(B+3) ∧ RegExec (digitStep r) M N t ∧
      Data r N B ∧ N.scalar (r 0) = M.scalar (r 0)/M.scalar (r 1) ∧
      N.scalar (r 1) = M.scalar (r 1) ∧ N.scalar (r 5) = M.scalar (r 5) ∧
      N.scalar (r 6) = (if M.scalar (r 0)%M.scalar (r 1) = M.scalar (r 5)
        then 1 else M.scalar (r 6)) := by
  obtain ⟨P,n,hn,h₁,hrem,hbase,hq,hflag,htmp⟩ :=
    RegisterDivision.divide_exec (divRoles r) M
      (by simpa using h.base_pos) (by simpa using h.divtmp_zero)
      (by simpa using h.divflag_zero) (by simpa using h.quotient_zero)
  simp only [divRoles_zero,divRoles_one,divRoles_two,divRoles_three,divRoles_four] at hn hrem hbase hq hflag htmp
  have hp5 := div_preserves r h₁ 5 (by decide)
  have hp6 := div_preserves r h₁ 6 (by decide)
  have hp7 := div_preserves r h₁ 7 (by decide)
  have hp8 := div_preserves r h₁ 8 (by decide)
  obtain ⟨m,hm,h₂⟩ := markEQ_exec P (r 0) (r 5) (r 7) (r 8)
    (role_ne r (by decide)) (role_ne r (by decide))
    (role_ne r (by decide)) (role_ne r (by decide)) (role_ne r (by decide))
    (hp8.trans h.eqtmp_zero)
  rw [hrem,hp5] at h₂
  let Q := P.setScalar (r 7) (if M.scalar (r 0)%M.scalar (r 1) = M.scalar (r 5) then 1 else 0)
  have hQ7 : Q.scalar (r 7) =
      (if M.scalar (r 0)%M.scalar (r 1) = M.scalar (r 5) then 1 else 0) := by simp [Q]
  let U := Q.setScalar (r 6)
    (if M.scalar (r 0)%M.scalar (r 1) = M.scalar (r 5) then 1 else M.scalar (r 6))
  have hQ6 : Q.scalar (r 6) = M.scalar (r 6) := by simp [Q,hp6]
  have h₃ : ∃ u ≤ 6, RegExec (.ifNonzero (r 7) (setConstant (r 6) 1) .skip) Q U u := by
    by_cases he : M.scalar (r 0)%M.scalar (r 1) = M.scalar (r 5)
    · have hpos : 0 < Q.scalar (r 7) := by simp [hQ7,he]
      have hh := setConstant_exec Q (r 6) 1
      have hb : Q.scalar (r 6) ≤ 1 := hQ6.symm ▸ h.seen
      exact ⟨1+(2*Q.scalar (r 6)+1+(1+1)),by omega,
        by simpa [U,he] using RegExec.ifTrue (q := (.skip : RegCmd S A)) hpos hh⟩
    · have hf : Q.scalar (r 7) = 0 := by simp [hQ7,he]
      have hU : U=Q := by dsimp [U]; rw [ite_eq_right he,← hQ6,Registers.setScalar_self]
      rw [hU]
      exact ⟨2,by decide,RegExec.ifFalse hf (RegExec.skip Q)⟩
  obtain ⟨u,hu,h₃⟩ := h₃
  let V := U.setScalar (r 0) (U.scalar (r 2))
  let N := V.setScalar (r 2) 0
  have h₄ := RegExec.copy U (r 2) (r 0) (role_ne r (by decide))
  have h₅ := RegExec.clear V (r 2)
  have hh := RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ (RegExec.seq h₄ h₅)))
  have hcode := h.code
  have hbaseB := h.base
  have hquery := h.query
  have hflagB := h.eqflag
  have hmod : M.scalar (r 0)%M.scalar (r 1) ≤ B := (Nat.mod_le _ _).trans hcode
  have hdiv : M.scalar (r 0)/M.scalar (r 1) ≤ B := (Nat.div_le_self _ _).trans hcode
  have hN0 : N.scalar (r 0) = M.scalar (r 0)/M.scalar (r 1) := by simp [N,V,U,Q,hq]
  have hN1 : N.scalar (r 1) = M.scalar (r 1) := by simp [N,V,U,Q,hbase]
  have hN5 : N.scalar (r 5) = M.scalar (r 5) := by simp [N,V,U,Q,hp5]
  have hN6 : N.scalar (r 6) =
      (if M.scalar (r 0)%M.scalar (r 1) = M.scalar (r 5) then 1 else M.scalar (r 6)) := by simp [N,V,U]
  have hN7 : N.scalar (r 7) = Q.scalar (r 7) := by simp [N,V,U]
  have hData : Data r N B := by
    refine ⟨hN0.symm ▸ hdiv,hN1.symm ▸ h.base,hN1.symm ▸ h.base_pos,by simp [N],
      by simp [N,V,U,Q,hflag],by simp [N,V,U,Q,htmp],hN5.symm ▸ h.query,?_ ,?_ ,
      by simp [N,V,U,Q,hp8,h.eqtmp_zero]⟩
    · rw [hN6]; split <;> [omega; exact h.seen]
    · rw [hN7,hQ7]; split <;> omega
  refine ⟨N,_,?_,hh,hData,hN0,hN1,hN5,hN6⟩
  rw [hrem,hp5,hp7] at hm
  have hn' : n ≤ 70*(B+3)*(B+3) := hn.trans
    (Nat.mul_le_mul (by omega) (by omega))
  have hrest : m+u+((2*U.scalar (r 0)+1)+(5*U.scalar (r 2)+2))+(2*V.scalar (r 2)+1)
      ≤ 130*(B+3)*(B+3) := by
    simp [V,U,Q,hrem,hq]
    have hlinear : m+u+((2*(M.scalar (r 0)%M.scalar (r 1))+1)+
         (5*(M.scalar (r 0)/M.scalar (r 1))+2))+
         (2*(M.scalar (r 0)/M.scalar (r 1))+1) ≤ 130*(B+3) := by omega
    exact hlinear.trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [show 200*(B+3)*(B+3)=70*(B+3)*(B+3)+130*(B+3)*(B+3) by ring]
  omega

/-- A fixed k-digit membership check, with real quadratic-in-code
time per digit. -/
theorem containsDigits_exec (r : Roles S) (M : Registers S A) (B k : ℕ)
    (h : Data r M B) :
    ∃ N t, t ≤ 200*(B+3)*(B+3)*(k+1) ∧ RegExec (containsDigits r k) M N t ∧
      Data r N B ∧ N.scalar (r 1) = M.scalar (r 1) ∧
      N.scalar (r 5) = M.scalar (r 5) ∧
      N.scalar (r 6) = (if M.scalar (r 5) ∈ positionalDigits (M.scalar (r 1)) k (M.scalar (r 0))
        then 1 else M.scalar (r 6)) := by
  induction k generalizing M with
  | zero =>
    refine ⟨M,1,?_,RegExec.skip M,h,rfl,rfl,by simp [positionalDigits]⟩
    simp
    have hp : 1 ≤ 200*(B+3) := by omega
    exact hp.trans (Nat.le_mul_of_pos_right _ (by omega))
  | succ k ih =>
    obtain ⟨P,n,hn,h₁,hP,hcode,hbase,hquery,hseen⟩ := digitStep_exec r M B h
    obtain ⟨N,m,hm,h₂,hN,hbaseN,hqueryN,hseenN⟩ := ih P hP
    rw [hbase,hquery,hcode,hseen] at hseenN
    refine ⟨N,n+m,?_,RegExec.seq h₁ h₂,hN,hbaseN.trans hbase,hqueryN.trans hquery,?_⟩
    · rw [Nat.mul_succ]; omega
    · simp only [positionalDigits,List.mem_cons]
      have hswap : (M.scalar (r 5) = M.scalar (r 0)%M.scalar (r 1)) ↔
        M.scalar (r 0)%M.scalar (r 1) = M.scalar (r 5) := eq_comm
      simp only [hswap]
      by_cases he : M.scalar (r 0)%M.scalar (r 1) = M.scalar (r 5) <;>
        by_cases hp : M.scalar (r 5) ∈ positionalDigits (M.scalar (r 1)) k
          (M.scalar (r 0)/M.scalar (r 1)) <;> simpa [he,hp] using hseenN

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterDigits
