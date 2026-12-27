module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterModulo

/-! Simultaneous Euclidean quotient and remainder with real loop
execution, for positive bounded-magnitude divisors. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

namespace RegisterDivision

/-- Dividend, divisor, quotient accumulator, comparison flag, scratch. -/
abbrev Roles (S : Type) := Fin 5 ↪ S

omit [DecidableEq S] in
theorem role_ne (r : Roles S) {i j : Fin 5} (h : i ≠ j) : r i ≠ r j :=
  fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_role_ne (M : Registers S A) (r : Roles S) {i j : Fin 5}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

attribute [local simp] set_role_ne

def loop (r : Roles S) : RegCmd S A :=
  .whileNonzero (r 3) (.seq (.sub (r 1) (r 0))
    (.seq (.inc (r 2)) (markGE (r 0) (r 1) (r 3) (r 4) (role_ne r (by decide)))))

def divide (r : Roles S) : RegCmd S A :=
  .seq (markGE (r 0) (r 1) (r 3) (r 4) (role_ne r (by decide))) (loop r)

/-- Division with an initially nonzero quotient accumulator is useful
for loop induction; only the bounded residues and quotient are stored. -/
theorem loop_exec (r : Roles S) (M : Registers S A)
    (hp : 0 < M.scalar (r 1)) (ht : M.scalar (r 4) = 0)
    (hf : M.scalar (r 3) = (if M.scalar (r 1) ≤ M.scalar (r 0) then 1 else 0)) :
    ∃ N t, t ≤ 25*(M.scalar (r 0)+M.scalar (r 1)+3)*(M.scalar (r 0)+1) ∧
      RegExec (loop r) M N t ∧
      N.scalar (r 0) = M.scalar (r 0)%M.scalar (r 1) ∧
      N.scalar (r 1) = M.scalar (r 1) ∧
      N.scalar (r 2) = M.scalar (r 2)+M.scalar (r 0)/M.scalar (r 1) ∧
      N.scalar (r 3) = 0 ∧ N.scalar (r 4) = 0 := by
  generalize hx : M.scalar (r 0) = n at hf ⊢
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases hb : M.scalar (r 1) ≤ n
    · have hf1 : M.scalar (r 3) = 1 := by simpa [hb] using hf
      let P := M.setScalar (r 0) (n-M.scalar (r 1))
      have h₁ := RegExec.sub M (r 1) (r 0)
      rw [hx] at h₁
      let Q := P.setScalar (r 2) (P.scalar (r 2)+1)
      have h₂ := RegExec.inc P (r 2)
      have hQt : Q.scalar (r 4) = 0 := by simp [Q,P,ht]
      obtain ⟨u,hub,h₃⟩ := markGE_exec Q (r 0) (r 1) (r 3) (r 4)
        (role_ne r (by decide)) (role_ne r (by decide)) (role_ne r (by decide)) hQt
      let U := Q.setScalar (r 3) (if Q.scalar (r 1) ≤ Q.scalar (r 0) then 1 else 0)
      have hUx : U.scalar (r 0) = n-M.scalar (r 1) := by simp [U,Q,P]
      have hUp : U.scalar (r 1) = M.scalar (r 1) := by simp [U,Q,P]
      have hUq : U.scalar (r 2) = M.scalar (r 2)+1 := by simp [U,Q,P]
      have hUt : U.scalar (r 4) = 0 := by simp [U,Q,P,ht]
      have hUf : U.scalar (r 3) = (if U.scalar (r 1) ≤ n-M.scalar (r 1) then 1 else 0) := by
        simp [U,Q,P]
      obtain ⟨N,v,hvb,h₄,hxN,hpN,hqN,hfN,htN⟩ :=
        ih (n-M.scalar (r 1)) (by omega) U (by rw [hUp]; exact hp) hUt hUx hUf
      rw [hUp] at hpN hqN
      rw [hUq] at hqN
      rw [hUp] at hxN hvb
      have hdiv : n/M.scalar (r 1) = (n-M.scalar (r 1))/M.scalar (r 1)+1 := by
        conv_lhs => rw [show n = n-M.scalar (r 1)+M.scalar (r 1)*1 by omega]
        rw [Nat.add_mul_div_left _ _ hp]
      have hqN' : N.scalar (r 2) = M.scalar (r 2)+n/M.scalar (r 1) := by
        rw [hqN,hdiv]; omega
      have hxN' : N.scalar (r 0) = n%M.scalar (r 1) := by
        rw [hxN,← Nat.mod_eq_sub_mod hb]
      have hh := RegExec.whileTrue (show 0 < M.scalar (r 3) by omega)
        (RegExec.seq h₁ (RegExec.seq h₂ h₃)) h₄
      simp [Q,P,hf1] at hub
      refine ⟨N,_,?_,hh,hxN',hpN,hqN',hfN,htN⟩
      have hu' : 1+(8*M.scalar (r 1)+3)+(1+u) ≤ 25*(n+M.scalar (r 1)+3) := by omega
      have hv' : v ≤ 25*(n+M.scalar (r 1)+3)*n := hvb.trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
      calc
        _ ≤ 25*(n+M.scalar (r 1)+3)+25*(n+M.scalar (r 1)+3)*n := by omega
        _ = _ := by ring
    · have hf0 : M.scalar (r 3) = 0 := by simpa [hb] using hf
      have hlt : n < M.scalar (r 1) := by omega
      refine ⟨M,1,?_,RegExec.whileFalse hf0,?_ ,rfl,?_ ,hf0,ht⟩
      · exact (by omega : 1 ≤ 25*(n+M.scalar (r 1)+3)).trans
          (Nat.le_mul_of_pos_right _ (by omega))
      · rw [Nat.mod_eq_of_lt hlt]; exact hx
      · simp [Nat.div_eq_of_lt hlt]

theorem divide_exec (r : Roles S) (M : Registers S A)
    (hp : 0 < M.scalar (r 1)) (ht : M.scalar (r 4) = 0)
    (hf : M.scalar (r 3) = 0) (hq : M.scalar (r 2) = 0) :
    ∃ N t, t ≤ 35*(M.scalar (r 0)+M.scalar (r 1)+3)*(M.scalar (r 0)+1) ∧
      RegExec (divide r) M N t ∧
      N.scalar (r 0) = M.scalar (r 0)%M.scalar (r 1) ∧
      N.scalar (r 1) = M.scalar (r 1) ∧
      N.scalar (r 2) = M.scalar (r 0)/M.scalar (r 1) ∧
      N.scalar (r 3) = 0 ∧ N.scalar (r 4) = 0 := by
  obtain ⟨n,hn,h₁⟩ := markGE_exec M (r 0) (r 1) (r 3) (r 4)
    (role_ne r (by decide)) (role_ne r (by decide)) (role_ne r (by decide)) ht
  let P := M.setScalar (r 3) (if M.scalar (r 1) ≤ M.scalar (r 0) then 1 else 0)
  have hp' : P.scalar (r 1) = M.scalar (r 1) := by simp [P]
  have hx' : P.scalar (r 0) = M.scalar (r 0) := by simp [P]
  have hq' : P.scalar (r 2) = 0 := by simp [P,hq]
  obtain ⟨N,m,hm,h₂,hxN,hpN,hqN,hfN,htN⟩ := loop_exec r P
    (by rw [hp']; exact hp) (by simp [P,ht]) (by simp [P])
  rw [hp'] at hm hxN hpN hqN
  rw [hx'] at hm hxN hqN
  rw [hq',zero_add] at hqN
  refine ⟨N,n+m,?_,RegExec.seq h₁ h₂,hxN,hpN,hqN,hfN,htN⟩
  have hnb : n ≤ 10*(M.scalar (r 0)+M.scalar (r 1)+3)*(M.scalar (r 0)+1) :=
    (by omega : n ≤ 10*(M.scalar (r 0)+M.scalar (r 1)+3)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  calc
    _ ≤ 10*(M.scalar (r 0)+M.scalar (r 1)+3)*(M.scalar (r 0)+1)+
      25*(M.scalar (r 0)+M.scalar (r 1)+3)*(M.scalar (r 0)+1) := Nat.add_le_add hnb hm
    _ = _ := by ring

end RegisterDivision
end TruthMines.Core.Complexity.FiniteStackTM2.Structured
