module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterEquality

/-! Indexed reads and linear-length array traversal, for the
delimiter-separated array representation of the actual register
compiler. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

theorem getAt_exec (M : Registers S A) (a : A) (idx dst : S) (hne : idx ≠ dst)
    (hi : M.scalar idx < (M.array a).length) :
    RegExec (.get a idx dst hne) M (M.setScalar dst ((M.array a)[M.scalar idx]'hi))
      ((2*M.scalar dst+1)+(9*(encodeCells (M.array a)).length+10*M.scalar idx+10)) := by
  have hdrop := List.drop_eq_getElem_cons hi
  have hsplit : M.array a = (M.array a).take (M.scalar idx) ++
      (M.array a)[M.scalar idx] :: (M.array a).drop (M.scalar idx+1) := by
    rw [← hdrop,List.take_append_drop]
  exact RegExec.get M a idx dst hne _ _ _ hsplit (by
    simp [Nat.min_eq_left (Nat.le_of_lt hi)])

/-- Read and remove the head using a zero index. -/
def readPop (a : A) (z dst : S) (hne : z ≠ dst) : RegCmd S A :=
  .seq (.get a z dst hne) (.tail a)

theorem readPop_exec (a : A) (z dst : S) (hne : z ≠ dst)
    (M : Registers S A) (v : ℕ) (vs : List ℕ)
    (hA : M.array a = v::vs) (hz : M.scalar z = 0) :
    RegExec (readPop a z dst hne) M ((M.setScalar dst v).setArray a vs)
      ((2*M.scalar dst+1)+(9*(encodeCells (M.array a)).length+10)+ (2*v+2)) := by
  have h₁ := RegExec.get M a z dst hne [] vs v (by simpa using hA) (by simpa using hz)
  rw [hz, Nat.mul_zero,Nat.add_zero] at h₁
  have h₂ := RegExec.tail (M.setScalar dst v) a v vs (by simpa using hA)
  exact RegExec.seq h₁ h₂

omit [DecidableEq S] in
@[simp] theorem Registers.array_set_same (M : Registers S A) (a : A) (vs : List ℕ) :
    (M.setArray a vs).array a = vs := by simp [Registers.setArray]

omit [DecidableEq S] in
theorem Registers.array_set_ne (M : Registers S A) {a b : A} (h : a ≠ b) (vs : List ℕ) :
    (M.setArray b vs).array a = M.array a := by simp [Registers.setArray,h]

theorem encodeCells_length_le_of_all_le (xs : List ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, x ≤ B) :
    (encodeCells xs).length ≤ (B+1)*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [encodeCells,Nat.mul_succ]
    omega

namespace RegisterArrayOps

abbrev Roles (S : Type) := Fin 3 ↪ S

omit [DecidableEq S] in
theorem role_ne (r : Roles S) {i j : Fin 3} (h : i ≠ j) : r i ≠ r j :=
  fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_role_ne (M : Registers S A) (r : Roles S) {i j : Fin 3}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

attribute [local simp] set_role_ne

/-- Move each source cell to the head of the destination. The length
counter and the source are exhausted; all values are retained. -/
def reverseArray (r : Roles S) (src dst : A) : RegCmd S A :=
  .whileNonzero (r 2) (.seq (readPop src (r 0) (r 1) (role_ne r (by decide)))
    (.seq (.cons dst (r 1)) (.dec (r 2))))

theorem reverseArray_exec (r : Roles S) (src dst : A) (hne : src ≠ dst)
    (M : Registers S A) (xs : List ℕ) (D B : ℕ) (hA : M.array src = xs)
    (hD : xs.length ≤ D) (hB : ∀ x ∈ xs, x ≤ B)
    (hz : M.scalar (r 0) = 0) (hv : M.scalar (r 1) ≤ B)
    (hc : M.scalar (r 2) = xs.length) :
    ∃ N t, t ≤ 20*(B+1)*(D+2)*(xs.length+1) ∧
      RegExec (reverseArray r src dst) M N t ∧ N.array src = [] ∧
      N.array dst = xs.reverse++M.array dst ∧ N.scalar (r 2) = 0 := by
  induction xs generalizing M with
  | nil =>
    have hzero : M.scalar (r 2) = 0 := by simpa using hc
    refine ⟨M,1,?_,RegExec.whileFalse hzero,hA,by simp,hzero⟩
    simp
    have h : 1 ≤ 20*(B+1) := by omega
    exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
  | cons x xs ih =>
    let M₁ := (M.setScalar (r 1) x).setArray src xs
    have h₁ := readPop_exec src (r 0) (r 1) (role_ne r (by decide)) M x xs hA hz
    let M₂ := M₁.setArray dst (M₁.scalar (r 1)::M₁.array dst)
    have h₂ := RegExec.cons M₁ dst (r 1)
    have h₂x : M₁.scalar (r 1) = x := by simp [M₁]
    let N := M₂.setScalar (r 2) (M₂.scalar (r 2)-1)
    have h₃ := RegExec.dec M₂ (r 2)
    have hcN : N.scalar (r 2) = xs.length := by simp [N,M₂,M₁,hc]
    have hzN : N.scalar (r 0) = 0 := by simp [N,M₂,M₁,hz]
    have hvN : N.scalar (r 1) = x := by simp [N,M₂,M₁]
    have hAN : N.array src = xs := by simp [N,M₂,M₁,Registers.array_set_ne _ hne]
    have hDN : N.array dst = x::M.array dst := by
      simp [N,M₂,M₁,Registers.array_set_ne _ (Ne.symm hne)]
    have hbx := hB x List.mem_cons_self
    obtain ⟨P,m,hm,h₄,hap,hdp,hcp⟩ := ih N hAN (by simp at hD; omega)
      (fun y hy => hB y (List.mem_cons_of_mem _ hy)) hzN (by omega) hcN
    have hp : 0 < M.scalar (r 2) := by rw [hc]; simp
    have h₂' : RegExec (.cons dst (r 1)) M₁ M₂ (1+(5*x+2)) := by
      simpa [M₂,h₂x] using h₂
    have hh := RegExec.whileTrue hp (RegExec.seq h₁ (RegExec.seq h₂' h₃)) h₄
    refine ⟨P,_,?_,hh,hap,?_,hcp⟩
    · have hlen := encodeCells_length_le_of_all_le (x::xs) B hB
      rw [hA]
      have hlen' : (encodeCells (x::xs)).length ≤ (B+1)*D := hlen.trans (Nat.mul_le_mul_left _ hD)
      have hcost : 1+((2*M.scalar (r 1)+1)+(9*(encodeCells (x::xs)).length+10)+(2*x+2)+
          ((1+(5*x+2))+1)) ≤ 20*(B+1)*(D+2) := by
        rw [Nat.mul_add,Nat.mul_assoc 20 (B+1) D]
        omega
      rw [List.length_cons,Nat.add_assoc,Nat.mul_succ]
      omega
    · simp [hdp,hDN,List.reverse_cons,List.append_assoc]

/-- Initialize a length-indexed array by prepending the same cell,
using its actual finite-stack representation. -/
def fillArray (r : Roles S) (a : A) : RegCmd S A :=
  .whileNonzero (r 2) (.seq (.cons a (r 1)) (.dec (r 2)))

theorem fillArray_exec (r : Roles S) (a : A) (M : Registers S A) :
    ∃ N, RegExec (fillArray r a) M N
      ((5*M.scalar (r 1)+5)*M.scalar (r 2)+1) ∧
      N.array a = List.replicate (M.scalar (r 2)) (M.scalar (r 1))++M.array a ∧
      N.scalar (r 2) = 0 := by
  generalize hn : M.scalar (r 2) = n
  induction n generalizing M with
  | zero => exact ⟨M,by simpa [fillArray] using RegExec.whileFalse (p := .seq (.cons a (r 1)) (.dec (r 2))) hn,
      by simp,hn⟩
  | succ n ih =>
    let M₁ := M.setArray a (M.scalar (r 1)::M.array a)
    let M₂ := M₁.setScalar (r 2) n
    have h₁ := RegExec.cons M a (r 1)
    have h₂ : RegExec (.dec (r 2)) M₁ M₂ 1 := by
      simpa [M₁,M₂,hn] using RegExec.dec M₁ (r 2)
    have h2n : M₂.scalar (r 2) = n := by simp [M₂]
    obtain ⟨N,h₃,hA,hN⟩ := ih M₂ h2n
    have h2v : M₂.scalar (r 1) = M.scalar (r 1) := by simp [M₂,M₁]
    rw [h2v] at h₃ hA
    have hh := RegExec.whileTrue (show 0 < M.scalar (r 2) by omega)
      (RegExec.seq h₁ h₂) h₃
    refine ⟨N,?_ ,?_ ,hN⟩
    · simpa only [fillArray,show (5*M.scalar (r 1)+5)*(n+1)+1 =
        1+((1+(5*M.scalar (r 1)+2))+1)+((5*M.scalar (r 1)+5)*n+1) by ring] using hh
    · rw [hA]
      simp [M₂,M₁]
      calc
        _ = (List.replicate n (M.scalar (r 1)) ++ List.replicate 1 (M.scalar (r 1))) ++ M.array a := by
          simp [List.append_assoc]
        _ = _ := by rw [← List.replicate_add]

end RegisterArrayOps
end TruthMines.Core.Complexity.FiniteStackTM2.Structured
