module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.BinaryRegisterIO
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterFrames
public import TruthMines.Core.Complexity.SubexponentialSAT.SparseTrace

/-! Carry scanning on a real encoded register array. The mutable
counter is the unused weight capacity, not an exponentially large
integer encoding the mask. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open FiniteStackTM2.Structured

/-- Result of a full carry scan, also recording the cleared word and
restored capacity when the final valid mask has been exhausted. -/
def carryResult (free : ℕ) (bs : List Bool) : List Bool × ℕ × Bool :=
  match sparseSuccessor free bs with
  | none => (List.replicate bs.length false,free+bs.count true,false)
  | some (ys,r) => (ys,r,true)

private theorem carryResult_nil (free : ℕ) : carryResult free [] = ([],free,false) := by
  simp [carryResult,sparseSuccessor]

private theorem carryResult_true (free : ℕ) (bs : List Bool) :
    carryResult free (true::bs) =
      (false::(carryResult (free+1) bs).1,(carryResult (free+1) bs).2) := by
  cases h : sparseSuccessor (free+1) bs with
  | none => simp [carryResult,sparseSuccessor,h,List.replicate_succ]; omega
  | some p => rcases p with ⟨ys,r⟩; simp [carryResult,sparseSuccessor,h]

private theorem carryResult_false_zero (bs : List Bool) :
    carryResult 0 (false::bs) =
      (false::(carryResult 0 bs).1,(carryResult 0 bs).2) := by
  cases h : sparseSuccessor 0 bs with
  | none => simp [carryResult,sparseSuccessor,h,List.replicate_succ]
  | some p => rcases p with ⟨ys,r⟩; simp [carryResult,sparseSuccessor,h]

private theorem carryResult_false_pos (free : ℕ) (hf : 0 < free) (bs : List Bool) :
    carryResult free (false::bs) = (true::bs,free-1,true) := by
  simp [carryResult,sparseSuccessor,show free ≠ 0 by omega]

namespace RegisterCarry

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Five distinct scalar roles: index, remaining length, free ones,
current bit, and success marker. -/
abbrev Roles (S : Type) := Fin 5 ↪ S

omit [DecidableEq S] in
theorem role_ne (r : Roles S) {i j : Fin 5} (h : i ≠ j) : r i ≠ r j :=
  fun hh => h (r.injective hh)

omit [DecidableEq A] in
private theorem set_role_ne (M : Registers S A) (r : Roles S) {i j : Fin 5}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

omit [DecidableEq S] in
private theorem array_set_self (M : Registers S A) (a : A) (xs : List ℕ) :
    (M.setArray a xs).array a = xs := by simp [Registers.setArray]

attribute [local simp] set_role_ne array_set_self

def advance (r : Roles S) : RegCmd S A :=
  .seq (.inc (r 0)) (.dec (r 1))

private theorem advance_exec (r : Roles S) (M : Registers S A) :
    RegExec (advance r) M
      ((M.setScalar (r 0) (M.scalar (r 0)+1)).setScalar (r 1) (M.scalar (r 1)-1)) 2 := by
  let N := M.setScalar (r 0) (M.scalar (r 0)+1)
  have h := RegExec.dec N (r 1)
  rw [set_role_ne M r (by decide)] at h
  exact RegExec.seq (RegExec.inc M (r 0)) h

/-- Consume one bit in the carry, either advancing the scan or
terminating it at the first legal increment. -/
def step (r : Roles S) (a : A) : RegCmd S A :=
  .seq (.get a (r 0) (r 3) (role_ne r (by decide)))
    (.ifNonzero (r 3)
      (.seq (.clear (r 3))
        (.seq (.put a (r 0) (r 3) (role_ne r (by decide)))
          (.seq (.inc (r 2)) (advance r))))
      (.ifNonzero (r 2)
        (.seq (.inc (r 3))
          (.seq (.put a (r 0) (r 3) (role_ne r (by decide)))
            (.seq (.dec (r 2)) (.seq (.inc (r 4)) (.clear (r 1))))))
        (advance r)))

def scan (r : Roles S) (a : A) : RegCmd S A :=
  .whileNonzero (r 1) (step r a)

private theorem getBit_exec (r : Roles S) (a : A) (M : Registers S A)
    (pre suf : List Bool) (b : Bool) (hA : M.array a = (pre++b::suf).map Bool.toNat)
    (hi : M.scalar (r 0) = pre.length) :
    ∃ t ≤ 30*(pre.length+suf.length+M.scalar (r 3)+3),
      RegExec (.get a (r 0) (r 3) (role_ne r (by decide))) M
        (M.setScalar (r 3) b.toNat) t := by
  have h := RegExec.get M a (r 0) (r 3) (role_ne r (by decide))
    (pre.map Bool.toNat) (suf.map Bool.toNat) b.toNat
    (by simpa using hA) (by simpa using hi)
  refine ⟨_,?_,h⟩
  rw [hA,hi]
  have hb := bitCells_length_le (pre++b::suf)
  simp only [bitCells,List.length_append,List.length_cons] at hb
  omega

private theorem putBit_exec (r : Roles S) (a : A) (M : Registers S A)
    (pre suf : List Bool) (old new : Bool)
    (hA : M.array a = (pre++old::suf).map Bool.toNat)
    (hi : M.scalar (r 0) = pre.length) (hb : M.scalar (r 3) = new.toNat) :
    ∃ t ≤ 30*(pre.length+suf.length+3),
      RegExec (.put a (r 0) (r 3) (role_ne r (by decide))) M
        (M.setArray a ((pre++new::suf).map Bool.toNat)) t := by
  have h := RegExec.put M a (r 0) (r 3) (role_ne r (by decide))
    (pre.map Bool.toNat) (suf.map Bool.toNat) old.toNat
    (by simpa using hA) (by simpa using hi)
  rw [hb] at h
  simp only [List.map_append,List.map_cons] at *
  refine ⟨_,?_,h⟩
  rw [hi]
  have hlen := bitCells_length_le (pre++old::suf)
  simp only [bitCells,List.map_append,List.map_cons,List.length_append,List.length_cons] at hlen
  rw [hA]
  cases new <;> simp <;> omega

private theorem step_true (r : Roles S) (a : A) (M : Registers S A)
    (pre suf : List Bool) (hA : M.array a = (pre++true::suf).map Bool.toNat)
    (hi : M.scalar (r 0) = pre.length) (hr : M.scalar (r 1) = suf.length+1)
    (hc : M.scalar (r 3) ≤ 1) :
    ∃ N t, t ≤ 100*(pre.length+suf.length+4) ∧ RegExec (step r a) M N t ∧
      N.array a = ((pre++[false])++suf).map Bool.toNat ∧
      N.scalar (r 0) = pre.length+1 ∧ N.scalar (r 1) = suf.length ∧
      N.scalar (r 2) = M.scalar (r 2)+1 ∧ N.scalar (r 3) = 0 ∧
      N.scalar (r 4) = M.scalar (r 4) := by
  obtain ⟨n,hn,h₁⟩ := getBit_exec r a M pre suf true hA hi
  let M₁ := M.setScalar (r 3) 1
  let M₂ := M₁.setScalar (r 3) 0
  have h₂ := RegExec.clear M₁ (r 3)
  have h₂' : RegExec (.clear (r 3)) M₁ M₂ 3 := by simpa [M₁,M₂] using h₂
  obtain ⟨m,hm,h₃⟩ := putBit_exec r a M₂ pre suf true false
    (by simpa [M₂,M₁] using hA) (by simpa [M₂,M₁] using hi) (by simp [M₂])
  let M₃ := M₂.setArray a ((pre++false::suf).map Bool.toNat)
  let M₄ := M₃.setScalar (r 2) (M₃.scalar (r 2)+1)
  let N := (M₄.setScalar (r 0) (M₄.scalar (r 0)+1)).setScalar (r 1) (M₄.scalar (r 1)-1)
  have hbody := RegExec.seq h₂' (RegExec.seq h₃ (RegExec.seq (RegExec.inc M₃ (r 2))
    (advance_exec r M₄)))
  have hh : RegExec (step r a) M N (n+(1+(3+(m+(1+2))))) := by
    unfold step
    exact RegExec.seq h₁ (RegExec.ifTrue (show 0 < M₁.scalar (r 3) by simp [M₁]) hbody)
  refine ⟨N,_,by omega,hh,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · simp [N,M₄,M₃,List.append_assoc]
  · simp [N,M₄,M₃,M₂,M₁,hi]
  · simp [N,M₄,M₃,M₂,M₁,hr]
  · simp [N,M₄,M₃,M₂,M₁]
  · simp [N,M₄,M₃,M₂,M₁]
  · simp [N,M₄,M₃,M₂,M₁]

private theorem step_false_zero (r : Roles S) (a : A) (M : Registers S A)
    (pre suf : List Bool) (hA : M.array a = (pre++false::suf).map Bool.toNat)
    (hi : M.scalar (r 0) = pre.length) (hr : M.scalar (r 1) = suf.length+1)
    (hc : M.scalar (r 3) ≤ 1) (hf : M.scalar (r 2) = 0) :
    ∃ N t, t ≤ 100*(pre.length+suf.length+4) ∧ RegExec (step r a) M N t ∧
      N.array a = ((pre++[false])++suf).map Bool.toNat ∧
      N.scalar (r 0) = pre.length+1 ∧ N.scalar (r 1) = suf.length ∧
      N.scalar (r 2) = 0 ∧ N.scalar (r 3) = 0 ∧ N.scalar (r 4) = M.scalar (r 4) := by
  obtain ⟨n,hn,h₁⟩ := getBit_exec r a M pre suf false hA hi
  let M₁ := M.setScalar (r 3) 0
  let N := (M₁.setScalar (r 0) (M₁.scalar (r 0)+1)).setScalar (r 1) (M₁.scalar (r 1)-1)
  have hh : RegExec (step r a) M N (n+(1+(1+2))) := by
    have h₂ := advance_exec r M₁
    have h₃ : M₁.scalar (r 2) = 0 := by simp [M₁,hf]
    unfold step
    exact RegExec.seq h₁ (RegExec.ifFalse (show M₁.scalar (r 3) = 0 by simp [M₁]) (RegExec.ifFalse h₃ h₂))
  refine ⟨N,_,by omega,hh,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · simpa [N,M₁,List.append_assoc] using hA
  · simp [N,M₁,hi]
  · simp [N,M₁,hr]
  · simp [N,M₁,hf]
  · simp [N,M₁]
  · simp [N,M₁]

private theorem step_false_pos (r : Roles S) (a : A) (M : Registers S A)
    (pre suf : List Bool) (hA : M.array a = (pre++false::suf).map Bool.toNat)
    (hi : M.scalar (r 0) = pre.length) (hr : M.scalar (r 1) = suf.length+1)
    (hc : M.scalar (r 3) ≤ 1) (hf : 0 < M.scalar (r 2)) (hz : M.scalar (r 4) = 0) :
    ∃ N t, t ≤ 100*(pre.length+suf.length+4) ∧ RegExec (step r a) M N t ∧
      N.array a = (pre++true::suf).map Bool.toNat ∧
      N.scalar (r 1) = 0 ∧ N.scalar (r 2) = M.scalar (r 2)-1 ∧ N.scalar (r 4) = 1 ∧
      N.scalar (r 0) = pre.length ∧ N.scalar (r 3) = 1 := by
  obtain ⟨n,hn,h₁⟩ := getBit_exec r a M pre suf false hA hi
  let M₁ := M.setScalar (r 3) 0
  let M₂ := M₁.setScalar (r 3) 1
  have h₂ : RegExec (.inc (r 3)) M₁ M₂ 1 := by
    simpa [M₁,M₂] using RegExec.inc M₁ (r 3)
  obtain ⟨m,hm,h₃⟩ := putBit_exec r a M₂ pre suf false true
    (by simpa [M₂,M₁] using hA) (by simpa [M₂,M₁] using hi) (by simp [M₂])
  let M₃ := M₂.setArray a ((pre++true::suf).map Bool.toNat)
  let M₄ := M₃.setScalar (r 2) (M₃.scalar (r 2)-1)
  let M₅ := M₄.setScalar (r 4) (M₄.scalar (r 4)+1)
  let N := M₅.setScalar (r 1) 0
  have hclear := RegExec.clear M₅ (r 1)
  have he : M₅.scalar (r 1) = suf.length+1 := by simp [M₅,M₄,M₃,M₂,M₁,hr]
  rw [he] at hclear
  have hbody := RegExec.seq h₂ (RegExec.seq h₃ (RegExec.seq (RegExec.dec M₃ (r 2))
    (RegExec.seq (RegExec.inc M₄ (r 4)) hclear)))
  have hpos : 0 < M₁.scalar (r 2) := by simpa [M₁] using hf
  have hh : RegExec (step r a) M N (n+(1+(1+(1+(m+(1+(1+(2*(suf.length+1)+1)))))))) := by
    unfold step
    exact RegExec.seq h₁ (RegExec.ifFalse (show M₁.scalar (r 3) = 0 by simp [M₁])
      (RegExec.ifTrue hpos hbody))
  refine ⟨N,_,by omega,hh,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · simp [N,M₅,M₄,M₃]
  · simp [N]
  · simp [N,M₅,M₄,M₃,M₂,M₁]
  · simp [N,M₅,M₄,M₃,M₂,M₁,hz]
  · simp [N,M₅,M₄,M₃,M₂,M₁,hi]
  · simp [N,M₅,M₄,M₃,M₂,M₁]

/-- The carry is executed by a fixed register program with actual
machine-step bound quadratic in the word length. -/
theorem scan_exec (r : Roles S) (a : A) (M : Registers S A)
    (pre suf : List Bool) (D : ℕ) (hD : pre.length+suf.length ≤ D)
    (hA : M.array a = (pre++suf).map Bool.toNat)
    (hi : M.scalar (r 0) = pre.length) (hr : M.scalar (r 1) = suf.length)
    (hc : M.scalar (r 3) ≤ 1) (hz : M.scalar (r 4) = 0) :
    ∃ N t, t ≤ 101*(D+4)*(suf.length+1) ∧ RegExec (scan r a) M N t ∧
      N.array a = (pre++(carryResult (M.scalar (r 2)) suf).1).map Bool.toNat ∧
      N.scalar (r 1) = 0 ∧ N.scalar (r 2) = (carryResult (M.scalar (r 2)) suf).2.1 ∧
      N.scalar (r 4) = (carryResult (M.scalar (r 2)) suf).2.2.toNat ∧
      N.scalar (r 0) ≤ D ∧ N.scalar (r 3) ≤ 1 := by
  induction suf generalizing M pre with
  | nil =>
      simp only [carryResult_nil,List.length_nil,Nat.zero_add]
      have hr0 : M.scalar (r 1) = 0 := by simpa using hr
      exact ⟨M,1,by omega,RegExec.whileFalse hr0,hA,hr0,rfl,hz,by rw [hi]; simpa using hD,hc⟩
  | cons b suf ih =>
    have hp : 0 < M.scalar (r 1) := by rw [hr]; simp
    cases b with
    | true =>
      obtain ⟨N,n,hn,h₁,hAn,hin,hrn,hfn,hcn,hzn⟩ :=
        step_true r a M pre suf hA hi hr hc
      obtain ⟨P,m,hm,h₂,hAp,hrp,hfp,hzp,hip,hcp⟩ := ih N (pre++[false])
        (by simp at *; omega) hAn (by simpa using hin) hrn (by omega) (hzn.trans hz)
      rw [hfn] at hAp hfp hzp
      rw [carryResult_true]
      refine ⟨P,1+n+m,?_,RegExec.whileTrue hp h₁ h₂,?_ ,hrp,hfp,hzp,hip,hcp⟩
      · have hb : n+1 ≤ 101*(D+4) := by simp at hD; omega
        rw [List.length_cons,Nat.add_assoc,Nat.mul_succ]
        omega
      · simpa [List.append_assoc] using hAp
    | false =>
      by_cases hfree : M.scalar (r 2) = 0
      · obtain ⟨N,n,hn,h₁,hAn,hin,hrn,hfn,hcn,hzn⟩ :=
          step_false_zero r a M pre suf hA hi hr hc hfree
        obtain ⟨P,m,hm,h₂,hAp,hrp,hfp,hzp,hip,hcp⟩ := ih N (pre++[false])
          (by simp at *; omega) hAn (by simpa using hin) hrn (by omega) (hzn.trans hz)
        rw [hfn] at hAp hfp hzp
        rw [hfree,carryResult_false_zero]
        refine ⟨P,1+n+m,?_,RegExec.whileTrue hp h₁ h₂,?_ ,hrp,hfp,hzp,hip,hcp⟩
        · have hb : n+1 ≤ 101*(D+4) := by simp at hD; omega
          rw [List.length_cons,Nat.add_assoc,Nat.mul_succ]
          omega
        · simpa [List.append_assoc] using hAp
      · have hf : 0 < M.scalar (r 2) := by omega
        obtain ⟨N,n,hn,h₁,hAn,hrn,hfn,hzn,hin,hcn⟩ :=
          step_false_pos r a M pre suf hA hi hr hc hf hz
        rw [carryResult_false_pos _ hf]
        refine ⟨N,1+n+1,?_,RegExec.whileTrue hp h₁ (RegExec.whileFalse hrn),hAn,hrn,hfn,hzn,by rw [hin]; omega,by rw [hcn]⟩
        have hb : n+2 ≤ 101*(D+4) := by simp at hD; omega
        exact (by omega : 1+n+1 ≤ 101*(D+4)).trans
          (Nat.le_mul_of_pos_right _ (by omega))

omit [DecidableEq S] [DecidableEq A] in
theorem scan_not_writesScalar (r : Roles S) (a : A) (q : S)
    (hq : ∀ i, r i ≠ q) : ¬ (scan r a).writesScalar q := by
  simp [scan,step,advance,RegCmd.writesScalar,hq]

omit [DecidableEq S] [DecidableEq A] in
theorem scan_not_writesArray (r : Roles S) (a b : A) (h : a ≠ b) :
    ¬ (scan r a).writesArray b := by
  simp [scan,step,advance,RegCmd.writesArray,h]

end RegisterCarry
end TruthMines.Core.Complexity.SubexponentialSAT
