module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.BinaryRegisterLength
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterFrames
public import TruthMines.Core.Complexity.CookLevin.CNF

/-! Convert the actual Cook--Levin binary encoding into small token
codes by fixed three-bit groups. Invalid codes are retained for the
subsequent validation, not silently mapped to valid syntax. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin FiniteStackTM2.Structured

def tokenCode : CNFToken → ℕ
  | .bit0 => 0
  | .bit1 => 1
  | .litPos => 2
  | .litNeg => 3
  | .endClause => 4

def tripleCode (x : Bool × Bool × Bool) : ℕ :=
  4*x.1.toNat+2*x.2.1.toNat+x.2.2.toNat

def tripleBits (x : Bool × Bool × Bool) : List Bool :=
  [x.1,x.2.1,x.2.2]

def tokenTriple : CNFToken → Bool × Bool × Bool
  | .bit0 => (false,false,false)
  | .bit1 => (false,false,true)
  | .litPos => (false,true,false)
  | .litNeg => (false,true,true)
  | .endClause => (true,false,false)

@[simp] theorem tokenTriple_code (t : CNFToken) : tripleCode (tokenTriple t) = tokenCode t := by
  cases t <;> rfl

@[simp] theorem tokenTriple_bits (t : CNFToken) : tripleBits (tokenTriple t) = t.toBits := by
  cases t <;> rfl

theorem tripleCode_le (x : Bool × Bool × Bool) : tripleCode x ≤ 7 := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

@[simp] theorem flatMap_triple_length (ts : List (Bool × Bool × Bool)) :
    (ts.flatMap tripleBits).length = 3*ts.length := by
  induction ts with
  | nil => rfl
  | cons x xs ih => simp [tripleBits,ih]; omega

theorem encodeTokens_triples (ts : List CNFToken) :
    encodeTokens ts = (ts.map tokenTriple).flatMap tripleBits := by
  simp [encodeTokens,List.flatMap_map]

/-- Every complete three-bit grouping is represented, including
invalid token codes 5, 6, and 7. -/
theorem exists_triples_of_length {xs : List Bool} (h : xs.length % 3 = 0) :
    ∃ ts : List (Bool × Bool × Bool), ts.flatMap tripleBits = xs := by
  cases xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons b xs =>
      cases xs with
      | nil => simp at h
      | cons c xs =>
        have hh : xs.length % 3 = 0 := by simp at h; omega
        obtain ⟨ts,ht⟩ := exists_triples_of_length hh
        exact ⟨(a,b,c)::ts,by simp [tripleBits,ht]⟩
termination_by xs.length

namespace RegisterTokens

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Read and remove a head cell, using a zero index. -/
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

abbrev Roles (S : Type) := Fin 4 ↪ S

-- zero index, code accumulator, next bit, remaining bits
omit [DecidableEq S] in
theorem role_ne (r : Roles S) {i j : Fin 4} (h : i ≠ j) : r i ≠ r j :=
  fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_role_ne (M : Registers S A) (r : Roles S) {i j : Fin 4}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

omit [DecidableEq S] in
private theorem set_arr_same (M : Registers S A) (a : A) (vs : List ℕ) :
    (M.setArray a vs).array a = vs := by simp [Registers.setArray]

omit [DecidableEq S] in
private theorem set_arr_ne (M : Registers S A) {a b : A} (h : a ≠ b) (vs : List ℕ) :
    (M.setArray b vs).array a = M.array a := by simp [Registers.setArray,h]

attribute [local simp] set_role_ne set_arr_same set_arr_ne

def accumulate (r : Roles S) : RegCmd S A :=
  .seq (.add (r 1) (r 1)) (.add (r 2) (r 1))

private theorem accumulate_exec (r : Roles S) (M : Registers S A) :
    RegExec (accumulate r) M (M.setScalar (r 1) (2*M.scalar (r 1)+M.scalar (r 2)))
      ((7*M.scalar (r 1)+3)+(7*M.scalar (r 2)+3)) := by
  let N := M.setScalar (r 1) (M.scalar (r 1)+M.scalar (r 1))
  have h := RegExec.add N (r 2) (r 1)
  rw [set_role_ne M r (by decide)] at h
  have hN : N.setScalar (r 1) (M.scalar (r 2)+N.scalar (r 1)) =
      M.setScalar (r 1) (2*M.scalar (r 1)+M.scalar (r 2)) := by
    simp [N,show M.scalar (r 2)+(M.scalar (r 1)+M.scalar (r 1)) =
      2*M.scalar (r 1)+M.scalar (r 2) by omega]
  rw [hN] at h
  exact RegExec.seq (RegExec.add M (r 1) (r 1)) h

def packStep (r : Roles S) (raw codes : A) : RegCmd S A :=
  .seq (readPop raw (r 0) (r 1) (role_ne r (by decide)))
    (.seq (readPop raw (r 0) (r 2) (role_ne r (by decide)))
      (.seq (accumulate r)
        (.seq (readPop raw (r 0) (r 2) (role_ne r (by decide)))
          (.seq (accumulate r)
            (.seq (.cons codes (r 1)) (.seq (.dec (r 3)) (.seq (.dec (r 3)) (.dec (r 3)))))))))

def packLoop (r : Roles S) (raw codes : A) : RegCmd S A :=
  .whileNonzero (r 3) (packStep r raw codes)

/-- One actual three-bit grouping. Only the constant-sized bit
and code registers are used for numeric arithmetic. -/
theorem packStep_exec (r : Roles S) (raw codes : A) (hne : raw ≠ codes)
    (x : Bool × Bool × Bool) (xs : List Bool) (M : Registers S A)
    (hA : M.array raw = (tripleBits x++xs).map Bool.toNat)
    (hz : M.scalar (r 0) = 0) (hc : M.scalar (r 1) ≤ 7)
    (hb : M.scalar (r 2) ≤ 1) (hr : M.scalar (r 3) = xs.length+3) :
    ∃ N t, t ≤ 300*(xs.length+10) ∧ RegExec (packStep r raw codes) M N t ∧
      N.array raw = xs.map Bool.toNat ∧ N.array codes = tripleCode x::M.array codes ∧
      N.scalar (r 0) = 0 ∧ N.scalar (r 1) = tripleCode x ∧
      N.scalar (r 2) = x.2.2.toNat ∧ N.scalar (r 3) = xs.length := by
  rcases x with ⟨a,b,c⟩
  let M₁ := (M.setScalar (r 1) a.toNat).setArray raw ((b::c::xs).map Bool.toNat)
  have h₁ := readPop_exec raw (r 0) (r 1) (role_ne r (by decide)) M a.toNat
    ((b::c::xs).map Bool.toNat) (by simpa [tripleBits] using hA) hz
  let M₂ := (M₁.setScalar (r 2) b.toNat).setArray raw ((c::xs).map Bool.toNat)
  have h₂ := readPop_exec raw (r 0) (r 2) (role_ne r (by decide)) M₁ b.toNat
    ((c::xs).map Bool.toNat) (by simp [M₁]) (by simp [M₁,hz])
  let M₃ := M₂.setScalar (r 1) (2*M₂.scalar (r 1)+M₂.scalar (r 2))
  have h₃ := accumulate_exec r M₂
  let M₄ := (M₃.setScalar (r 2) c.toNat).setArray raw (xs.map Bool.toNat)
  have h₄ := readPop_exec raw (r 0) (r 2) (role_ne r (by decide)) M₃ c.toNat
    (xs.map Bool.toNat) (by simp [M₃,M₂]) (by simp [M₃,M₂,M₁,hz])
  let M₅ := M₄.setScalar (r 1) (2*M₄.scalar (r 1)+M₄.scalar (r 2))
  have h₅ := accumulate_exec r M₄
  let M₆ := M₅.setArray codes (M₅.scalar (r 1)::M₅.array codes)
  have h₆ := RegExec.cons M₅ codes (r 1)
  let M₇ := M₆.setScalar (r 3) (M₆.scalar (r 3)-1)
  let M₈ := M₇.setScalar (r 3) (M₇.scalar (r 3)-1)
  let N := M₈.setScalar (r 3) (M₈.scalar (r 3)-1)
  have hh := RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃
    (RegExec.seq h₄ (RegExec.seq h₅ (RegExec.seq h₆
      (RegExec.seq (RegExec.dec M₆ (r 3)) (RegExec.seq (RegExec.dec M₇ (r 3)) (RegExec.dec M₈ (r 3)))))))))
  have hlen₁ := bitCells_length_le (a::b::c::xs)
  have hlen₂ := bitCells_length_le (b::c::xs)
  have hlen₃ := bitCells_length_le (c::xs)
  simp only [bitCells,List.length_cons] at hlen₁ hlen₂ hlen₃
  have hA' : M.array raw = (a::b::c::xs).map Bool.toNat := by simpa [tripleBits] using hA
  refine ⟨N,_,?_ ,hh,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · simp [M₅,M₄,M₃,M₂,M₁,hA']
    cases a <;> cases b <;> cases c <;> simp at * <;> omega
  · simp [N,M₈,M₇,M₆,M₅,M₄,hne]
  · simp [N,M₈,M₇,M₆,M₅,M₄,M₃,M₂,M₁,Ne.symm hne,tripleCode]
    omega
  · simp [N,M₈,M₇,M₆,M₅,M₄,M₃,M₂,M₁,hz]
  · simp [N,M₈,M₇,M₆,M₅,M₄,M₃,M₂,M₁,tripleCode]
    omega
  · simp [N,M₈,M₇,M₆,M₅,M₄,M₃,M₂,M₁]
  · simp [N,M₈,M₇,M₆,M₅,M₄,M₃,M₂,M₁,hr]

/-- Actual complete grouping of a valid-length raw word, reversed
token order as an efficient stack accumulation. -/
theorem packLoop_exec (r : Roles S) (raw codes : A) (hne : raw ≠ codes)
    (ts : List (Bool × Bool × Bool)) (M : Registers S A)
    (D : ℕ) (hD : 3*ts.length ≤ D)
    (hA : M.array raw = (ts.flatMap tripleBits).map Bool.toNat)
    (hz : M.scalar (r 0) = 0) (hc : M.scalar (r 1) ≤ 7)
    (hb : M.scalar (r 2) ≤ 1) (hr : M.scalar (r 3) = 3*ts.length) :
    ∃ N t, t ≤ 301*(D+10)*(ts.length+1) ∧
      RegExec (packLoop r raw codes) M N t ∧ N.array raw = [] ∧
      N.array codes = (ts.map tripleCode).reverse++M.array codes ∧
      N.scalar (r 3) = 0 := by
  induction ts generalizing M with
  | nil =>
    have hr0 : M.scalar (r 3) = 0 := by simpa using hr
    exact ⟨M,1,by simp;omega,RegExec.whileFalse hr0,by simpa using hA,by simp,hr0⟩
  | cons x ts ih =>
    have hr' : M.scalar (r 3) = (ts.flatMap tripleBits).length+3 := by
      rw [flatMap_triple_length,hr,List.length_cons]; omega
    obtain ⟨N,n,hn,h₁,hAn,hcn,hzn,hacc,hbit,hrn⟩ :=
      packStep_exec r raw codes hne x (ts.flatMap tripleBits) M (by simpa using hA)
        hz hc hb hr'
    have hD' : 3*ts.length ≤ D := by simp at hD; omega
    have hbn : N.scalar (r 2) ≤ 1 := by rw [hbit]; cases x.2.2 <;> decide
    obtain ⟨P,m,hm,h₂,hAp,hCp,hRp⟩ :=
      ih N hD' hAn hzn (hacc ▸ tripleCode_le x) hbn (hrn.trans (flatMap_triple_length ts))
    have hp : 0 < M.scalar (r 3) := by rw [hr]; simp
    refine ⟨P,1+n+m,?_,RegExec.whileTrue hp h₁ h₂,hAp,?_ ,hRp⟩
    · have hnb : n+1 ≤ 301*(D+10) := by rw [flatMap_triple_length] at hn; omega
      rw [List.length_cons,Nat.add_assoc,Nat.mul_succ]
      omega
    · simp [hCp,hcn,List.reverse_cons,List.append_assoc]

end RegisterTokens
end TruthMines.Core.Complexity.SubexponentialSAT
