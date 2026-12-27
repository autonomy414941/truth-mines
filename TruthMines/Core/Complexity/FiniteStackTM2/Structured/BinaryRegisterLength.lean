module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.BinaryRegisterIO

/-! Raw input length is available to the register program as a
unary counter, computed by actual symbol steps. No input size
parameter is supplied to the machine externally. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function Turing

variable {K : Type} [DecidableEq K]

def countPop (src dst : K) : Cmd K Bool :=
  .loop src Option.isSome (.seq (.pop src) (.push dst true))

theorem countPop_exec (src dst : K) (hne : src ≠ dst) (xs : List Bool)
    (S : K → List Bool) (h : S src = xs) :
    Exec (countPop src dst) S
      (update (update S src []) dst (List.replicate xs.length true ++ S dst))
      (3*xs.length+1) := by
  induction xs generalizing S with
  | nil =>
    have he : update S src [] = S := by rw [← h,update_eq_self]
    simpa [countPop,he,h] using (Exec.loopFalse (k := src) (p := .seq (.pop src) (.push dst true))
      (test := Option.isSome) (S := S) (by simp [h]))
  | cons b xs ih =>
    let T := update S src xs
    let U := update T dst (true::S dst)
    have h₁ : Exec (.pop src) S T 1 := by simpa [T,h] using Exec.pop src S
    have h₂ : Exec (.push dst true) T U 1 := by
      simpa [T,U,Ne.symm hne] using Exec.push dst true T
    have hu : U src = xs := by simp [U,T,hne]
    have hh := ih U hu
    have he : update (update U src []) dst (List.replicate xs.length true ++ U dst) =
        update (update S src []) dst (List.replicate (b::xs).length true ++ S dst) := by
      funext k
      by_cases hk : k = dst
      · subst k
        simp [U,List.replicate_succ]
        calc
          _ = (List.replicate xs.length true ++ List.replicate 1 true) ++ S dst := by simp [List.append_assoc]
          _ = _ := by rw [← List.replicate_add]; simp [List.replicate_succ]
      · by_cases hks : k = src
        · subst k; simp [hne]
        · simp [U,T,hk,hks]
    rw [he] at hh
    have hh' := Exec.loopTrue (show (S src).head?.isSome = true by simp [h]) (Exec.seq h₁ h₂) hh
    rw [show 3*(b::xs).length+1 = 1+(1+1)+(3*xs.length+1) by simp; omega]
    exact hh'

/-- Count the raw bits, keeping the original input and restoring
the scratch stacks. -/
def rawLength (src dst buf tmp : K) : Cmd K Bool :=
  .seq (copyStack src buf tmp) (countPop buf dst)

theorem rawLength_exec (src dst buf tmp : K)
    (hsb : src ≠ buf) (hst : src ≠ tmp) (hbt : buf ≠ tmp) (hbd : buf ≠ dst)
    (xs : List Bool) (S : K → List Bool) (hs : S src = xs)
    (hb : S buf = []) (ht : S tmp = []) :
    Exec (rawLength src dst buf tmp) S
      (update S dst (List.replicate xs.length true++S dst)) (8*xs.length+3) := by
  have h₁ := copyStack_exec src buf tmp hsb hst hbt S ht
  rw [hs,hb,List.append_nil] at h₁
  let T := update S buf xs
  have h₂ := countPop_exec buf dst hbd xs T (by simp [T])
  have he : update (update T buf []) dst (List.replicate xs.length true++T dst) =
      update S dst (List.replicate xs.length true++S dst) := by
    simp [T,Ne.symm hbd]
    rw [← hb,update_eq_self]
  rw [he] at h₂
  simpa [rawLength,show 8*xs.length+3 = (5*xs.length+2)+(3*xs.length+1) by omega] using
    Exec.seq h₁ h₂

variable {S A : Type} [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]

def binaryInputWithLength (input : A) (len : S) (xs : List Bool) : Registers S A :=
  (binaryInput input xs).setScalar len xs.length

omit [Fintype S] [Fintype A] in
theorem binaryInputWithLength_exec (input : A) (len : S) (xs : List Bool) :
    ∃ t ≤ 17*xs.length+5,
      Exec (.seq (rawLength (tempReg 0) (scalarReg len) (tempReg 1) (tempReg 2))
        (encodeBitsToArray (tempReg 0) (tempReg 1) (arrayReg input)))
        (fun k => if k = tempReg 0 then xs else [])
        (binaryInputWithLength input len xs).encoded t := by
  let initial : RegisterStack S A → List Bool := fun k => if k = tempReg 0 then xs else []
  have h₁ := rawLength_exec (tempReg 0) (scalarReg len) (tempReg 1) (tempReg 2)
    (by simp [tempReg]) (by simp [tempReg]) (by simp [tempReg])
    (by simp [tempReg,scalarReg]) xs initial
    (by simp [initial]) (by simp [initial,tempReg]) (by simp [initial,tempReg])
  let T := update initial (scalarReg len) (List.replicate xs.length true)
  have h₁' : Exec (rawLength (tempReg 0) (scalarReg len) (tempReg 1) (tempReg 2))
      initial T (8*xs.length+3) := by simpa [T,initial,scalarReg,tempReg] using h₁
  obtain ⟨n,hn,h₂⟩ := encodeBitsToArray_exec (tempReg 0) (tempReg 1) (arrayReg input)
    (by simp [tempReg]) (by simp [tempReg,arrayReg]) (by simp [tempReg,arrayReg]) xs T
    (by simp [T,initial,tempReg,scalarReg]) (by simp [T,initial,tempReg,scalarReg])
  have he : update (update T (tempReg 0) []) (arrayReg input)
      (bitCells xs++T (arrayReg input)) = (binaryInputWithLength input len xs).encoded := by
    rw [binaryInputWithLength,Registers.encoded_setScalar]
    funext k
    rcases k with (i|i)|i
    · by_cases h : i = len
      · subst i; simp [T,initial,scalarReg,tempReg,arrayReg]
      · simp [T,initial,scalarReg,tempReg,arrayReg,h,binaryInput,Registers.encoded]
    · by_cases h : i = input
      · subst i; simp [T,initial,scalarReg,tempReg,arrayReg,binaryInput,bitCells,Registers.encoded]
      · simp [T,initial,scalarReg,tempReg,arrayReg,h,binaryInput,encodeCells,Registers.encoded]
    · by_cases h : i = 0 <;> simp [T,initial,scalarReg,tempReg,arrayReg,h,Registers.encoded]
  rw [he] at h₂
  exact ⟨_,by omega,Exec.seq h₁' h₂⟩

noncomputable def binaryLengthRegisterCommand (p : RegCmd S A) (input output : A) (len : S) :
    Cmd (RegisterStack S A) Bool :=
  .seq (.seq (rawLength (tempReg 0) (scalarReg len) (tempReg 1) (tempReg 2))
      (encodeBitsToArray (tempReg 0) (tempReg 1) (arrayReg input)))
    (.seq p.lower (.seq (decodeArrayToBits (arrayReg output) (tempReg 1) (tempReg 0))
      (clearExcept (tempReg 0))))

noncomputable def binaryLengthRegisterMachine (p : RegCmd S A) (input output : A) (len : S) :
    FinTM2 :=
  (binaryLengthRegisterCommand p input output len).machine (tempReg 0) (tempReg 0)

/-- Uniform end-to-end machine bound with the input length computed
as part of the actual run. -/
theorem binaryLengthRegister_outputs {p : RegCmd S A} {input output : A} {len : S}
    {xs ys : List Bool} {N : Registers S A} {t : ℕ}
    (h : RegExec p (binaryInputWithLength input len xs) N t)
    (hy : N.array output = ys.map Bool.toNat) :
    ∃ n ≤ 17*xs.length+7*ys.length+9+t+(2*N.dataSize+1)*Fintype.card (RegisterStack S A),
      Nonempty (TM2OutputsInTime (binaryLengthRegisterMachine p input output len) xs (some ys) n) := by
  obtain ⟨a,ha,h₁⟩ := binaryInputWithLength_exec input len xs
  obtain ⟨b,hb,h₂⟩ := binaryOutput_exec output ys N hy
  obtain ⟨c,hc,h₃⟩ := h.compile
  have he := Exec.seq h₁ (Exec.seq h₃ h₂)
  exact ⟨_,by omega,he.outputsInTime⟩

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
