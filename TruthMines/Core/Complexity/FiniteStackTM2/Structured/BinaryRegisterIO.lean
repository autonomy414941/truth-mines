module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RawBitsToCells
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.BoundedSimulation

/-! End-to-end binary input and output for the actual compiled register
language. Arbitrary raw binary words are accepted without a unary
encoding assumption; auxiliary data are cleared at the machine boundary. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function Turing

variable {K : Type} [DecidableEq K]

def clearStackList : List K → Cmd K Bool
  | [] => .skip
  | k::ks => .seq (clear k) (clearStackList ks)

theorem clearStackList_exec (ks : List K) (S : K → List Bool)
    (B : ℕ) (hB : ∀ k ∈ ks, (S k).length ≤ B) :
    ∃ t ≤ (2*B+1)*ks.length+1,
      Exec (clearStackList ks) S (fun k => if k ∈ ks then [] else S k) t := by
  induction ks generalizing S with
  | nil => exact ⟨1, by simp, by simpa [clearStackList] using Exec.skip S⟩
  | cons k ks ih =>
      let T := update S k []
      have hT (j : K) (hj : j ∈ ks) : (T j).length ≤ B := by
        by_cases he : j = k
        · subst j; simp [T]
        · simpa [T,he] using hB j (List.mem_cons_of_mem _ hj)
      obtain ⟨t,ht,he⟩ := ih T hT
      have hf : (fun j => if j ∈ ks then [] else T j) =
          (fun j => if j ∈ k::ks then [] else S j) := by
        funext j
        by_cases h1 : j ∈ ks <;> by_cases h2 : j = k <;> simp [h1,h2,T]
      rw [hf] at he
      have h := Exec.seq (clear_exec k S) he
      refine ⟨_, ?_, h⟩
      have hk := hB k List.mem_cons_self
      rw [List.length_cons, Nat.mul_succ]
      omega

variable [Fintype K]

noncomputable def clearExcept (out : K) : Cmd K Bool :=
  clearStackList ((Finset.univ.filter fun k : K => k ≠ out).toList)

theorem clearExcept_exec (out : K) (S : K → List Bool)
    (B : ℕ) (hB : ∀ k ≠ out, (S k).length ≤ B) :
    ∃ t ≤ (2*B+1)*Fintype.card K+1,
      Exec (clearExcept out) S (fun k => if k = out then S out else []) t := by
  classical
  let ks := (Finset.univ.filter fun k : K => k ≠ out).toList
  have hk (k : K) : k ∈ ks ↔ k ≠ out := by simp [ks]
  obtain ⟨t,ht,he⟩ := clearStackList_exec ks S B (fun k h => hB k ((hk k).mp h))
  have hf : (fun k => if k ∈ ks then [] else S k) = (fun k => if k = out then S out else []) := by
    funext k
    by_cases h : k = out
    · subst k; simp [hk]
    · simp [hk,h]
  rw [hf] at he
  refine ⟨t,ht.trans ?_,he⟩
  have hlen : ks.length ≤ Fintype.card K := by
    simp only [ks, Finset.length_toList]
    exact Finset.card_le_univ _
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) _

variable {S A : Type} [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]

/-- Raw binary input is placed in an array of bits, all other data
initially empty. -/
def binaryInput (input : A) (xs : List Bool) : Registers S A :=
  ⟨fun _ => 0, fun a => if a = input then xs.map Bool.toNat else []⟩

/-- Compile a complete program from and to unrestricted binary words. -/
noncomputable def binaryRegisterCommand (p : RegCmd S A) (input output : A) :
    Cmd (RegisterStack S A) Bool :=
  .seq (encodeBitsToArray (tempReg 0) (tempReg 1) (arrayReg input))
    (.seq p.lower
      (.seq (decodeArrayToBits (arrayReg output) (tempReg 1) (tempReg 0))
        (clearExcept (tempReg 0))))

noncomputable def binaryRegisterMachine (p : RegCmd S A) (input output : A) : FinTM2 :=
  (binaryRegisterCommand p input output).machine (tempReg 0) (tempReg 0)

omit [Fintype S] [Fintype A] in
theorem binaryInput_exec (input : A) (xs : List Bool) :
    ∃ t ≤ 9*xs.length+2,
      Exec (encodeBitsToArray (K := RegisterStack S A) (tempReg 0) (tempReg 1) (arrayReg input))
        (fun k => if k = tempReg 0 then xs else []) (binaryInput (S := S) input xs).encoded t := by
  let initial : RegisterStack S A → List Bool := fun k => if k = tempReg 0 then xs else []
  obtain ⟨t,ht,he⟩ := encodeBitsToArray_exec (tempReg 0) (tempReg 1) (arrayReg input)
    (by simp [tempReg]) (by simp [tempReg,arrayReg]) (by simp [tempReg,arrayReg])
    xs initial (by simp [initial]) (by simp [initial,tempReg])
  have hf : update (update initial (tempReg 0) []) (arrayReg input)
        (bitCells xs ++ initial (arrayReg input)) = (binaryInput (S := S) input xs).encoded := by
    funext k
    rcases k with (i|i)|i
    · simp [initial,binaryInput,Registers.encoded,arrayReg,tempReg]
    · by_cases h : i = input
      · subst i; simp [initial,binaryInput,Registers.encoded,arrayReg,tempReg,bitCells]
      · simp [initial,binaryInput,Registers.encoded,arrayReg,tempReg,h,encodeCells]
    · by_cases h : i = 0 <;> simp [initial,Registers.encoded,arrayReg,tempReg,h]
  exact ⟨t,ht,hf ▸ he⟩

theorem binaryOutput_exec (output : A) (ys : List Bool) (N : Registers S A)
    (hN : N.array output = ys.map Bool.toNat) :
    ∃ t ≤ 7*ys.length+3+(2*N.dataSize+1)*Fintype.card (RegisterStack S A),
      Exec (.seq (decodeArrayToBits (arrayReg output) (tempReg 1) (tempReg 0))
          (clearExcept (tempReg 0))) N.encoded
        (fun k => if k = tempReg 0 then ys else []) t := by
  obtain ⟨n,hn,h₁⟩ := decodeArrayToBits_exec (arrayReg output) (tempReg 1) (tempReg 0)
    (by simp [arrayReg,tempReg]) (by simp [arrayReg,tempReg]) (by simp [tempReg])
    ys N.encoded (by simp [bitCells,hN]) (by simp)
  let T := update (update N.encoded (arrayReg output) []) (tempReg 0) ys
  have h₁' : Exec (decodeArrayToBits (arrayReg output) (tempReg 1) (tempReg 0)) N.encoded T n := by
    simpa [T] using h₁
  have hB (k : RegisterStack S A) (hk : k ≠ tempReg 0) : (T k).length ≤ N.dataSize := by
    rw [show T k = (update N.encoded (arrayReg output) []) k by simp [T,hk]]
    by_cases h : k = arrayReg output
    · simp [h]
    · rw [update_of_ne h]
      rcases k with (i|i)|i
      · exact (by simpa [Registers.encoded] using N.sizeBound_dataSize.1 i)
      · exact N.sizeBound_dataSize.2 i
      · simp [Registers.encoded]
  obtain ⟨m,hm,h₂⟩ := clearExcept_exec (tempReg 0) T N.dataSize hB
  rw [show T (tempReg 0) = ys by simp [T]] at h₂
  exact ⟨n+m, by omega, Exec.seq h₁' h₂⟩

/-- Actual uniform binary TM2 simulation, counting the bit input/output
and the final cleanup. The program does not depend on the size bound,
the running time, or the input. -/
theorem BinaryRegister_outputs {p : RegCmd S A} {input output : A}
    {xs ys : List Bool} {N : Registers S A} {t : ℕ}
    (h : RegExec p (binaryInput input xs) N t) (hy : N.array output = ys.map Bool.toNat) :
    ∃ n ≤ 9*xs.length+7*ys.length+6+t+(2*N.dataSize+1)*Fintype.card (RegisterStack S A),
      Nonempty (TM2OutputsInTime (binaryRegisterMachine p input output) xs (some ys) n) := by
  obtain ⟨a,ha,h₁⟩ := binaryInput_exec (S := S) input xs
  obtain ⟨b,hb,h₂⟩ := binaryOutput_exec output ys N hy
  obtain ⟨c,hc,h₃⟩ := h.compile
  have he := Exec.seq h₁ (Exec.seq h₃ h₂)
  exact ⟨_,by omega,he.outputsInTime⟩

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
