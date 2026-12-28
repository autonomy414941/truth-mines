module

public import TruthMines.Results.FixedWidthSubexponentialSAT.CompleteRun

/-! Actual symbol-step time on the ordinary deterministic finite
alphabet Mathlib TM2, including input conversion and cleanup. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 1024

namespace TruthMines.Results.FixedWidthSubexponentialSAT

open TruthMines.Core.Complexity
open SubexponentialSAT SubexponentialSAT.FrontMachine
open SubexponentialSAT.BoundedLanguage.Expression SubexponentialSAT.LeafRegisters
open FiniteStackTM2.Structured
open Finset

noncomputable def compiledBinaryMachine (p : Stmt Scalar Buffer) (a k : ℕ) : BinaryMachine where
  machine := binaryLengthRegisterMachine (completeProgram p a k).compile input output (.inl (inputLength p))
  finiteAlphabets := fun _ => by change Fintype Bool; infer_instance
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

theorem binaryLength_size {S A : Type} [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (input : A) (len : S) (xs : List Bool) :
    (binaryInputWithLength input len xs).SizeBound (2*xs.length) := by
  constructor
  · intro r
    by_cases hr : r=len
    · subst r; simp [binaryInputWithLength]; omega
    · rw [binaryInputWithLength,Registers.scalar_set_ne _ hr]
      exact Nat.zero_le _
  · intro a
    by_cases ha : a=input
    · subst a
      have hv : ∀ n∈xs.map Bool.toNat,n≤1 := by
        intro n hn
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hn
        cases b <;> decide
      have h := encodeCells_length_le_of_all_le (xs.map Bool.toNat) 1 hv
      simpa [binaryInputWithLength,binaryInput] using h
    · simp [binaryInputWithLength,binaryInput,ha,encodeCells]

theorem dataSize_le {S A : Type} [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    {M : Registers S A} {B : ℕ} (h : M.SizeBound B) : M.dataSize≤B := by
  unfold Registers.dataSize
  exact max_le (Finset.sup_le fun r _ => h.1 r) (Finset.sup_le fun a _ => h.2 a)

theorem compiled_run_bound {p : Stmt Scalar Buffer} {a k B t : ℕ} {xs : List Bool}
    {N : Registers (S p) A} {b : Bool}
    (h : MixedMachine.Run B (completeProgram p a k) (binaryInputWithLength input (inputLength p) xs) N t)
    (hOut : N.array output=[b.toNat]) :
    ∃ v,v≤17*xs.length+16+t+
      (2*(2*xs.length+t)+1)*Fintype.card (RegisterStack (S p⊕Fin 5) A) ∧
      Nonempty (Turing.TM2OutputsInTime (compiledBinaryMachine p a k).machine
        (xs.map (compiledBinaryMachine p a k).inputAlphabet) (some [(compiledBinaryMachine p a k).outputAlphabet b]) v) := by
  obtain ⟨u,hu,hReg⟩ := h.compile_correct
  have hInitial : (RegisterBinary.liftState (binaryInputWithLength input (inputLength p) xs)).SizeBound (2*xs.length) := by
    rw [MixedMachine.binaryInputWithLength_lift]
    exact binaryLength_size _ _ _
  have hD := (dataSize_le (hReg.storage_bound hInitial)).trans (Nat.add_le_add_left hu _)
  obtain ⟨v,hv,hV⟩ := h.binaryLength_outputs (ys:=[b]) (by simpa using hOut)
  refine ⟨v,hv.trans ?_,?_⟩
  · simp only [List.length_singleton,Nat.mul_one]
    have hh := Nat.mul_le_mul_right (Fintype.card (RegisterStack (S p⊕Fin 5) A)) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hD) 1)
    omega
  · change Nonempty (Turing.TM2OutputsInTime
      (binaryLengthRegisterMachine (completeProgram p a k).compile input output (.inl (inputLength p))) (xs.map id) (some [b]) v)
    exact (List.map_id xs).symm ▸ hV

theorem symbolBound {k C e K t v : ℕ} {ε : ℝ} (hε : 0<ε) (xs : List Bool)
    (ht : (t:ℝ)≤(C:ℝ)*((xs.length:ℝ)+1)^e*Real.exp (ε*variableCount k xs))
    (hv : v≤17*xs.length+16+t+(2*(2*xs.length+t)+1)*K) :
    (v:ℝ)≤(↑(33+5*K+(1+2*K)*C):ℝ)*((xs.length:ℝ)+1)^(max e 1)*Real.exp (ε*variableCount k xs) := by
  let n := xs.length
  let X := Real.exp (ε*variableCount k xs)
  let Y := ((n:ℝ)+1)^(max e 1)*X
  have hX : 1≤X := Real.one_le_exp (by positivity)
  have hBase : (1:ℝ)≤(n:ℝ)+1 := by linarith [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  have hP : ((n:ℝ)+1)^e≤((n:ℝ)+1)^(max e 1) := pow_le_pow_right₀ hBase (le_max_left _ _)
  have hP1 : (n:ℝ)+1≤((n:ℝ)+1)^(max e 1) := by
    conv_lhs => rw [← pow_one ((n:ℝ)+1)]
    exact pow_le_pow_right₀ hBase (le_max_right _ _)
  have hNY : (n:ℝ)+1≤Y := hP1.trans (by
    calc
      _ = ((n:ℝ)+1)^(max e 1)*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity))
  have h1Y : 1≤Y := hBase.trans hNY
  have hnY : (n:ℝ)≤Y := (by linarith : (n:ℝ)≤(n:ℝ)+1).trans hNY
  have htY : (t:ℝ)≤C*Y := by
    calc
      _ ≤ (C:ℝ)*((n:ℝ)+1)^e*X := ht
      _ ≤ (C:ℝ)*((n:ℝ)+1)^(max e 1)*X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity)
      _ = _ := by unfold Y; ring
  calc
    (v:ℝ)≤(17*(n:ℝ)+16+t+(2*(2*(n:ℝ)+t)+1)*K) := by exact_mod_cast hv
    _ = (17+4*(K:ℝ))*(n:ℝ)+(16+K)+(1+2*(K:ℝ))*(t:ℝ) := by ring
    _ ≤ (17+4*(K:ℝ))*Y+(16+K)*Y+(1+2*(K:ℝ))*((C:ℝ)*Y) := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hnY (by positivity))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1Y (show 0≤(16+(K:ℝ)) by positivity)))
      (mul_le_mul_of_nonneg_left htY (by positivity))
    _ = _ := by unfold Y X n; push_cast; ring


end TruthMines.Results.FixedWidthSubexponentialSAT
