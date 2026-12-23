module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.Complexity.CookLevin.CNF

/-!
# Reusable finite-stack `TM2` subroutines and complexity-class closure theorems

Builds directly on `TruthMines.Core.Complexity.FiniteStackTM2` (`revTransferStmt`,
`dupRevTransferStmt`, `pushConstStmt`, `compFinStackTM2`, `outLenPoly`) and Mathlib's
`Turing.TM2`:

- `clearStackStmt` / `clearStack_evals`,
- `bitsToNatLSB` / `natToBitsLSB`, `binIncFixed` / `binIncFixed_evals`,
  `binIncUnbounded` / `binIncUnb_evals`,
- `idFinStackTM2` and `constFinStackTM2`,
- `decodeTokensOpt` / `decodeTokensFinStackTM2` and `encodeTokensFinStackTM2`,
- `fstFinStackTM2` and `InP.to_inNP`,
- `mapFstFinStackTM2`, `hornerUnaryFinStackTM2`, `checkWitLenTagFinStackTM2`,
  `guardFinStackTM2`, and `InNP.of_reducible`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.CookLevin

open Computability Turing StateTransition
open TruthMines.Core.Complexity.FiniteStackTM2

/-! ### `clearStack` subroutine -/

/-- Pop all elements from stack `k_src` until empty, then jump to `nextLbl`. -/
def clearStackStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src : K) (getOpt : σ → Option (Γ k_src)) (setOpt : σ → Option (Γ k_src) → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v x)
    (.branch (fun v => (getOpt v).isSome)
      (.load (fun v => setOpt v none) (.goto fun _ => lbl))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma clearStack_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (k_src : K)
    (getOpt : σ → Option (Γ k_src)) (setOpt : σ → Option (Γ k_src) → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = clearStackStmt k_src getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v, Function.update S k_src []⟩
  | [], v, S, hv0, hS => by
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, clearStackStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        List.tail_nil, hv_eq, hv0, Option.isSome_none, Bool.cond_false]
  | x :: rest, v, S, hv0, hS => by
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      have hstep : Turing.TM2.step M ⟨some lbl, v, S⟩ =
          some ⟨some lbl, v, Function.update S k_src rest⟩ := by
        simp only [Turing.TM2.step, hM, clearStackStmt, Turing.TM2.stepAux, hS, List.head?_cons,
          List.tail_cons, hget_set, Option.isSome_some, Bool.cond_true, hset_set, hv_eq]
      rw [hstep]
      have hres := clearStack_evals M k_src getOpt setOpt hget_set hset_set hset_get
        lbl nextLbl hM rest v (Function.update S k_src rest) hv0 (Function.update_self ..)
      rw [Function.update_idem] at hres; exact hres

/-! ### LSB-first binary numbers and increment subroutines -/

/-- Interpret an LSB-first bit list as a natural number. -/
def bitsToNatLSB : List Bool → ℕ
  | [] => 0
  | false :: rest => 2 * bitsToNatLSB rest
  | true :: rest => 2 * bitsToNatLSB rest + 1

/-- Standard fixed-width `B`-bit LSB-first binary representation of `n`. -/
def natToBitsLSB : ℕ → ℕ → List Bool
  | 0, _ => []
  | B + 1, n => (n % 2 == 1) :: natToBitsLSB B (n / 2)

@[simp]
lemma natToBitsLSB_length (B n : ℕ) : (natToBitsLSB B n).length = B := by
  induction B generalizing n with
  | zero => rfl
  | succ B ih => simp [natToBitsLSB, ih]

lemma natToBitsLSB_zero (B : ℕ) : natToBitsLSB B 0 = List.replicate B false := by
  induction B with
  | zero => rfl
  | succ B ih => simp [natToBitsLSB, ih, List.replicate_succ]

lemma bitsToNatLSB_natToBitsLSB {B n : ℕ} (hn : n < 2 ^ B) :
    bitsToNatLSB (natToBitsLSB B n) = n := by
  induction B generalizing n with
  | zero => simp at hn; subst hn; rfl
  | succ B ih =>
      have hdiv : n / 2 < 2 ^ B := by rw [Nat.pow_succ] at hn; omega
      have hrec := ih hdiv
      by_cases hmod : n % 2 = 1
      · have hbeq : (n % 2 == 1) = true := by simp [hmod]
        simp [natToBitsLSB, hbeq, bitsToNatLSB, hrec]; omega
      · have hbeq : (n % 2 == 1) = false := by simp; omega
        simp [natToBitsLSB, hbeq, bitsToNatLSB, hrec]; omega

lemma bitsToNatLSB_lt (bs : List Bool) : bitsToNatLSB bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNatLSB]
  | cons b rest ih => cases b <;> simp [bitsToNatLSB, Nat.pow_succ] <;> omega

lemma bitsToNatLSB_append (a b : List Bool) :
    bitsToNatLSB (a ++ b) = bitsToNatLSB a + 2 ^ a.length * bitsToNatLSB b := by
  induction a with
  | nil => simp [bitsToNatLSB]
  | cons x rest ih =>
      cases x <;> simp only [List.cons_append, bitsToNatLSB, ih, List.length_cons, Nat.pow_succ]
      · rw [Nat.mul_add, Nat.mul_comm (2 ^ rest.length) 2, Nat.mul_assoc]
      · rw [Nat.mul_add, Nat.mul_comm (2 ^ rest.length) 2, Nat.mul_assoc]; omega

lemma bitsToNatLSB_replicate_false (B : ℕ) : bitsToNatLSB (List.replicate B false) = 0 := by
  induction B with
  | zero => rfl
  | succ B ih => simp [List.replicate_succ, bitsToNatLSB, ih]

lemma bitsToNatLSB_replicate_true (B : ℕ) : bitsToNatLSB (List.replicate B true) = 2 ^ B - 1 := by
  induction B with
  | zero => rfl
  | succ B ih =>
      have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      simp [List.replicate_succ, bitsToNatLSB, ih, Nat.pow_succ]; omega

lemma natToBitsLSB_bitsToNatLSB (bs : List Bool) :
    natToBitsLSB bs.length (bitsToNatLSB bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      cases b with
      | false =>
          have h1 : (2 * bitsToNatLSB rest) % 2 = 0 := by omega
          have h2 : (2 * bitsToNatLSB rest) / 2 = bitsToNatLSB rest := by omega
          simp [bitsToNatLSB, natToBitsLSB, h1, h2, ih]
      | true =>
          have h1 : (2 * bitsToNatLSB rest + 1) % 2 = 1 := by omega
          have h2 : (2 * bitsToNatLSB rest + 1) / 2 = bitsToNatLSB rest := by omega
          simp [bitsToNatLSB, natToBitsLSB, h1, h2, ih]

lemma bitsToNatLSB_encodeNat (n : ℕ) : bitsToNatLSB (encodeNat n) = n := by
  have hpos : ∀ p : PosNum, bitsToNatLSB (encodePosNum p) = (p : ℕ) := by
    intro p
    induction p with
    | one => rfl
    | bit0 q ih => simp [encodePosNum, bitsToNatLSB, ih, PosNum.cast_bit0]; omega
    | bit1 q ih => simp [encodePosNum, bitsToNatLSB, ih, PosNum.cast_bit1]; omega
  change bitsToNatLSB (encodeNum (n : Num)) = n
  have hgo : ∀ m : Num, bitsToNatLSB (encodeNum m) = (m : ℕ) := fun m => by
    cases m with
    | zero => rfl
    | pos p => exact hpos p
  simpa using hgo (n : Num)

lemma encodeNat_eq_append_true_of_lt {B n : ℕ} (hn : n < 2 ^ B) :
    encodeNat (n + 2 ^ B) = natToBitsLSB B n ++ [true] := by
  have hcanon : isCanonBits (natToBitsLSB B n ++ [true]) = true := isCanonBits_append_true _
  have hval : bitsToNatLSB (natToBitsLSB B n ++ [true]) = n + 2 ^ B := by
    rw [bitsToNatLSB_append, bitsToNatLSB_natToBitsLSB hn, natToBitsLSB_length]
    simp [bitsToNatLSB]
  have hdec : decodeNat (natToBitsLSB B n ++ [true]) = n + 2 ^ B := by
    have h1 := bitsToNatLSB_encodeNat (decodeNat (natToBitsLSB B n ++ [true]))
    rw [encodeNat_decodeNat_of_isCanon hcanon, hval] at h1
    exact h1.symm
  rw [← hdec, encodeNat_decodeNat_of_isCanon hcanon]

/-- Fixed-width LSB-first binary increment returning `(newBits, carryOut)`. -/
def binIncFixed : List Bool → List Bool × Bool
  | [] => ([], true)
  | false :: rest => (true :: rest, false)
  | true :: rest =>
      let p := binIncFixed rest
      (false :: p.1, p.2)

@[simp]
lemma binIncFixed_length (xs : List Bool) : (binIncFixed xs).1.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [binIncFixed, ih]

lemma binIncFixed_spec (xs : List Bool) :
    bitsToNatLSB (binIncFixed xs).1 + (if (binIncFixed xs).2 then 2 ^ xs.length else 0) =
      bitsToNatLSB xs + 1 := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      cases b with
      | false => simp [binIncFixed, bitsToNatLSB]
      | true =>
          simp only [binIncFixed, bitsToNatLSB, List.length_cons, Nat.pow_succ]
          by_cases hc : (binIncFixed rest).2 = true
          · simp only [hc, ↓reduceIte] at ih ⊢; omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ih ⊢; omega

lemma binIncFixed_natToBitsLSB {B n : ℕ} (hn : n < 2 ^ B) :
    binIncFixed (natToBitsLSB B n) =
      (if n + 1 < 2 ^ B then (natToBitsLSB B (n + 1), false)
       else (natToBitsLSB B 0, true)) := by
  have hspec := binIncFixed_spec (natToBitsLSB B n)
  rw [natToBitsLSB_length, bitsToNatLSB_natToBitsLSB hn] at hspec
  have hlen : (binIncFixed (natToBitsLSB B n)).1.length = B := by simp
  by_cases hlt : n + 1 < 2 ^ B
  · simp only [hlt, ↓reduceIte]
    have hcf : (binIncFixed (natToBitsLSB B n)).2 = false := by
      cases hc : (binIncFixed (natToBitsLSB B n)).2
      · rfl
      · simp [hc] at hspec; omega
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hspec
    have heq := natToBitsLSB_bitsToNatLSB (binIncFixed (natToBitsLSB B n)).1
    rw [hlen, hspec] at heq
    exact Prod.ext heq.symm hcf
  · simp only [hlt, ↓reduceIte]
    have hct : (binIncFixed (natToBitsLSB B n)).2 = true := by
      cases hc : (binIncFixed (natToBitsLSB B n)).2
      · simp [hc] at hspec
        have := bitsToNatLSB_lt (binIncFixed (natToBitsLSB B n)).1
        rw [hlen] at this; omega
      · rfl
    simp only [hct, ↓reduceIte] at hspec
    have hz : bitsToNatLSB (binIncFixed (natToBitsLSB B n)).1 = 0 := by omega
    have heq := natToBitsLSB_bitsToNatLSB (binIncFixed (natToBitsLSB B n)).1
    rw [hlen, hz] at heq
    exact Prod.ext heq.symm hct

/-- Unbounded canonical LSB-first binary increment. -/
def binIncUnbounded : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: binIncUnbounded rest

lemma binIncUnbounded_encodeNat (n : ℕ) :
    binIncUnbounded (encodeNat n) = encodeNat (n + 1) := by
  have hcanon_inc : ∀ xs : List Bool, isCanonBits xs = true →
      isCanonBits (binIncUnbounded xs) = true := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons b rest ih =>
        intro hc
        cases b with
        | false =>
            cases rest with
            | nil => simp [isCanonBits] at hc
            | cons _ _ => simpa [binIncUnbounded, isCanonBits] using hc
        | true =>
            cases rest with
            | nil => rfl
            | cons b' rs =>
                have hr : isCanonBits (b' :: rs) = true := by simpa [isCanonBits] using hc
                have := ih hr
                cases hinc : binIncUnbounded (b' :: rs) with
                | nil =>
                    cases b' <;> simp [binIncUnbounded] at hinc
                | cons _ _ =>
                    rw [hinc] at this
                    simpa [binIncUnbounded, hinc, isCanonBits] using this
  have hval : ∀ xs : List Bool, bitsToNatLSB (binIncUnbounded xs) = bitsToNatLSB xs + 1 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b rest ih => cases b <;> simp [binIncUnbounded, bitsToNatLSB, ih]; omega
  have hc := hcanon_inc (encodeNat n) (isCanonBits_encodeNat n)
  have hdec : decodeNat (binIncUnbounded (encodeNat n)) = n + 1 := by
    have := bitsToNatLSB_encodeNat (decodeNat (binIncUnbounded (encodeNat n)))
    rw [encodeNat_decodeNat_of_isCanon hc, hval, bitsToNatLSB_encodeNat] at this
    exact this.symm
  rw [← hdec, encodeNat_decodeNat_of_isCanon hc]

/-- Loop statement for fixed-width binary increment on `k_cnt` using scratch `k_tmp`. -/
def binIncFixedLoopStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_cnt k_tmp : K) (e_cnt : Γ k_cnt ≃ Bool) (e_tmp : Γ k_tmp ≃ Bool)
    (getOpt : σ → Option Bool) (setOpt : σ → Option Bool → σ)
    (setCarry : σ → Bool → σ) (lblLoop lblRestore : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_cnt (fun v o => setOpt v (o.map e_cnt))
    (.branch (fun v => (getOpt v).isSome)
      (.branch (fun v => (getOpt v).getD false)
        (.push k_tmp (fun _ => e_tmp.symm false)
          (.load (fun v => setOpt v none) (.goto fun _ => lblLoop)))
        (.push k_cnt (fun _ => e_cnt.symm true)
          (.load (fun v => setCarry (setOpt v none) false) (.goto fun _ => lblRestore))))
      (.load (fun v => setCarry (setOpt v none) true) (.goto fun _ => lblRestore)))

/-- Loop statement for unbounded binary increment on `k_cnt` using scratch `k_tmp`. -/
def binIncUnbLoopStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_cnt k_tmp : K) (e_cnt : Γ k_cnt ≃ Bool) (e_tmp : Γ k_tmp ≃ Bool)
    (getOpt : σ → Option Bool) (setOpt : σ → Option Bool → σ)
    (lblLoop lblRestore : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_cnt (fun v o => setOpt v (o.map e_cnt))
    (.branch (fun v => (getOpt v).isSome)
      (.branch (fun v => (getOpt v).getD false)
        (.push k_tmp (fun _ => e_tmp.symm false)
          (.load (fun v => setOpt v none) (.goto fun _ => lblLoop)))
        (.push k_cnt (fun _ => e_cnt.symm true)
          (.load (fun v => setOpt v none) (.goto fun _ => lblRestore))))
      (.push k_cnt (fun _ => e_cnt.symm true)
        (.load (fun v => setOpt v none) (.goto fun _ => lblRestore))))

/-- Execute `binIncFixed` on stack `k_cnt` using empty scratch stack `k_tmp`. -/
lemma binIncFixed_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (k_cnt k_tmp : K) (hne : k_cnt ≠ k_tmp)
    (e_cnt : Γ k_cnt ≃ Bool) (e_tmp : Γ k_tmp ≃ Bool)
    (getOpt : σ → Option Bool) (setOpt : σ → Option Bool → σ)
    (setCarry : σ → Bool → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (hget_carry : ∀ v c, getOpt (setCarry v c) = getOpt v)
    (lblLoop lblRestore nextLbl : Λ)
    (hML : M lblLoop = binIncFixedLoopStmt k_cnt k_tmp e_cnt e_tmp getOpt setOpt setCarry
      lblLoop lblRestore)
    (hMR : M lblRestore = revTransferStmt k_tmp k_cnt (fun x => e_cnt.symm (e_tmp x))
      (e_cnt.symm false) (fun v => (getOpt v).map e_cnt.symm)
      (fun v o => setOpt v (o.map e_cnt)) lblRestore nextLbl) :
    ∀ (xs : List Bool) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_cnt = xs.map e_cnt.symm →
      S k_tmp = [] →
      ∃ n : ℕ, n ≤ 2 * xs.length + 2 ∧
        (flip bind (Turing.TM2.step M))^[n] (some ⟨some lblLoop, v, S⟩) =
          some ⟨some nextLbl, setCarry v (binIncFixed xs).2,
            Function.update S k_cnt ((binIncFixed xs).1.map e_cnt.symm)⟩ := by
  have hloop : ∀ (xs : List Bool) (k : ℕ) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_cnt = xs.map e_cnt.symm →
      S k_tmp = List.replicate k (e_tmp.symm false) →
      ∃ (n m : ℕ), n ≤ xs.length + 1 ∧
        (flip bind (Turing.TM2.step M))^[n] (some ⟨some lblLoop, v, S⟩) =
          some ⟨some lblRestore, setCarry v (binIncFixed xs).2,
            Function.update
              (Function.update S k_cnt (((binIncFixed xs).1.drop m).map e_cnt.symm))
              k_tmp (List.replicate (k + m) (e_tmp.symm false))⟩ ∧
        (binIncFixed xs).1.take m = List.replicate m false ∧
        m ≤ (binIncFixed xs).1.length := by
    intro xs
    induction xs with
    | nil =>
        intro k v S hv0 hcnt htmp
        have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
        refine ⟨1, 0, le_rfl, ?_, rfl, Nat.zero_le _⟩
        simp only [Function.iterate_one, flip_bind_some, Turing.TM2.step, hML,
          binIncFixedLoopStmt, Turing.TM2.stepAux, hcnt, List.map_nil, List.head?_nil,
          Option.map_none, List.tail_nil, hv_eq, hv0, Option.isSome_none, cond,
          binIncFixed, List.drop_zero, Nat.add_zero]
        congr 2; funext j
        by_cases hj1 : j = k_tmp
        · subst hj1; simp [Function.update, htmp, hne.symm]
        · by_cases hj2 : j = k_cnt
          · subst hj2; simp [Function.update, hj1]
          · simp [Function.update, hj1, hj2]
    | cons b rest ih =>
        intro k v S hv0 hcnt htmp
        have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
        cases b with
        | false =>
            refine ⟨1, 0, by simp, ?_, rfl, Nat.zero_le _⟩
            simp only [Function.iterate_one, flip_bind_some, Turing.TM2.step, hML,
              binIncFixedLoopStmt, Turing.TM2.stepAux, hcnt, List.map_cons, List.head?_cons,
              Option.map_some, Equiv.apply_symm_apply, List.tail_cons, hget_set,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false, hset_set, hv_eq,
              binIncFixed, List.drop_zero, Nat.add_zero]
            congr 2; funext j
            by_cases hj1 : j = k_tmp
            · subst hj1; simp [Function.update, htmp, hne.symm]
            · by_cases hj2 : j = k_cnt
              · subst hj2; simp [Function.update, hj1]
              · simp [Function.update, hj1, hj2]
        | true =>
            let S' := Function.update (Function.update S k_cnt (rest.map e_cnt.symm))
              k_tmp (e_tmp.symm false :: List.replicate k (e_tmp.symm false))
            have hstep : Turing.TM2.step M ⟨some lblLoop, v, S⟩ = some ⟨some lblLoop, v, S'⟩ := by
              simp only [Turing.TM2.step, hML, binIncFixedLoopStmt, Turing.TM2.stepAux, hcnt,
                List.map_cons, List.head?_cons, Option.map_some, Equiv.apply_symm_apply,
                List.tail_cons, hget_set, Option.isSome_some, Option.getD_some, Bool.cond_true, hset_set,
                hv_eq]
              have htmp' : Function.update S k_cnt (rest.map e_cnt.symm) k_tmp =
                  List.replicate k (e_tmp.symm false) := by
                rw [Function.update_of_ne hne.symm, htmp]
              rw [htmp']
            have hS'_cnt : S' k_cnt = rest.map e_cnt.symm := by
              dsimp [S']; rw [Function.update_of_ne hne, Function.update_self]
            have hS'_tmp : S' k_tmp = List.replicate (k + 1) (e_tmp.symm false) := by
              dsimp [S']; rw [Function.update_self, List.replicate_succ]
            rcases ih (k + 1) v S' hv0 hS'_cnt hS'_tmp with ⟨n, m, hn, hrun, htake, hm⟩
            refine ⟨n + 1, m + 1, by simp at hn ⊢; omega, ?_, ?_, ?_⟩
            · rw [Function.iterate_succ_apply, flip_bind_some, hstep, hrun]
              congr 2
              simp only [binIncFixed, List.drop_succ_cons, show k + 1 + m = k + (m + 1) by omega]
              funext j
              by_cases hj1 : j = k_tmp
              · subst hj1; simp [Function.update]
              · by_cases hj2 : j = k_cnt
                · subst hj2; simp [Function.update, hj1]
                · simp [S', Function.update, hj1, hj2]
            · simp [binIncFixed, List.take_succ_cons, List.replicate_succ, htake]
            · simp only [binIncFixed, List.length_cons]; omega
  intro xs v S hv0 hcnt htmp
  rcases hloop xs 0 v S hv0 hcnt (by simpa using htmp) with ⟨n, m, hn, hrun, htake, hm⟩
  have hm_le : m ≤ xs.length := by simpa using hm
  let S1 := Function.update
    (Function.update S k_cnt (((binIncFixed xs).1.drop m).map e_cnt.symm))
    k_tmp (List.replicate (0 + m) (e_tmp.symm false))
  have hrev := revTransfer_evals M k_tmp k_cnt hne.symm
    (fun x => e_cnt.symm (e_tmp x)) (e_cnt.symm false)
    (fun v => (getOpt v).map e_cnt.symm)
    (fun v o => setOpt v (o.map e_cnt))
    (fun v o => by rw [hget_set, Option.map_map]; simp)
    (fun v o₁ o₂ => hset_set v _ _)
    (fun v => by simp [hset_get])
    lblRestore nextLbl hMR
    (List.replicate m (e_tmp.symm false)) (setCarry v (binIncFixed xs).2) S1
    (by rw [hget_carry, hv0, Option.map_none])
    (by simp [S1])
  have hrep_map : ((List.replicate m (e_tmp.symm false)).map
      (fun x => e_cnt.symm (e_tmp x))).reverse =
      (List.replicate m false).map e_cnt.symm := by
    simp [List.map_replicate, List.reverse_replicate]
  rw [hrep_map] at hrev
  have hjoin : (List.replicate m false).map e_cnt.symm ++ S1 k_cnt =
      (binIncFixed xs).1.map e_cnt.symm := by
    have hS1c : S1 k_cnt = ((binIncFixed xs).1.drop m).map e_cnt.symm := by
      dsimp [S1]; rw [Function.update_of_ne hne, Function.update_self]
    rw [hS1c, ← List.map_append, ← htake, List.take_append_drop]
  rw [hjoin] at hrev
  have hlen_rep : (List.replicate m (e_tmp.symm false)).length = m := List.length_replicate
  rw [hlen_rep] at hrev
  refine ⟨n + (m + 1), by omega, ?_⟩
  rw [Nat.add_comm n (m + 1), Function.iterate_add_apply, hrun, hrev]
  congr 2; funext j
  by_cases hj1 : j = k_cnt
  · subst hj1; simp [Function.update]
  · by_cases hj2 : j = k_tmp
    · subst hj2; simp [Function.update, hj1, htmp]
    · simp [S1, Function.update, hj1, hj2]

/-- Execute `binIncUnbounded` on stack `k_cnt` using empty scratch stack `k_tmp`. -/
lemma binIncUnb_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (k_cnt k_tmp : K) (hne : k_cnt ≠ k_tmp)
    (e_cnt : Γ k_cnt ≃ Bool) (e_tmp : Γ k_tmp ≃ Bool)
    (getOpt : σ → Option Bool) (setOpt : σ → Option Bool → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lblLoop lblRestore nextLbl : Λ)
    (hML : M lblLoop = binIncUnbLoopStmt k_cnt k_tmp e_cnt e_tmp getOpt setOpt
      lblLoop lblRestore)
    (hMR : M lblRestore = revTransferStmt k_tmp k_cnt (fun x => e_cnt.symm (e_tmp x))
      (e_cnt.symm false) (fun v => (getOpt v).map e_cnt.symm)
      (fun v o => setOpt v (o.map e_cnt)) lblRestore nextLbl) :
    ∀ (xs : List Bool) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_cnt = xs.map e_cnt.symm →
      S k_tmp = [] →
      ∃ n : ℕ, n ≤ 2 * xs.length + 3 ∧
        (flip bind (Turing.TM2.step M))^[n] (some ⟨some lblLoop, v, S⟩) =
          some ⟨some nextLbl, v,
            Function.update S k_cnt ((binIncUnbounded xs).map e_cnt.symm)⟩ := by
  have hloop : ∀ (xs : List Bool) (k : ℕ) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_cnt = xs.map e_cnt.symm →
      S k_tmp = List.replicate k (e_tmp.symm false) →
      ∃ (n m : ℕ), n ≤ xs.length + 1 ∧
        (flip bind (Turing.TM2.step M))^[n] (some ⟨some lblLoop, v, S⟩) =
          some ⟨some lblRestore, v,
            Function.update
              (Function.update S k_cnt (((binIncUnbounded xs).drop m).map e_cnt.symm))
              k_tmp (List.replicate (k + m) (e_tmp.symm false))⟩ ∧
        (binIncUnbounded xs).take m = List.replicate m false ∧
        m ≤ xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro k v S hv0 hcnt htmp
        have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
        refine ⟨1, 0, le_rfl, ?_, rfl, Nat.zero_le _⟩
        simp only [Function.iterate_one, flip_bind_some, Turing.TM2.step, hML,
          binIncUnbLoopStmt, Turing.TM2.stepAux, hcnt, List.map_nil, List.head?_nil,
          Option.map_none, List.tail_nil, hv_eq, hv0, Option.isSome_none, cond,
          binIncUnbounded, List.drop_zero, Nat.add_zero]
        congr 2; funext j
        by_cases hj1 : j = k_tmp
        · subst hj1; simp [Function.update, htmp, hne.symm]
        · by_cases hj2 : j = k_cnt
          · subst hj2; simp [Function.update, hj1]
          · simp [Function.update, hj1, hj2]
    | cons b rest ih =>
        intro k v S hv0 hcnt htmp
        have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
        cases b with
        | false =>
            refine ⟨1, 0, by simp, ?_, rfl, Nat.zero_le _⟩
            simp only [Function.iterate_one, flip_bind_some, Turing.TM2.step, hML,
              binIncUnbLoopStmt, Turing.TM2.stepAux, hcnt, List.map_cons, List.head?_cons,
              Option.map_some, Equiv.apply_symm_apply, List.tail_cons, hget_set,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false, hset_set, hv_eq,
              binIncUnbounded, List.drop_zero, Nat.add_zero]
            congr 2; funext j
            by_cases hj1 : j = k_tmp
            · subst hj1; simp [Function.update, htmp, hne.symm]
            · by_cases hj2 : j = k_cnt
              · subst hj2; simp [Function.update, hj1]
              · simp [Function.update, hj1, hj2]
        | true =>
            let S' := Function.update (Function.update S k_cnt (rest.map e_cnt.symm))
              k_tmp (e_tmp.symm false :: List.replicate k (e_tmp.symm false))
            have hstep : Turing.TM2.step M ⟨some lblLoop, v, S⟩ = some ⟨some lblLoop, v, S'⟩ := by
              simp only [Turing.TM2.step, hML, binIncUnbLoopStmt, Turing.TM2.stepAux, hcnt,
                List.map_cons, List.head?_cons, Option.map_some, Equiv.apply_symm_apply,
                List.tail_cons, hget_set, Option.isSome_some, Option.getD_some, Bool.cond_true, hset_set,
                hv_eq]
              have htmp' : Function.update S k_cnt (rest.map e_cnt.symm) k_tmp =
                  List.replicate k (e_tmp.symm false) := by
                rw [Function.update_of_ne hne.symm, htmp]
              rw [htmp']
            have hS'_cnt : S' k_cnt = rest.map e_cnt.symm := by
              dsimp [S']; rw [Function.update_of_ne hne, Function.update_self]
            have hS'_tmp : S' k_tmp = List.replicate (k + 1) (e_tmp.symm false) := by
              dsimp [S']; rw [Function.update_self, List.replicate_succ]
            rcases ih (k + 1) v S' hv0 hS'_cnt hS'_tmp with ⟨n, m, hn, hrun, htake, hm⟩
            refine ⟨n + 1, m + 1, by simp at hn ⊢; omega, ?_, ?_, by simp; omega⟩
            · rw [Function.iterate_succ_apply, flip_bind_some, hstep, hrun]
              congr 2
              simp only [binIncUnbounded, List.drop_succ_cons, show k + 1 + m = k + (m + 1) by omega]
              funext j
              by_cases hj1 : j = k_tmp
              · subst hj1; simp [Function.update]
              · by_cases hj2 : j = k_cnt
                · subst hj2; simp [Function.update, hj1]
                · simp [S', Function.update, hj1, hj2]
            · simp [binIncUnbounded, List.take_succ_cons, List.replicate_succ, htake]
  intro xs v S hv0 hcnt htmp
  rcases hloop xs 0 v S hv0 hcnt (by simpa using htmp) with ⟨n, m, hn, hrun, htake, hm⟩
  let S1 := Function.update
    (Function.update S k_cnt (((binIncUnbounded xs).drop m).map e_cnt.symm))
    k_tmp (List.replicate (0 + m) (e_tmp.symm false))
  have hrev := revTransfer_evals M k_tmp k_cnt hne.symm
    (fun x => e_cnt.symm (e_tmp x)) (e_cnt.symm false)
    (fun v => (getOpt v).map e_cnt.symm)
    (fun v o => setOpt v (o.map e_cnt))
    (fun v o => by rw [hget_set, Option.map_map]; simp)
    (fun v o₁ o₂ => hset_set v _ _)
    (fun v => by simp [hset_get])
    lblRestore nextLbl hMR
    (List.replicate m (e_tmp.symm false)) v S1
    (by rw [hv0, Option.map_none])
    (by simp [S1])
  have hrep_map : ((List.replicate m (e_tmp.symm false)).map
      (fun x => e_cnt.symm (e_tmp x))).reverse =
      (List.replicate m false).map e_cnt.symm := by
    simp [List.map_replicate, List.reverse_replicate]
  rw [hrep_map] at hrev
  have hjoin : (List.replicate m false).map e_cnt.symm ++ S1 k_cnt =
      (binIncUnbounded xs).map e_cnt.symm := by
    have hS1c : S1 k_cnt = ((binIncUnbounded xs).drop m).map e_cnt.symm := by
      dsimp [S1]; rw [Function.update_of_ne hne, Function.update_self]
    rw [hS1c, ← List.map_append, ← htake, List.take_append_drop]
  rw [hjoin] at hrev
  have hlen_rep : (List.replicate m (e_tmp.symm false)).length = m := List.length_replicate
  rw [hlen_rep] at hrev
  refine ⟨n + (m + 1), by omega, ?_⟩
  rw [Nat.add_comm n (m + 1), Function.iterate_add_apply, hrun, hrev]
  congr 2; funext j
  by_cases hj1 : j = k_cnt
  · subst hj1; simp [Function.update]
  · by_cases hj2 : j = k_tmp
    · subst hj2; simp [Function.update, hj1, htmp]
    · simp [S1, Function.update, hj1, hj2]

/-! ### `id` and `const` machines -/

/-- `FinStackTM2ComputableInPolyTime` for the identity map. -/
noncomputable def idFinStackTM2 {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) :
    FinStackTM2ComputableInPolyTime ea ea id where
  toTM2 := idComputableInPolyTime ea
  stkAlphabetFin _ := ‹Fintype αΓ›

inductive ConstLbl : Type | clear | push | rev | halt deriving DecidableEq
instance : Fintype ConstLbl := ⟨{.clear, .push, .rev, .halt}, fun k => by cases k <;> simp⟩

inductive ConstStk : Type | s0 | s1 | s2 deriving DecidableEq
instance : Fintype ConstStk := ⟨{.s0, .s1, .s2}, fun k => by cases k <;> simp⟩

abbrev constΓ (αΓ βΓ : Type) : ConstStk → Type
  | .s0 => αΓ
  | .s1 => βΓ
  | .s2 => βΓ

def constProg {αΓ βΓ : Type} [Inhabited βΓ] (cs : List βΓ) :
    ConstLbl → Turing.TM2.Stmt (constΓ αΓ βΓ) ConstLbl (Option αΓ × Option βΓ)
  | .clear => clearStackStmt .s0 Prod.fst (fun v o => (o, v.2)) .clear .push
  | .push => pushConstStmt .s1 cs .rev
  | .rev => revTransferStmt .s1 .s2 id default Prod.snd (fun v o => (v.1, o)) .rev .halt
  | .halt => .halt

abbrev constFinTM2 {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ]
    (cs : List βΓ) : FinTM2 where
  K := ConstStk
  k₀ := .s0
  k₁ := .s2
  Γ := constΓ αΓ βΓ
  Λ := ConstLbl
  main := .clear
  σ := Option αΓ × Option βΓ
  initialState := (none, none)
  m := constProg cs

/-- Any constant output list is computable in linear time by a finite-stack `FinTM2`. -/
noncomputable def constFinStackTM2 {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ]
    (cs : List βΓ) :
    FinStackTM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (fun _ => cs) where
  toTM2 :=
    { tm := constFinTM2 cs
      inputAlphabet := Equiv.refl αΓ
      outputAlphabet := Equiv.refl βΓ
      time := Polynomial.X + Polynomial.C (cs.length + 4)
      outputsFun := fun xs => by
        let M := constFinTM2 (αΓ := αΓ) (βΓ := βΓ) cs
        have h0 : (initList M (xs.map (Equiv.refl αΓ).invFun)).stk .s0 = xs := by
          have := initList_stk_eq M (xs.map (Equiv.refl αΓ).invFun)
          dsimp only [M, constFinTM2] at this
          simpa [List.map_id] using this
        have hp1 := clearStack_evals M.m .s0 Prod.fst (fun v o => (o, v.2))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clear .push rfl
          xs (none, none) (initList M (xs.map (Equiv.refl αΓ).invFun)).stk rfl h0
        let S1 := Function.update (initList M (xs.map (Equiv.refl αΓ).invFun)).stk .s0 []
        have hstep2 : M.step ⟨some .push, (none, none), S1⟩ =
            some ⟨some .rev, (none, none), Function.update S1 .s1 cs.reverse⟩ := by
          have h := stepAux_pushConstStmt (Γ := constΓ αΓ βΓ) (σ := Option αΓ × Option βΓ) .s1 cs ConstLbl.rev (none, none) S1
          have h1 : S1 .s1 = [] := rfl
          change some (Turing.TM2.stepAux (constProg cs ConstLbl.push) (none, none) S1) = _
          dsimp only [constProg]
          rw [h, h1, List.append_nil]
          rfl
        let S2 := Function.update S1 .s1 cs.reverse
        have hp3 := revTransfer_evals M.m .s1 .s2 (fun h => by cases h) id default Prod.snd
          (fun v o => (v.1, o)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .rev .halt rfl cs.reverse (none, none) S2 rfl rfl
        have hS2_s2 : S2 .s2 = [] := rfl
        rw [hS2_s2, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp3
        have hstk_end : Function.update (Function.update S2 .s1 []) .s2 cs =
            (haltList M (cs.map (Equiv.refl βΓ).invFun)).stk := by
          funext k; cases k <;> simp [S2, S1, M, constFinTM2, haltList, Function.update, List.map_id]
        rw [hstk_end] at hp3
        let ev1 : EvalsTo M.step (initList M (xs.map (Equiv.refl αΓ).invFun))
            (some ⟨some .push, (none, none), S1⟩) := ⟨xs.length + 1, hp1⟩
        let ev2 : EvalsTo M.step ⟨some .push, (none, none), S1⟩
            (some ⟨some .rev, (none, none), S2⟩) := ⟨1, hstep2⟩
        let ev3 : EvalsTo M.step ⟨some .rev, (none, none), S2⟩
            (some ⟨some .halt, (none, none), (haltList M (cs.map (Equiv.refl βΓ).invFun)).stk⟩) :=
          ⟨cs.length + 1, hp3⟩
        let ev4 : EvalsTo M.step
            ⟨some .halt, (none, none), (haltList M (cs.map (Equiv.refl βΓ).invFun)).stk⟩
            (some (haltList M (cs.map (Equiv.refl βΓ).invFun))) := ⟨1, rfl⟩
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, id_eq]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]
        omega }
  stkAlphabetFin
    | .s0 => ‹Fintype αΓ›
    | .s1 => ‹Fintype βΓ›
    | .s2 => ‹Fintype βΓ›


inductive TokDecStk : Type | s0 | s1 | s2 deriving DecidableEq
instance : Fintype TokDecStk := ⟨{.s0, .s1, .s2}, fun k => by cases k <;> simp⟩

abbrev tokDecΓ : TokDecStk → Type
  | .s0 => Bool
  | .s1 => Option CNFToken
  | .s2 => Option CNFToken

structure TokDecState where
  b0 : Option Bool
  b1 : Option Bool
  b2 : Option Bool
  tok : Option (Option CNFToken)
  deriving DecidableEq

instance : Fintype TokDecState :=
  Fintype.ofEquiv (Option Bool × Option Bool × Option Bool × Option (Option CNFToken))
    { toFun := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
      invFun := fun s => ⟨s.b0, s.b1, s.b2, s.tok⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

inductive TokDecLbl5 : Type | parse | err0 | err1 | rev | halt deriving DecidableEq
instance : Fintype TokDecLbl5 :=
  ⟨{.parse, .err0, .err1, .rev, .halt}, fun k => by cases k <;> simp⟩

def tokDecProg5 :
    TokDecLbl5 → Turing.TM2.Stmt tokDecΓ TokDecLbl5 TokDecState
  | .parse =>
      .pop .s0 (fun v o => { v with b0 := o })
        (.branch (fun v => v.b0.isSome)
          (.pop .s0 (fun v o => { v with b1 := o })
            (.pop .s0 (fun v o => { v with b2 := o })
              (.branch (fun v => match v.b0, v.b1, v.b2 with
                | some x0, some x1, some x2 => (CNFToken.ofBits x0 x1 x2).isSome
                | _, _, _ => false)
                (.push .s1 (fun v => match v.b0, v.b1, v.b2 with
                  | some x0, some x1, some x2 => CNFToken.ofBits x0 x1 x2
                  | _, _, _ => none)
                  (.load (fun _ => ⟨none, none, none, none⟩) (.goto fun _ => .parse)))
                (.push .s2 (fun _ => none)
                  (.load (fun _ => ⟨none, none, none, none⟩) (.goto fun _ => .err0))))))
          (.load (fun _ => ⟨none, none, none, none⟩) (.goto fun _ => .rev)))
  | .err0 =>
      clearStackStmt .s0 (fun v => v.b0) (fun v o => { v with b0 := o }) .err0 .err1
  | .err1 =>
      clearStackStmt .s1 (fun v => v.tok) (fun v o => { v with tok := o }) .err1 .halt
  | .rev =>
      revTransferStmt .s1 .s2 id none (fun v => v.tok) (fun v o => { v with tok := o }) .rev .halt
  | .halt => .halt

abbrev tokDecFinTM2_5 : FinTM2 where
  K := TokDecStk
  k₀ := .s0
  k₁ := .s2
  Γ := tokDecΓ
  Λ := TokDecLbl5
  main := .parse
  σ := TokDecState
  initialState := ⟨none, none, none, none⟩
  m := tokDecProg5

/-- Decode a bitstring into `List (Option CNFToken)`: returns `ts.map some` when
`decodeTokens s = some ts`, and `[none]` otherwise. -/
def decodeTokensOpt (s : List Bool) : List (Option CNFToken) :=
  match decodeTokens s with
  | some ts => ts.map some
  | none => [none]

lemma decodeTokensOpt_encodeTokens (ts : List CNFToken) :
    decodeTokensOpt (encodeTokens ts) = ts.map some := by
  simp [decodeTokensOpt]

lemma decodeTokensOpt_eq_map_some_iff {s : List Bool} {ts : List CNFToken} :
    decodeTokensOpt s = ts.map some ↔ decodeTokens s = some ts := by
  unfold decodeTokensOpt
  cases hd : decodeTokens s with
  | none =>
      cases ts <;> simp
  | some ts' =>
      simp only [Option.some.injEq]
      constructor
      · intro h
        have hts : ts' = ts := List.map_injective_iff.mpr (Option.some_injective CNFToken) h
        rw [hts]
      · rintro rfl; rfl

private lemma decodeTokens_append_flatMap (acc : List CNFToken) (xs : List Bool) :
    decodeTokens (acc.flatMap CNFToken.toBits ++ xs) =
      (decodeTokens xs).map (acc ++ ·) := by
  induction acc with
  | nil => simp
  | cons t rs ih =>
      cases t <;> simp [CNFToken.toBits, decodeTokens, CNFToken.ofBits, ih] <;>
        cases hd : decodeTokens xs <;> simp

private lemma tokDec5_err_evals (rest : List Bool) (acc : List CNFToken)
    (S : ∀ k, List (tokDecΓ k))
    (h0 : S .s0 = rest) (h1 : S .s1 = (acc.map some).reverse) :
    let S' := Function.update S .s2 [none]
    (flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[rest.length + acc.length + 2]
        (some ⟨some .err0, ⟨none, none, none, none⟩, S'⟩) =
      some ⟨some .halt, ⟨none, none, none, none⟩, (haltList tokDecFinTM2_5 [none]).stk⟩ := by
  intro S'
  have he0 : (flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[rest.length + 1]
      (some ⟨some .err0, ⟨none, none, none, none⟩, S'⟩) =
      some ⟨some .err1, ⟨none, none, none, none⟩, Function.update S' .s0 []⟩ :=
    clearStack_evals tokDecFinTM2_5.m TokDecStk.s0
    (fun v : TokDecState => v.b0) (fun v o => { v with b0 := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    TokDecLbl5.err0 TokDecLbl5.err1 rfl rest ⟨none, none, none, none⟩ S' rfl (by simp [S', h0])
  let S1 := Function.update S' .s0 []
  have he1 : (flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[(acc.map some).reverse.length + 1]
      (some ⟨some .err1, ⟨none, none, none, none⟩, S1⟩) =
      some ⟨some .halt, ⟨none, none, none, none⟩, Function.update S1 .s1 []⟩ :=
    clearStack_evals tokDecFinTM2_5.m TokDecStk.s1
    (fun v : TokDecState => v.tok) (fun v o => { v with tok := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    TokDecLbl5.err1 TokDecLbl5.halt rfl (acc.map some).reverse ⟨none, none, none, none⟩ S1 rfl (by simp [S1, S', h1])
  have hlen : ((acc.map some).reverse).length = acc.length := by simp
  rw [hlen] at he1
  have hstk : Function.update S1 .s1 [] = (haltList tokDecFinTM2_5 [none]).stk := by
    funext k; cases k <;> simp [S1, S', tokDecFinTM2_5, haltList, Function.update]
  rw [hstk] at he1
  rw [show rest.length + acc.length + 2 = (acc.length + 1) + (rest.length + 1) by omega,
    Function.iterate_add_apply, he0, he1]

lemma tokDec5_parse_evals :
    ∀ (n : ℕ) (xs : List Bool) (acc : List CNFToken) (S : ∀ k, List (tokDecΓ k)),
      xs.length ≤ n →
      S .s0 = xs →
      S .s1 = (acc.map some).reverse →
      S .s2 = [] →
      ∃ steps : ℕ, steps ≤ acc.length + 2 * xs.length + 5 ∧
        (flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[steps] (some ⟨some .parse, ⟨none, none, none, none⟩, S⟩) =
          some ⟨some .halt, ⟨none, none, none, none⟩,
            (haltList tokDecFinTM2_5 (decodeTokensOpt (acc.flatMap CNFToken.toBits ++ xs))).stk⟩ := by
  intro n
  induction n with
  | zero =>
      intro xs acc S hle h0 h1 h2
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      subst hxs
      have hstep1 : (Turing.TM2.step tokDecFinTM2_5.m) ⟨some .parse, ⟨none, none, none, none⟩, S⟩ =
          some ⟨some .rev, ⟨none, none, none, none⟩, S⟩ := by
        change some (Turing.TM2.stepAux (tokDecProg5 .parse) ⟨none, none, none, none⟩ S) = _
        simp only [tokDecProg5, Turing.TM2.stepAux, h0, List.head?_nil, Option.isSome_none, cond, List.tail_nil]
        congr 2; funext k; cases k <;> simp [Function.update, h0]
      have hrev : (flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[(acc.map some).reverse.length + 1]
          (some ⟨some .rev, ⟨none, none, none, none⟩, S⟩) =
          some ⟨some .halt, ⟨none, none, none, none⟩,
            Function.update (Function.update S .s1 []) .s2
              (((acc.map some).reverse.map id).reverse ++ S .s2)⟩ :=
        revTransfer_evals tokDecFinTM2_5.m .s1 .s2 (by decide) id none
          (fun v : TokDecState => v.tok) (fun v o => { v with tok := o })
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .rev .halt rfl (acc.map some).reverse ⟨none, none, none, none⟩ S rfl h1
      rw [h2, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
        List.length_map] at hrev
      have hdec : decodeTokensOpt (acc.flatMap CNFToken.toBits ++ []) = acc.map some := by
        rw [decodeTokensOpt, decodeTokens_append_flatMap]; simp [decodeTokens]
      have hstk : Function.update (Function.update S .s1 []) .s2 (acc.map some) =
          (haltList tokDecFinTM2_5 (acc.map some)).stk := by
        funext k; cases k <;> simp [tokDecFinTM2_5, haltList, Function.update, h0]
      rw [hstk] at hrev
      refine ⟨(acc.length + 1) + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, flip_bind_some, hstep1, hrev, hdec]
  | succ n ih =>
      intro xs acc S hle h0 h1 h2
      match xs with
      | [] => exact ih [] acc S (by simp) h0 h1 h2
      | [b₀] =>
          have hdec : decodeTokensOpt (acc.flatMap CNFToken.toBits ++ [b₀]) = [none] := by
            rw [decodeTokensOpt, decodeTokens_append_flatMap]; simp [decodeTokens]
          let S' := Function.update (Function.update S .s0 []) .s2 [none]
          have hstep1 : (Turing.TM2.step tokDecFinTM2_5.m) ⟨some .parse, ⟨none, none, none, none⟩, S⟩ =
              some ⟨some .err0, ⟨none, none, none, none⟩, S'⟩ := by
            change some (Turing.TM2.stepAux (tokDecProg5 .parse) ⟨none, none, none, none⟩ S) = _
            simp only [tokDecProg5, Turing.TM2.stepAux, h0, List.head?_cons, Function.update_self,
              List.head?_nil, List.tail_cons, List.tail_nil, Option.isSome_some, cond]
            congr 2; funext k; cases k <;> simp [S', h2, Function.update]
          have herr := tokDec5_err_evals [] acc (Function.update S .s0 []) rfl (by simp [h1])
          refine ⟨(acc.length + 2) + 1, by simp, ?_⟩
          rw [Function.iterate_succ_apply, flip_bind_some, hstep1, hdec]
          simpa [S'] using herr
      | [b₀, b₁] =>
          have hdec : decodeTokensOpt (acc.flatMap CNFToken.toBits ++ [b₀, b₁]) = [none] := by
            rw [decodeTokensOpt, decodeTokens_append_flatMap]; simp [decodeTokens]
          let S' := Function.update (Function.update S .s0 []) .s2 [none]
          have hstep1 : (Turing.TM2.step tokDecFinTM2_5.m) ⟨some .parse, ⟨none, none, none, none⟩, S⟩ =
              some ⟨some .err0, ⟨none, none, none, none⟩, S'⟩ := by
            change some (Turing.TM2.stepAux (tokDecProg5 .parse) ⟨none, none, none, none⟩ S) = _
            simp only [tokDecProg5, Turing.TM2.stepAux, h0, List.head?_cons, Function.update_self,
              List.head?_nil, List.tail_cons, List.tail_nil, Option.isSome_some, cond]
            congr 2; funext k; cases k <;> simp [S', h2, Function.update]
          have herr := tokDec5_err_evals [] acc (Function.update S .s0 []) rfl (by simp [h1])
          refine ⟨(acc.length + 2) + 1, by simp, ?_⟩
          rw [Function.iterate_succ_apply, flip_bind_some, hstep1, hdec]
          simpa [S'] using herr
      | b₀ :: b₁ :: b₂ :: rest =>
          cases hof : CNFToken.ofBits b₀ b₁ b₂ with
          | none =>
              have hdec : decodeTokensOpt (acc.flatMap CNFToken.toBits ++ b₀ :: b₁ :: b₂ :: rest) =
                  [none] := by
                rw [decodeTokensOpt, decodeTokens_append_flatMap]; simp [decodeTokens, hof]
              let S' := Function.update (Function.update S .s0 rest) .s2 [none]
              have hstep1 : (Turing.TM2.step tokDecFinTM2_5.m) ⟨some .parse, ⟨none, none, none, none⟩, S⟩ =
                  some ⟨some .err0, ⟨none, none, none, none⟩, S'⟩ := by
                change some (Turing.TM2.stepAux (tokDecProg5 .parse) ⟨none, none, none, none⟩ S) = _
                simp only [tokDecProg5, Turing.TM2.stepAux, h0, List.head?_cons, Function.update_self,
                  List.tail_cons, Option.isSome_some, hof, Option.isSome_none, cond]
                congr 2; funext k; cases k <;> simp [S', h2, Function.update]
              have herr := tokDec5_err_evals rest acc (Function.update S .s0 rest) rfl (by simp [h1])
              refine ⟨(rest.length + acc.length + 2) + 1, by simp; omega, ?_⟩
              rw [Function.iterate_succ_apply, flip_bind_some, hstep1, hdec]
              simpa [S'] using herr
          | some t =>
              let S' := Function.update (Function.update S .s0 rest) .s1 (some t :: S .s1)
              have hstep1 : (Turing.TM2.step tokDecFinTM2_5.m) ⟨some .parse, ⟨none, none, none, none⟩, S⟩ =
                  some ⟨some .parse, ⟨none, none, none, none⟩, S'⟩ := by
                change some (Turing.TM2.stepAux (tokDecProg5 .parse) ⟨none, none, none, none⟩ S) = _
                simp only [tokDecProg5, Turing.TM2.stepAux, h0, List.head?_cons, Function.update_self,
                  List.tail_cons, Option.isSome_some, hof, cond]
                congr 2; funext k; cases k <;> simp [S', Function.update]
              have hS1 : S' .s1 = ((acc ++ [t]).map some).reverse := by
                simp [S', h1, List.reverse_cons]
              rcases ih rest (acc ++ [t]) S' (by simp at hle; omega) rfl hS1 (by simp [S', h2]) with
                ⟨steps, hst, hrun⟩
              have hassoc : (acc ++ [t]).flatMap CNFToken.toBits ++ rest =
                  acc.flatMap CNFToken.toBits ++ b₀ :: b₁ :: b₂ :: rest := by
                have ht : t.toBits = [b₀, b₁, b₂] := by
                  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [CNFToken.ofBits] at hof <;>
                    subst hof <;> rfl
                simp [List.flatMap_append, ht, List.append_assoc]
              rw [hassoc] at hrun
              refine ⟨steps + 1, by simp at hst ⊢; omega, ?_⟩
              rw [Function.iterate_succ_apply, flip_bind_some, hstep1, hrun]

/-- Linear-time `FinStackTM2` decoding a bitstring into `List (Option CNFToken)`. -/
noncomputable def decodeTokensFinStackTM2 :
    FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List (Option CNFToken) → List (Option CNFToken)) decodeTokensOpt where
  toTM2 :=
    { tm := tokDecFinTM2_5
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl (Option CNFToken)
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
      outputsFun := fun xs => by
        have h0 : (initList tokDecFinTM2_5 (xs.map (Equiv.refl Bool).invFun)).stk .s0 = xs := by
          have := initList_stk_eq tokDecFinTM2_5 (xs.map (Equiv.refl Bool).invFun)
          dsimp only [tokDecFinTM2_5] at this
          simpa [List.map_id] using this
        let hex := tokDec5_parse_evals xs.length xs [] _ le_rfl h0 rfl rfl
        have hspec := Classical.choose_spec hex
        have hst : Classical.choose hex ≤ 2 * xs.length + 5 := by
          simpa [List.length_nil, Nat.zero_add] using hspec.1
        have hrun : (flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[Classical.choose hex]
            (some (initList tokDecFinTM2_5 (xs.map (Equiv.refl Bool).invFun))) =
            some ⟨some .halt, ⟨none, none, none, none⟩,
              (haltList tokDecFinTM2_5 (decodeTokensOpt xs)).stk⟩ := by
          change (flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[Classical.choose hex]
            (some ⟨some .parse, ⟨none, none, none, none⟩,
              (initList tokDecFinTM2_5 (xs.map (Equiv.refl Bool).invFun)).stk⟩) = _
          simpa [List.flatMap_nil, List.nil_append] using hspec.2
        refine ⟨⟨Classical.choose hex + 1, ?_⟩, ?_⟩
        · rw [Nat.add_comm (Classical.choose hex) 1, Function.iterate_add_apply]
          change (flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[1]
            ((flip bind (Turing.TM2.step tokDecFinTM2_5.m))^[Classical.choose hex]
              (some (initList tokDecFinTM2_5 (xs.map (Equiv.refl Bool).invFun)))) = _
          rw [hrun]
          simp only [Function.iterate_one, flip_bind_some, haltList, tokDecFinTM2_5,
            Option.map_some, id_eq, Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl,
            List.map_id_fun]
          rfl
        · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            id_eq]
          omega }
  stkAlphabetFin
    | .s0 => inferInstance
    | .s1 => inferInstance
    | .s2 => inferInstance

inductive TokEncLbl : Type | emit | rev | halt deriving DecidableEq
instance : Fintype TokEncLbl := ⟨{.emit, .rev, .halt}, fun k => by cases k <;> simp⟩

inductive TokEncStk : Type | s0 | s1 | s2 deriving DecidableEq
instance : Fintype TokEncStk := ⟨{.s0, .s1, .s2}, fun k => by cases k <;> simp⟩

abbrev tokEncΓ : TokEncStk → Type
  | .s0 => CNFToken
  | .s1 => Bool
  | .s2 => Bool

def tokEncProg :
    TokEncLbl → Turing.TM2.Stmt tokEncΓ TokEncLbl (Option CNFToken × Option Bool)
  | .emit =>
      .pop .s0 (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.branch (fun v => match v.1 with | some .endClause => true | _ => false)
            (.push .s1 (fun _ => true) (.push .s1 (fun _ => false) (.push .s1 (fun _ => false)
              (.load (fun _ => (none, none)) (.goto fun _ => .emit)))))
            (.branch (fun v => match v.1 with | some .litPos => true | some .litNeg => true | _ => false)
              (.push .s1 (fun _ => false) (.push .s1 (fun _ => true)
                (.push .s1 (fun v => match v.1 with | some .litNeg => true | _ => false)
                  (.load (fun _ => (none, none)) (.goto fun _ => .emit)))))
              (.push .s1 (fun _ => false) (.push .s1 (fun _ => false)
                (.push .s1 (fun v => match v.1 with | some .bit1 => true | _ => false)
                  (.load (fun _ => (none, none)) (.goto fun _ => .emit)))))))
          (.load (fun _ => (none, none)) (.goto fun _ => .rev)))
  | .rev =>
      revTransferStmt .s1 .s2 id false Prod.snd (fun v o => (v.1, o)) .rev .halt
  | .halt => .halt

abbrev tokEncFinTM2 : FinTM2 where
  K := TokEncStk
  k₀ := .s0
  k₁ := .s2
  Γ := tokEncΓ
  Λ := TokEncLbl
  main := .emit
  σ := Option CNFToken × Option Bool
  initialState := (none, none)
  m := tokEncProg

lemma tokEnc_emit_evals (ts : List CNFToken) (S : ∀ k, List (tokEncΓ k))
    (h0 : S .s0 = ts) :
    (flip bind (Turing.TM2.step tokEncFinTM2.m))^[ts.length + 1] (some ⟨some .emit, (none, none), S⟩) =
      some ⟨some .rev, (none, none),
        Function.update (Function.update S .s0 []) .s1 ((encodeTokens ts).reverse ++ S .s1)⟩ := by
  induction ts generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
      have hstep : (Turing.TM2.step tokEncFinTM2.m) ⟨some .emit, (none, none), S⟩ =
          some ⟨some .rev, (none, none), S⟩ := by
        change some (Turing.TM2.stepAux (tokEncProg .emit) (none, none) S) = _
        simp only [tokEncProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k <;> simp [Function.update, h0]
      change (Turing.TM2.step tokEncFinTM2.m) ⟨some .emit, (none, none), S⟩ = _
      rw [hstep]
      congr 2; funext k; cases k <;> simp [encodeTokens, Function.update, h0]
  | cons t rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      let S' := Function.update (Function.update S .s0 rest) .s1 (t.toBits.reverse ++ S .s1)
      have hstep : (Turing.TM2.step tokEncFinTM2.m) ⟨some .emit, (none, none), S⟩ =
          some ⟨some .emit, (none, none), S'⟩ := by
        change some (Turing.TM2.stepAux (tokEncProg .emit) (none, none) S) = _
        cases t <;> simp [tokEncProg, Turing.TM2.stepAux, h0, CNFToken.toBits, S', Function.update]
      rw [hstep, ih S' rfl]
      congr 2; funext k
      cases k <;> simp [S', Function.update, encodeTokens, List.reverse_append, List.append_assoc]

/-- Linear-time `FinStackTM2` encoding `List CNFToken` into its 3-bit stream. -/
noncomputable def encodeTokensFinStackTM2 :
    FinStackTM2ComputableInPolyTime (id : List CNFToken → List CNFToken)
      (id : List Bool → List Bool) encodeTokens where
  toTM2 :=
    { tm := tokEncFinTM2
      inputAlphabet := Equiv.refl CNFToken
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 4 * Polynomial.X + Polynomial.C 3
      outputsFun := fun ts => by
        have h0 : (initList tokEncFinTM2 (ts.map (Equiv.refl CNFToken).invFun)).stk .s0 = ts := by
          have := initList_stk_eq tokEncFinTM2 (ts.map (Equiv.refl CNFToken).invFun)
          dsimp only [tokEncFinTM2] at this
          simpa [List.map_id] using this
        have hp1 := tokEnc_emit_evals ts _ h0
        have h1_empty : (initList tokEncFinTM2 (ts.map (Equiv.refl CNFToken).invFun)).stk .s1 = [] := rfl
        rw [h1_empty, List.append_nil] at hp1
        let S1 := Function.update
          (Function.update (initList tokEncFinTM2 (ts.map (Equiv.refl CNFToken).invFun)).stk .s0 [])
          .s1 (encodeTokens ts).reverse
        have hp2 : (flip bind (Turing.TM2.step tokEncFinTM2.m))^[(encodeTokens ts).reverse.length + 1]
            (some ⟨some .rev, (none, none), S1⟩) =
            some ⟨some .halt, (none, none),
              Function.update (Function.update S1 .s1 []) .s2
                (((encodeTokens ts).reverse.map id).reverse ++ S1 .s2)⟩ :=
          revTransfer_evals tokEncFinTM2.m .s1 .s2 (by decide) id false
          Prod.snd (fun v o => (v.1, o)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .rev .halt rfl (encodeTokens ts).reverse (none, none) S1 rfl rfl
        have hS1_s2 : S1 .s2 = [] := rfl
        have hlen_enc_all : ∀ l : List CNFToken, (encodeTokens l).length = 3 * l.length := by
          intro l
          induction l with
          | nil => rfl
          | cons t rs ih =>
              change (t.toBits ++ encodeTokens rs).length = 3 * (rs.length + 1)
              rw [List.length_append, ih]
              have ht : t.toBits.length = 3 := by cases t <;> rfl
              omega
        have hlen_enc : (encodeTokens ts).length = 3 * ts.length := hlen_enc_all ts
        rw [hS1_s2, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
          hlen_enc] at hp2
        have hstk_end : Function.update (Function.update S1 .s1 []) .s2 (encodeTokens ts) =
            (haltList tokEncFinTM2 ((encodeTokens ts).map (Equiv.refl Bool).invFun)).stk := by
          funext k; cases k <;> simp [S1, tokEncFinTM2, haltList, Function.update, List.map_id]
        rw [hstk_end] at hp2
        let ev1 : EvalsTo (Turing.TM2.step tokEncFinTM2.m)
            (initList tokEncFinTM2 (ts.map (Equiv.refl CNFToken).invFun))
            (some ⟨some .rev, (none, none), S1⟩) := ⟨ts.length + 1, hp1⟩
        let ev2 : EvalsTo (Turing.TM2.step tokEncFinTM2.m) ⟨some .rev, (none, none), S1⟩
            (some ⟨some .halt, (none, none),
              (haltList tokEncFinTM2 ((encodeTokens ts).map (Equiv.refl Bool).invFun)).stk⟩) :=
          ⟨3 * ts.length + 1, hp2⟩
        let ev3 : EvalsTo (Turing.TM2.step tokEncFinTM2.m)
            ⟨some .halt, (none, none),
              (haltList tokEncFinTM2 ((encodeTokens ts).map (Equiv.refl Bool).invFun)).stk⟩
            (some (haltList tokEncFinTM2 ((encodeTokens ts).map (Equiv.refl Bool).invFun))) :=
          ⟨1, rfl⟩
        refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          id_eq]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
        omega }
  stkAlphabetFin
    | .s0 => inferInstance
    | .s1 => inferInstance
    | .s2 => inferInstance

end TruthMines.Core.Complexity.CookLevin
