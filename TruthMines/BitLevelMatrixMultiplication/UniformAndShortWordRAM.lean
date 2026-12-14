import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import TruthMines.BitLevelMatrixMultiplication.KroneckerWordRAM
import TruthMines.BitLevelMatrixMultiplication.MultiEntryInterference

/-!
# 2-Adic LSB Homomorphism and Straight-Line Shift-Free `StdInstr` Symbolic Compilation

Supporting 2-adic least-significant-bit homomorphism lemmas (`lsbZMod2`) and symbolic straight-line
XOR–AND circuit compilation (`TwoAdicSymState`) for branch-free `StdInstr.isTwoAdicDirect`
Word-RAM programs, used by `UnrestrictedWorkspaceAndGateElimination.lean`.
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical
open TruthMines.Core.ComputationalModels.WordRAM

/-! ## Section 2: 2-Adic LSB Homomorphism & Arbitrary-Word-Length Shift-Free Word-RAM Separation -/

/-- Least-significant-bit projection `BitVec W → ZMod 2` (`w ↦ (w.toNat : ZMod 2)`). -/
def lsbZMod2 {W : ℕ} (w : BitVec W) : ZMod 2 := (w.toNat : ZMod 2)

private lemma two_pow_cast_zmod2 {W : ℕ} (hW : 1 ≤ W) : ((2 ^ W : ℕ) : ZMod 2) = 0 := by
  rw [← Nat.sub_add_cancel hW, pow_succ, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, mul_zero]

private lemma mod_two_pow_cast_zmod2 {W : ℕ} (hW : 1 ≤ W) (m : ℕ) :
    ((m % 2 ^ W : ℕ) : ZMod 2) = (m : ZMod 2) := by
  conv_rhs => rw [← Nat.div_add_mod m (2 ^ W)]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_pow (by omega), zero_mul, zero_add]

private lemma nat_cast_zmod2_eq_testBit_zero (m : ℕ) :
    (m : ZMod 2) = if m.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero, ← ZMod.natCast_mod m 2]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · simp [h0]
  · simp [h1]

lemma lsbZMod2_one {W : ℕ} (hW : 1 ≤ W) : lsbZMod2 (1 : BitVec W) = 1 := by
  change (((1 : BitVec W).toNat : ℕ) : ZMod 2) = 1
  have h1 : (1 : BitVec W).toNat = 1 % 2 ^ W := BitVec.toNat_ofNat 1 W
  rw [h1, mod_two_pow_cast_zmod2 hW]
  simp

lemma lsbZMod2_ofNat {W : ℕ} (hW : 1 ≤ W) (c : ℕ) :
    lsbZMod2 (BitVec.ofNat W c) = (c : ZMod 2) := by
  unfold lsbZMod2
  rw [BitVec.toNat_ofNat, mod_two_pow_cast_zmod2 hW]

lemma lsbZMod2_ofInt_bit {W : ℕ} (hW : 1 ≤ W) (b : ZMod 2) :
    lsbZMod2 (BitVec.ofInt W (if b = 0 then 0 else 1)) = b := by
  fin_cases b
  · change lsbZMod2 (BitVec.ofNat W 0) = 0
    rw [lsbZMod2_ofNat hW]; simp
  · change lsbZMod2 (BitVec.ofInt W 1) = 1
    have h1 : BitVec.ofInt W (1 : Int) = BitVec.ofNat W 1 := rfl
    rw [h1, lsbZMod2_ofNat hW]; simp

lemma lsbZMod2_eq_toInt_cast {W : ℕ} (hW : 1 ≤ W) (w : BitVec W) :
    ((w.toInt : ℤ) : ZMod 2) = lsbZMod2 w := by
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs
  · simp [lsbZMod2]
  · push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_pow (by omega), sub_zero]
    rfl

lemma lsbZMod2_add {W : ℕ} (hW : 1 ≤ W) (x y : BitVec W) :
    lsbZMod2 (x + y) = lsbZMod2 x + lsbZMod2 y := by
  unfold lsbZMod2
  rw [BitVec.toNat_add, mod_two_pow_cast_zmod2 hW]
  push_cast
  rfl

lemma lsbZMod2_sub {W : ℕ} (hW : 1 ≤ W) (x y : BitVec W) :
    lsbZMod2 (x - y) = lsbZMod2 x + lsbZMod2 y := by
  have hsum : lsbZMod2 ((x - y) + y) = lsbZMod2 x := by rw [BitVec.sub_add_cancel]
  rw [lsbZMod2_add hW] at hsum
  have hadd : (lsbZMod2 (x - y) + lsbZMod2 y) + lsbZMod2 y = lsbZMod2 x + lsbZMod2 y :=
    congrArg (· + lsbZMod2 y) hsum
  have hdup : lsbZMod2 y + lsbZMod2 y = 0 := by
    generalize lsbZMod2 y = b
    fin_cases b <;> decide
  rwa [add_assoc, hdup, add_zero] at hadd

lemma lsbZMod2_mul {W : ℕ} (hW : 1 ≤ W) (x y : BitVec W) :
    lsbZMod2 (x * y) = lsbZMod2 x * lsbZMod2 y := by
  unfold lsbZMod2
  rw [BitVec.toNat_mul, mod_two_pow_cast_zmod2 hW]
  push_cast
  rfl

lemma lsbZMod2_and {W : ℕ} (x y : BitVec W) :
    lsbZMod2 (x &&& y) = lsbZMod2 x * lsbZMod2 y := by
  unfold lsbZMod2
  rw [BitVec.toNat_and, nat_cast_zmod2_eq_testBit_zero, nat_cast_zmod2_eq_testBit_zero x.toNat,
    nat_cast_zmod2_eq_testBit_zero y.toNat, Nat.testBit_and]
  cases x.toNat.testBit 0 <;> cases y.toNat.testBit 0 <;> decide

lemma lsbZMod2_xor {W : ℕ} (x y : BitVec W) :
    lsbZMod2 (x ^^^ y) = lsbZMod2 x + lsbZMod2 y := by
  unfold lsbZMod2
  rw [BitVec.toNat_xor, nat_cast_zmod2_eq_testBit_zero, nat_cast_zmod2_eq_testBit_zero x.toNat,
    nat_cast_zmod2_eq_testBit_zero y.toNat, Nat.testBit_xor]
  cases x.toNat.testBit 0 <;> cases y.toNat.testBit 0 <;> decide

lemma lsbZMod2_or {W : ℕ} (x y : BitVec W) :
    lsbZMod2 (x ||| y) = 1 + (1 + lsbZMod2 x) * (1 + lsbZMod2 y) := by
  unfold lsbZMod2
  rw [BitVec.toNat_or, nat_cast_zmod2_eq_testBit_zero, nat_cast_zmod2_eq_testBit_zero x.toNat,
    nat_cast_zmod2_eq_testBit_zero y.toNat, Nat.testBit_or]
  cases x.toNat.testBit 0 <;> cases y.toNat.testBit 0 <;> decide

/-- Direct 2-adically causal `StdInstr` subset `{one, const, add, sub, mul, bitAnd, bitOr, bitXor}`:
every full-word ring and bitwise Boolean operation without shifts, division, indirect memory
addressing, or branches. -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.StdInstr.isTwoAdicDirect :
    StdInstr → Bool
  | .one _ | .const _ _ | .add _ _ _ | .sub _ _ _
  | .mul _ _ _ | .bitAnd _ _ _ | .bitOr _ _ _ | .bitXor _ _ _ => true
  | .udiv _ _ _ | .shl _ _ _ | .shr _ _ _
  | .load _ _ | .store _ _ | .bltz _ _ | .accept | .reject => false

/-- Nonlinear 2-adic instructions `{mul, bitAnd, bitOr}` (whereas `{one, const, add, sub, bitXor}`
are `𝔽₂`-affine on LSBs and require `0` AND gates). -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.StdInstr.isNonlinearTwoAdic :
    StdInstr → Bool
  | .mul _ _ _ | .bitAnd _ _ _ | .bitOr _ _ _ => true
  | _ => false

private def affConst {I : Type} (g : ℕ) (c : ZMod 2) : SixVsSeven.Affine I g where
  const := c
  lin _ := 0
  gat _ := 0

private def affAdd {I : Type} {g : ℕ} (A B : SixVsSeven.Affine I g) : SixVsSeven.Affine I g where
  const := A.const + B.const
  lin i := A.lin i + B.lin i
  gat j := A.gat j + B.gat j

private def affWeaken {I : Type} {g : ℕ} (A : SixVsSeven.Affine I g) :
    SixVsSeven.Affine I (g + 1) where
  const := A.const
  lin := A.lin
  gat := Fin.lastCases 0 A.gat

private def affLastGate {I : Type} (g : ℕ) : SixVsSeven.Affine I (g + 1) where
  const := 0
  lin _ := 0
  gat j := if j = Fin.last g then 1 else 0

private lemma evalBelow_affConst {I : Type} [Fintype I] {g : ℕ} (c : ZMod 2)
    (x : I → ZMod 2) (b : ℕ) (v : (j : Fin g) → j.val < b → ZMod 2) :
    (affConst g c).evalBelow x b v = c := by
  simp [affConst, SixVsSeven.Affine.evalBelow]

private lemma evalBelow_affAdd {I : Type} [Fintype I] {g : ℕ}
    (A B : SixVsSeven.Affine I g) (x : I → ZMod 2) (b : ℕ)
    (v : (j : Fin g) → j.val < b → ZMod 2) :
    (affAdd A B).evalBelow x b v = A.evalBelow x b v + B.evalBelow x b v := by
  unfold affAdd SixVsSeven.Affine.evalBelow
  have hg :
      (∑ j : Fin g, if h : j.val < b then (A.gat j + B.gat j) * v j h else 0) =
        (∑ j : Fin g, if h : j.val < b then A.gat j * v j h else 0) +
          (∑ j : Fin g, if h : j.val < b then B.gat j * v j h else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < b <;> simp [hj, add_mul]
  rw [hg]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

private lemma evalBelow_affWeaken {I : Type} [Fintype I] {g : ℕ}
    (A : SixVsSeven.Affine I g) (x : I → ZMod 2) (b : ℕ) (hb : b ≤ g)
    (v : (j : Fin (g + 1)) → j.val < b → ZMod 2) :
    (affWeaken A).evalBelow x b v =
      A.evalBelow x b (fun j hj => v j.castSucc hj) := by
  unfold affWeaken SixVsSeven.Affine.evalBelow
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last g).val < b) := by simp; omega
  simp only [hlast, ↓reduceDIte, add_zero, Fin.lastCases_castSucc]
  rfl

private structure TwoAdicSymState (I : Type) where
  size : ℕ
  left : Fin size → SixVsSeven.Affine I size
  right : Fin size → SixVsSeven.Affine I size
  cell : Int → SixVsSeven.Affine I size

private abbrev TwoAdicSymState.unitCircuit {I : Type} (S : TwoAdicSymState I) :
    SixVsSeven.Circuit I Unit where
  size := S.size
  left := S.left
  right := S.right
  out _ := affConst S.size 0

private abbrev TwoAdicSymState.snocGate {I : Type} (S : TwoAdicSymState I)
    (L R : SixVsSeven.Affine I S.size)
    (dst : Int) (dstExpr : SixVsSeven.Affine I (S.size + 1)) : TwoAdicSymState I where
  size := S.size + 1
  left := Fin.lastCases (affWeaken L) (fun j => affWeaken (S.left j))
  right := Fin.lastCases (affWeaken R) (fun j => affWeaken (S.right j))
  cell a := if a = dst then dstExpr else affWeaken (S.cell a)

private lemma snocGate_gateVal {I : Type} [Fintype I] (S : TwoAdicSymState I)
    (L R : SixVsSeven.Affine I S.size) (dst : Int) (dstExpr : SixVsSeven.Affine I (S.size + 1))
    (x : I → ZMod 2) :
    (∀ r : Fin S.size,
      (S.snocGate L R dst dstExpr).unitCircuit.gateVal x r.castSucc =
        S.unitCircuit.gateVal x r) ∧
    (S.snocGate L R dst dstExpr).unitCircuit.gateVal x (Fin.last S.size) =
      L.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) *
        R.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
  let S' := S.snocGate L R dst dstExpr
  have hprev : ∀ n : ℕ, ∀ r : Fin S.size, r.val < n →
      S'.unitCircuit.gateVal x r.castSucc = S.unitCircuit.gateVal x r := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      conv_lhs => rw [SixVsSeven.Circuit.gateVal]
      conv_rhs => rw [SixVsSeven.Circuit.gateVal]
      have hL : S'.unitCircuit.left r.castSucc = affWeaken (S.left r) := by
        dsimp [S', TwoAdicSymState.snocGate, TwoAdicSymState.unitCircuit]
        exact Fin.lastCases_castSucc r
      have hR : S'.unitCircuit.right r.castSucc = affWeaken (S.right r) := by
        dsimp [S', TwoAdicSymState.snocGate, TwoAdicSymState.unitCircuit]
        exact Fin.lastCases_castSucc r
      rw [hL, hR, Fin.val_castSucc, evalBelow_affWeaken _ _ _ (le_of_lt r.isLt),
        evalBelow_affWeaken _ _ _ (le_of_lt r.isLt)]
      have heq_v :
          (fun (j : Fin S.size) (hj : j.val < r.val) => S'.unitCircuit.gateVal x j.castSucc) =
          (fun (j : Fin S.size) (hj : j.val < r.val) => S.unitCircuit.gateVal x j) := by
        funext j hj
        exact ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))
      rw [heq_v]
  have hall_prev : ∀ r : Fin S.size,
      S'.unitCircuit.gateVal x r.castSucc = S.unitCircuit.gateVal x r :=
    fun r => hprev S.size r r.isLt
  refine ⟨hall_prev, ?_⟩
  conv_lhs => rw [SixVsSeven.Circuit.gateVal]
  have hL : S'.unitCircuit.left (Fin.last S.size) = affWeaken L := by
    dsimp [S', TwoAdicSymState.snocGate, TwoAdicSymState.unitCircuit]
    exact Fin.lastCases_last
  have hR : S'.unitCircuit.right (Fin.last S.size) = affWeaken R := by
    dsimp [S', TwoAdicSymState.snocGate, TwoAdicSymState.unitCircuit]
    exact Fin.lastCases_last
  rw [hL, hR, Fin.val_last, evalBelow_affWeaken _ _ _ le_rfl, evalBelow_affWeaken _ _ _ le_rfl]
  have heq_v :
      (fun (j : Fin S.size) (_hj : j.val < S.size) => S'.unitCircuit.gateVal x j.castSucc) =
      (fun (j : Fin S.size) (_hj : j.val < S.size) => S.unitCircuit.gateVal x j) := by
    funext j _; exact hall_prev j
  rw [heq_v]

private def TwoAdicSymState.stepInstr {I : Type} (S : TwoAdicSymState I) :
    StdInstr → TwoAdicSymState I
  | .one dst =>
    { S with cell := fun a => if a = dst then affConst S.size 1 else S.cell a }
  | .const dst c =>
    { S with cell := fun a => if a = dst then affConst S.size (c : ZMod 2) else S.cell a }
  | .add dst j k | .sub dst j k | .bitXor dst j k =>
    { S with cell := fun a => if a = dst then affAdd (S.cell j) (S.cell k) else S.cell a }
  | .mul dst j k | .bitAnd dst j k =>
    S.snocGate (S.cell j) (S.cell k) dst (affLastGate S.size)
  | .bitOr dst j k =>
    S.snocGate
      (affAdd (affConst S.size 1) (S.cell j))
      (affAdd (affConst S.size 1) (S.cell k))
      dst
      (affAdd (affConst (S.size + 1) 1) (affLastGate S.size))
  | _ => S

private lemma stepInstr_size {I : Type} (S : TwoAdicSymState I) (ins : StdInstr) :
    (S.stepInstr ins).size = S.size + (if ins.isNonlinearTwoAdic then 1 else 0) := by
  cases ins <;> rfl

private lemma stepInstr_sound {I : Type} [Fintype I] {W : ℕ} (hW : 1 ≤ W)
    (S : TwoAdicSymState I) (ins : StdInstr) (hdir : ins.isTwoAdicDirect = true)
    (x : I → ZMod 2) (m m' : Int → BitVec W)
    (hstep : stepStraightLine ins m = some m')
    (hmatch : ∀ a : Int,
      (S.cell a).evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) = lsbZMod2 (m a)) :
    ∀ a : Int,
      ((S.stepInstr ins).cell a).evalBelow x (S.stepInstr ins).size
        (fun j _ => (S.stepInstr ins).unitCircuit.gateVal x j) = lsbZMod2 (m' a) := by
  have evalLast : ∀ (L R : SixVsSeven.Affine I S.size) (dst : Int)
      (dstExpr : SixVsSeven.Affine I (S.size + 1)),
      let S' := S.snocGate L R dst dstExpr
      (affLastGate (I := I) S.size).evalBelow x S'.size
        (fun j _ => S'.unitCircuit.gateVal x j) =
      L.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) *
        R.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
    intro L R dst dstExpr S'
    obtain ⟨_, hlast⟩ := snocGate_gateVal S L R dst dstExpr x
    unfold affLastGate SixVsSeven.Affine.evalBelow
    simp only [zero_add, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single (Fin.last S.size)]
    · have hlt : (Fin.last S.size).val < S.size + 1 := Nat.lt_succ_self _
      change (if h : (Fin.last S.size).val < S.size + 1 then
          (if Fin.last S.size = Fin.last S.size then (1 : ZMod 2) else 0) *
            S'.unitCircuit.gateVal x (Fin.last S.size)
        else 0) = _
      simp only [hlt, ↓reduceDIte, ↓reduceIte, one_mul]
      exact hlast
    · intro j _ hj
      by_cases hlt : j.val < S'.size <;> simp [hlt, hj]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have evalWeakenOld : ∀ (L R : SixVsSeven.Affine I S.size) (dst : Int)
      (dstExpr : SixVsSeven.Affine I (S.size + 1)) (A : SixVsSeven.Affine I S.size),
      let S' := S.snocGate L R dst dstExpr
      (affWeaken A).evalBelow x S'.size (fun j _ => S'.unitCircuit.gateVal x j) =
        A.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
    intro L R dst dstExpr A S'
    obtain ⟨hprev, _⟩ := snocGate_gateVal S L R dst dstExpr x
    unfold affWeaken SixVsSeven.Affine.evalBelow
    congr 1
    change (∑ j : Fin (S.size + 1), if h : j.val < S.size + 1 then
        Fin.lastCases 0 A.gat j * S'.unitCircuit.gateVal x j else 0) = _
    rw [Fin.sum_univ_castSucc]
    have hlast_lt : (Fin.last S.size).val < S.size + 1 := Nat.lt_succ_self _
    simp only [hlast_lt, ↓reduceDIte, Fin.lastCases_last, zero_mul, add_zero,
      Fin.lastCases_castSucc]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : j.castSucc.val < S.size + 1 := Nat.lt_succ_of_lt j.isLt
    have hj0 : j.val < S.size := j.isLt
    simp only [hj1, hj0, ↓reduceDIte]
    rw [hprev j]
  cases ins with
  | one dst =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affConst]
      exact (lsbZMod2_one hW).symm
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | const dst c =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affConst, lsbZMod2_ofNat hW]
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | add dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affAdd]
      rw [hmatch j, hmatch k, lsbZMod2_add hW]
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | sub dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affAdd]
      rw [hmatch j, hmatch k, lsbZMod2_sub hW]
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | bitXor dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affAdd]
      rw [hmatch j, hmatch k, lsbZMod2_xor]
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | mul dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp only [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte]
      rw [evalLast (S.cell j) (S.cell k) dst (affLastGate S.size), hmatch j, hmatch k,
        lsbZMod2_mul hW]
    · simp only [ha, ↓reduceIte]
      rw [evalWeakenOld (S.cell j) (S.cell k) dst (affLastGate S.size) (S.cell a), hmatch a]
  | bitAnd dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp only [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte]
      rw [evalLast (S.cell j) (S.cell k) dst (affLastGate S.size), hmatch j, hmatch k,
        lsbZMod2_and]
    · simp only [ha, ↓reduceIte]
      rw [evalWeakenOld (S.cell j) (S.cell k) dst (affLastGate S.size) (S.cell a), hmatch a]
  | bitOr dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp only [TwoAdicSymState.stepInstr]
    let L := affAdd (affConst S.size 1) (S.cell j)
    let R := affAdd (affConst S.size 1) (S.cell k)
    let E := affAdd (affConst (S.size + 1) 1) (affLastGate (I := I) S.size)
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affAdd, evalBelow_affConst]
      rw [evalLast L R dst E]
      dsimp [L, R]
      rw [evalBelow_affAdd, evalBelow_affAdd, evalBelow_affConst,
        hmatch j, hmatch k, lsbZMod2_or]
    · simp only [ha, ↓reduceIte]
      rw [evalWeakenOld L R dst E (S.cell a), hmatch a]
  | udiv _ _ _ | shl _ _ _ | shr _ _ _ | load _ _ | store _ _ | bltz _ _ | accept | reject =>
    cases hdir

private lemma fold_twoAdic_prog {I : Type} [Fintype I] {W : ℕ} (hW : 1 ≤ W)
    (P : List StdInstr) (hdir : ∀ ins ∈ P, ins.isTwoAdicDirect = true)
    (S₀ : TwoAdicSymState I) :
    ∃ S_f : TwoAdicSymState I,
      S_f.size = S₀.size + P.countP StdInstr.isNonlinearTwoAdic ∧
      ∀ (x : I → ZMod 2) (m₀ m_f : Int → BitVec W),
        runStraightLine P m₀ = some m_f →
        (∀ a : Int,
          (S₀.cell a).evalBelow x S₀.size (fun j _ => S₀.unitCircuit.gateVal x j) =
            lsbZMod2 (m₀ a)) →
        ∀ a : Int,
          (S_f.cell a).evalBelow x S_f.size (fun j _ => S_f.unitCircuit.gateVal x j) =
            lsbZMod2 (m_f a) := by
  induction P generalizing S₀ with
  | nil =>
    refine ⟨S₀, by simp, fun x m₀ m_f hrun hmatch => ?_⟩
    simp only [runStraightLine, Option.some.injEq] at hrun
    subst hrun
    exact hmatch
  | cons ins rest ih =>
    have hins : ins.isTwoAdicDirect = true := hdir ins List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.isTwoAdicDirect = true :=
      fun y hy => hdir y (List.mem_cons_of_mem _ hy)
    obtain ⟨S_f, hsz, hsound⟩ := ih hrest (S₀.stepInstr ins)
    refine ⟨S_f, ?_, ?_⟩
    · rw [hsz, stepInstr_size, List.countP_cons]
      omega
    · intro x m₀ m_f hrun hmatch
      simp only [runStraightLine] at hrun
      cases hst : stepStraightLine ins m₀ with
      | none => simp [hst] at hrun
      | some m₁ =>
        simp only [hst] at hrun
        exact hsound x m₁ m_f hrun (stepInstr_sound hW S₀ ins hins x m₀ m₁ hst hmatch)

private lemma execStd_straightLine_prefix_inv {W : ℕ} (P₀ B : List StdInstr)
    (hdir : ∀ ins ∈ B, ins.isTwoAdicDirect = true) :
    ∀ (t : ℕ) (m : Int → BitVec W) {v : Bool} {m_f : Int → BitVec W},
      execStd (P₀ ++ B ++ [StdInstr.accept]) t P₀.length m = some (v, m_f) →
      runStraightLine B m = some m_f := by
  induction B generalizing P₀ with
  | nil =>
    intro t m v m_f hex
    cases t with
    | zero => simp [execStd] at hex
    | succ t =>
      have hget : (P₀ ++ [] ++ [StdInstr.accept]).getD P₀.length .reject = .accept := by
        simp [List.getD_eq_getElem?_getD]
      simp only [execStd, hget, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨_, rfl⟩
      rfl
  | cons ins rest ih =>
    intro t m v m_f hex
    have hins : ins.isTwoAdicDirect = true := hdir ins List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.isTwoAdicDirect = true :=
      fun y hy => hdir y (List.mem_cons_of_mem _ hy)
    cases t with
    | zero => simp [execStd] at hex
    | succ t =>
      have hget : (P₀ ++ (ins :: rest) ++ [StdInstr.accept]).getD P₀.length .reject = ins := by
        rw [List.append_assoc]
        simp [List.getD_eq_getElem?_getD]
      have ih_step : ∀ m₁ : Int → BitVec W,
          execStd (P₀ ++ (ins :: rest) ++ [StdInstr.accept]) t (P₀.length + 1) m₁ =
            some (v, m_f) →
          runStraightLine rest m₁ = some m_f := fun m₁ hex₁ => by
        have hex₁' :
            execStd ((P₀ ++ [ins]) ++ rest ++ [StdInstr.accept]) t (P₀ ++ [ins]).length m₁ =
              some (v, m_f) := by
          simpa [List.append_assoc] using hex₁
        exact ih (P₀ ++ [ins]) hrest t m₁ hex₁'
      cases ins with
      | one _ | const _ _ | add _ _ _ | sub _ _ _ | mul _ _ _
      | bitAnd _ _ _ | bitOr _ _ _ | bitXor _ _ _ =>
        rw [execStd, hget] at hex
        exact ih_step _ hex
      | udiv _ _ _ | shl _ _ _ | shr _ _ _ | load _ _ | store _ _ | bltz _ _ | accept | reject =>
        cases hins

private lemma execStd_straightLine_accept_inv {W : ℕ} (B : List StdInstr)
    (hdir : ∀ ins ∈ B, ins.isTwoAdicDirect = true)
    {t : ℕ} {m : Int → BitVec W} {v : Bool} {m_f : Int → BitVec W}
    (hex : execStd (B ++ [StdInstr.accept]) t 0 m = some (v, m_f)) :
    runStraightLine B m = some m_f :=
  execStd_straightLine_prefix_inv [] B hdir t m (by simpa using hex)

private lemma length_rowByRow_eq (n : ℕ) (M : Fin n → Fin n → Int) :
    (rowByRow M).length = n * n := by
  unfold rowByRow rowByRowRect
  have hgen : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
      ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro F
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
        ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
  exact hgen n M

private lemma getElem?_rowByRow_eq {n : ℕ} (M : Fin n → Fin n → Int) (i k : Fin n) :
    (rowByRow M)[i.1 * n + k.1]? = some (M i k) := by
  unfold rowByRow rowByRowRect
  have hgen : ∀ {m : ℕ} (F : Fin m → Fin n → Int) (u : Fin m) (v : Fin n),
      ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => F a b).flatten)[u.1 * n + v.1]? =
        some (F u v) := by
    intro m
    induction m with
    | zero => intro _ u _; exact u.elim0
    | succ m ih =>
      intro F u v
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ u
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by simp [v.2])]
        simp [v.2]
      · intro u'
        have hge : (List.ofFn fun b : Fin n => F 0 b).length ≤ u'.1 * n + n + v.1 := by
          simp; omega
        have hidx : (u'.succ).1 * n + v.1 = u'.1 * n + n + v.1 := by
          simp [Fin.val_succ, Nat.succ_mul]
        rw [hidx, List.getElem?_append_right hge]
        have hsub : u'.1 * n + n + v.1 - (List.ofFn fun b : Fin n => F 0 b).length =
            u'.1 * n + v.1 := by simp; omega
        rw [hsub]
        exact ih (fun a b => F a.succ b) u' v
  exact hgen M i k


end TruthMines.BitLevelMatrixMultiplication
