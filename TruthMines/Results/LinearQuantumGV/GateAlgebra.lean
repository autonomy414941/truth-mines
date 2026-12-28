module
public import TruthMines.Results.LinearQuantumGV.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

@[simp] theorem bit_add_self (a : Bit) : a + a = 0 := by
  calc a+a = a+(-a) := congrArg (fun b => a+b) (ZMod.neg_eq_self_mod_two a).symm
    _ = 0 := add_neg_cancel a

theorem bit_add_add_cancel (a b : Bit) : (a+b)+b = a := by
  rw [add_assoc, bit_add_self, add_zero]

theorem Gate.act_involutive {n : ℕ} (g : Gate n) :
    Function.Involutive g.act := by
  rintro ⟨x,z⟩
  cases g with
  | h i =>
    apply Prod.ext <;> funext j <;> by_cases h : j = i <;> simp [Gate.act,h]
  | s i =>
    apply Prod.ext
    · rfl
    · funext j
      by_cases h : j = i
      · subst j
        simp [Gate.act,bit_add_add_cancel]
      · simp [Gate.act,h]
  | cnot i j hij =>
    apply Prod.ext
    · funext k
      by_cases h : k = j
      · subst k
        simp [Gate.act, hij,bit_add_add_cancel]
      · simp [Gate.act,h]
    · funext k
      by_cases h : k = i
      · subst k
        simp [Gate.act,Ne.symm hij,bit_add_add_cancel]
      · simp [Gate.act,h]

@[simp] theorem Gate.act_zero {n : ℕ} (g : Gate n) :
    g.act 0 = 0 := by
  cases g <;> apply Prod.ext <;> funext k <;> simp [Gate.act,Function.update_apply]

/-- Native symplectic form in the unsigned Pauli representation. -/
def symplectic {n : ℕ} (p q : PauliLabel n) : Bit :=
  dotProduct p.1 q.2 + dotProduct p.2 q.1

theorem dotProduct_update_left {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → Bit) (i : I) (v : Bit) :
    dotProduct (Function.update x i v) y =
      dotProduct x y + (v + x i) * y i := by
  have hu : Function.update x i v = x + Pi.single i (v+x i) := by
    funext j
    by_cases h : j=i
    · subst j
      simp [Pi.add_apply,add_comm,add_left_comm,add_assoc,bit_add_self]
    · simp [Function.update_of_ne h,Pi.single_eq_of_ne h,Pi.add_apply]
  rw [hu,add_dotProduct,single_dotProduct]

theorem dotProduct_update_right {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → Bit) (i : I) (v : Bit) :
    dotProduct x (Function.update y i v) =
      dotProduct x y + x i * (v + y i) := by
  rw [dotProduct_comm, dotProduct_update_left, dotProduct_comm, mul_comm (v + y i)]

theorem Gate.act_preserves_symplectic {n : ℕ} (g : Gate n) (p q : PauliLabel n) :
    symplectic (g.act p) (g.act q) = symplectic p q := by
  rcases p with ⟨x,z⟩
  rcases q with ⟨u,v⟩
  cases g with
  | h i =>
    simp only [Gate.act,symplectic,dotProduct_update_left,dotProduct_update_right,
      Function.update_self]
    -- The two single-site contributions are exchanged.
    ring_nf
    simp [show (2 : Bit) = 0 by decide]
  | s i =>
    simp only [Gate.act,symplectic,dotProduct_update_left,dotProduct_update_right]
    simp [add_assoc,bit_add_add_cancel,mul_comm,add_comm,add_left_comm,bit_add_self]
  | cnot i j hij =>
    simp only [Gate.act,symplectic,dotProduct_update_left,dotProduct_update_right,
      Function.update_of_ne hij,Function.update_of_ne (Ne.symm hij)]
    ring_nf
    simp [show (2 : Bit) = 0 by decide]

theorem Gate.act_add {n : ℕ} (g : Gate n) (p q : PauliLabel n) :
    g.act (p+q) = g.act p + g.act q := by
  rcases p with ⟨x,z⟩
  rcases q with ⟨u,v⟩
  cases g <;> apply Prod.ext <;> funext k <;>
    simp only [Gate.act,Prod.fst_add,Prod.snd_add,Pi.add_apply,Function.update_apply] <;>
    split_ifs <;> simp_all [add_assoc,add_comm,add_left_comm]

def runGateList {n : ℕ} (G : List (Gate n)) (p : PauliLabel n) : PauliLabel n :=
  G.foldl (fun p g => g.act p) p

theorem runGateList_nil {n : ℕ} (p : PauliLabel n) : runGateList [] p = p := rfl

theorem runGateList_cons {n : ℕ} (g : Gate n) (G : List (Gate n)) (p : PauliLabel n) :
    runGateList (g::G) p = runGateList G (g.act p) := rfl

theorem runGateList_append {n : ℕ} (G H : List (Gate n)) (p : PauliLabel n) :
    runGateList (G++H) p = runGateList H (runGateList G p) := by
  simp [runGateList,List.foldl_append]

@[simp] theorem runGateList_zero {n : ℕ} (G : List (Gate n)) :
    runGateList G 0 = 0 := by
  induction G with
  | nil => rfl
  | cons g G ih => simp [runGateList_cons,ih]

theorem runGateList_reverse {n : ℕ} (G : List (Gate n)) (p : PauliLabel n) :
    runGateList G.reverse (runGateList G p) = p := by
  induction G generalizing p with
  | nil => rfl
  | cons g G ih =>
    simp [List.reverse_cons,runGateList_append,runGateList_cons,runGateList_nil,
      ih]
    exact g.act_involutive p

theorem runGateList_add {n : ℕ} (G : List (Gate n)) (p q : PauliLabel n) :
    runGateList G (p+q) = runGateList G p + runGateList G q := by
  induction G generalizing p q with
  | nil => rfl
  | cons g G ih => simp [runGateList_cons,g.act_add,ih]

theorem runGateList_smul {n : ℕ} (G : List (Gate n)) (a : Bit) (p : PauliLabel n) :
    runGateList G (a • p) = a • runGateList G p := by
  rcases bit_cases a with h | h <;> simp [h]

theorem runGateList_preserves_symplectic {n : ℕ} (G : List (Gate n)) (p q : PauliLabel n) :
    symplectic (runGateList G p) (runGateList G q) = symplectic p q := by
  induction G generalizing p q with
  | nil => rfl
  | cons g G ih => rw [runGateList_cons,runGateList_cons,ih,g.act_preserves_symplectic]

noncomputable def runGateListEquiv {n : ℕ} (G : List (Gate n)) :
    PauliLabel n ≃ₗ[Bit] PauliLabel n where
  toFun := runGateList G
  invFun := runGateList G.reverse
  left_inv := runGateList_reverse G
  right_inv := by
    intro p
    simpa using runGateList_reverse G.reverse p
  map_add' := runGateList_add G
  map_smul' := runGateList_smul G

end TruthMines.Results.LinearQuantumGV
