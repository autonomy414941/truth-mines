module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RegisterWireLift

/-! The native ABN gate matrices agree with register lifts. In particular
the Hadamard-dummy pair acts on the data wire alone, so a physical
frame's nine data wires form the exact nontrivial gate support. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def rewireGate {n k : ℕ} (e : Fin k ↪ Fin n) (g : ABNTwoQubitGate k) : ABNTwoQubitGate n :=
  ⟨e g.j₁,e g.j₂,fun h => g.hne (e.injective h),g.U⟩

theorem wireLift_gate {n k : ℕ} (e : Fin k ↪ Fin n) (g : ABNTwoQubitGate k) :
    wireLift e (abnGateUnitary g)=abnGateUnitary (rewireGate e g) := by
  classical
  ext x y
  unfold wireLift abnGateUnitary
  simp only [Matrix.of_apply]
  have hh : (∀ j : Fin n, j≠(rewireGate e g).j₁ → j≠(rewireGate e g).j₂ → x j=y j) ↔
      SameSpectators e x y ∧
      (∀ j : Fin k, j≠g.j₁ → j≠g.j₂ → wireSlice e x j=wireSlice e y j) := by
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · intro j hj
        exact h j (fun he => hj ⟨g.j₁,he.symm⟩) (fun he => hj ⟨g.j₂,he.symm⟩)
      · intro j h1 h2
        exact h (e j) (fun he => h1 (e.injective he)) (fun he => h2 (e.injective he))
    · rintro ⟨hs,hl⟩ j h1 h2
      by_cases hj : ∃ i,e i=j
      · obtain ⟨i,rfl⟩ := hj
        exact hl i (fun he => h1 (congrArg e he)) (fun he => h2 (congrArg e he))
      · exact hs j hj
  by_cases hs : SameSpectators e x y <;>
    by_cases hl : ∀ j : Fin k, j≠g.j₁ → j≠g.j₂ → wireSlice e x j=wireSlice e y j
  · have h := hh.2 ⟨hs,hl⟩
    rw [ite_eq_left hs,ite_eq_left hl,ite_eq_left h]
    rfl
  · have h := fun ha => hl (hh.1 ha).2
    rw [ite_eq_left hs,ite_eq_right hl,ite_eq_right h]
  · have h := fun ha => hs (hh.1 ha).1
    rw [ite_eq_right hs,ite_eq_right h]
  · have h := fun ha => hs (hh.1 ha).1
    rw [ite_eq_right hs,ite_eq_right h]

def registerSingle {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩

def singleQubitOperator (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ABNOut 1) (ABNOut 1) ℂ := Matrix.of fun x y => A (x 0) (y 0)

def wireSingleOperator {n : ℕ} (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ABNOut n) (ABNOut n) ℂ := wireLift (registerSingle i) (singleQubitOperator A)

theorem wireSingleOperator_apply {n : ℕ} (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : ABNOut n) :
    wireSingleOperator i A x y=if ∀ j : Fin n, j≠i → x j=y j then A (x i) (y i) else 0 := by
  classical
  unfold wireSingleOperator wireLift
  rw [Matrix.of_apply]
  have he : SameSpectators (registerSingle i) x y ↔ ∀ j : Fin n, j≠i → x j=y j := by
    constructor
    · intro h j hj
      exact h j (fun ⟨_,he⟩ => hj he.symm)
    · intro h j hj
      exact h j (fun he => hj ⟨0,he.symm⟩)
  simp only [he,singleQubitOperator,Matrix.of_apply,wireSlice]
  rfl

theorem abnGateUnitary_hadamardLeft_single {n : ℕ} (g : ABNTwoQubitGate n)
    (hU : g.U=gateHadamardLeft) :
    abnGateUnitary g=wireSingleOperator g.j₁ hadamard1Q := by
  classical
  ext x y
  rw [wireSingleOperator_apply]
  unfold abnGateUnitary
  simp only [Matrix.of_apply,hU,gateHadamardLeft]
  by_cases h : ∀ j : Fin n, j≠g.j₁ → x j=y j
  · have h₂ := h g.j₂ g.hne.symm
    have hs : ∀ j : Fin n, j≠g.j₁ → j≠g.j₂ → x j=y j := fun j hj _ => h j hj
    rw [ite_eq_left hs,ite_eq_left h,ite_eq_left h₂,mul_one]
  · rw [ite_eq_right h]
    by_cases hs : ∀ j : Fin n, j≠g.j₁ → j≠g.j₂ → x j=y j
    · rw [ite_eq_left hs]
      have h₂ : x g.j₂≠y g.j₂ := by
        intro he
        apply h
        intro j hj
        by_cases h2 : j=g.j₂
        · subst j; exact he
        · exact hs j hj h2
      simp [h₂]
    · rw [ite_eq_right hs]

theorem wireLift_nested {n k l : ℕ} (e : Fin k ↪ Fin n) (f : Fin l ↪ Fin k)
    (A : Matrix (ABNOut l) (ABNOut l) ℂ) :
    wireLift e (wireLift f A)=wireLift (f.trans e) A := by
  classical
  ext x y
  unfold wireLift
  simp only [Matrix.of_apply]
  have he : SameSpectators (f.trans e) x y ↔
      SameSpectators e x y ∧ SameSpectators f (wireSlice e x) (wireSlice e y) := by
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · intro j hj
        exact h j (fun ⟨a,ha⟩ => hj ⟨f a,ha⟩)
      · intro j hj
        apply h (e j)
        rintro ⟨a,ha⟩
        exact hj ⟨a,e.injective ha⟩
    · rintro ⟨h₁,h₂⟩ j hj
      by_cases hi : ∃ i,e i=j
      · obtain ⟨i,rfl⟩ := hi
        exact h₂ i (fun ⟨a,ha⟩ => hj ⟨a,congrArg e ha⟩)
      · exact h₁ j hi
  have hs (z : ABNOut n) :
      wireSlice f (wireSlice e z)=wireSlice (f.trans e) z := rfl
  by_cases h₁ : SameSpectators e x y <;>
    by_cases h₂ : SameSpectators f (wireSlice e x) (wireSlice e y) <;>
      simp [he,h₁,h₂,hs]

theorem wireLift_single {n k : ℕ} (e : Fin k ↪ Fin n) (i : Fin k)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    wireLift e (wireSingleOperator i A)=wireSingleOperator (e i) A := by
  unfold wireSingleOperator
  rw [wireLift_nested]
  rfl

theorem wireSingleOperator_comm {n : ℕ} (i j : Fin n) (hij : i≠j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    wireSingleOperator i A * wireSingleOperator j B =
      wireSingleOperator j B * wireSingleOperator i A :=
  wireLift_comm_disjoint (fun _ _ => hij) _ _

private theorem hadamardEntry (a b : Fin 2) : hadamard1Q a b=pmQubit b a := by
  rw [pmQubit_apply]
  fin_cases a <;> fin_cases b <;> simp [hadamard1Q]

theorem frameRootHadamard_eq_single : frameRootHadamard=wireSingleOperator 0 hadamard1Q := by
  classical
  ext x y
  rw [wireSingleOperator_apply]
  simp [frameRootHadamard,hadamardEntry]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
