module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.FrameOneChildOperator

/-! Exact finite register lifts for an arbitrary injective set of wires.
The construction is used to transport the nine-qubit recovery and to
separate disjoint physical subcircuits even with arbitrary entangled
spectators. No product-state assumption is made about the input. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def wireSlice {n k : ℕ} (e : Fin k ↪ Fin n) (x : ABNOut n) : ABNOut k :=
  fun i => x (e i)

/-- Replace just the selected wire values, preserving the entire
complement of an arbitrarily placed register. -/
def wirePatch {n k : ℕ} (e : Fin k ↪ Fin n) (x : ABNOut n) (z : ABNOut k) : ABNOut n :=
  fun j => if h : ∃ i, e i=j then z (Classical.choose h) else x j

@[simp] theorem wirePatch_at {n k : ℕ} (e : Fin k ↪ Fin n) (x : ABNOut n)
    (z : ABNOut k) (i : Fin k) : wirePatch e x z (e i)=z i := by
  unfold wirePatch
  rw [dite_eq_left ⟨i,rfl⟩]
  congr 1
  exact e.injective (Classical.choose_spec (show ∃ j, e j=e i from ⟨i,rfl⟩))

theorem wirePatch_outside {n k : ℕ} (e : Fin k ↪ Fin n) (x : ABNOut n)
    (z : ABNOut k) (j : Fin n) (h : ¬∃ i, e i=j) : wirePatch e x z j=x j := by
  unfold wirePatch
  rw [dite_eq_right h]

@[simp] theorem wireSlice_patch {n k : ℕ} (e : Fin k ↪ Fin n) (x : ABNOut n)
    (z : ABNOut k) : wireSlice e (wirePatch e x z)=z := by
  funext i; exact wirePatch_at e x z i

@[simp] theorem wirePatch_slice {n k : ℕ} (e : Fin k ↪ Fin n) (x : ABNOut n) :
    wirePatch e x (wireSlice e x)=x := by
  funext j
  by_cases h : ∃ i, e i=j
  · obtain ⟨i,rfl⟩ := h
    rw [wirePatch_at]
    rfl
  · exact wirePatch_outside e x _ j h

@[simp] theorem wirePatch_patch {n k : ℕ} (e : Fin k ↪ Fin n) (x : ABNOut n)
    (u v : ABNOut k) : wirePatch e (wirePatch e x u) v=wirePatch e x v := by
  funext j
  by_cases h : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := h
    rw [wirePatch_at,wirePatch_at]
  · rw [wirePatch_outside e _ _ _ h,wirePatch_outside e _ _ _ h,wirePatch_outside e _ _ _ h]

def SameSpectators {n k : ℕ} (e : Fin k ↪ Fin n) (x y : ABNOut n) : Prop :=
  ∀ j, (¬∃ i, e i=j) → x j=y j

theorem sameSpectators_iff_wirePatch {n k : ℕ} (e : Fin k ↪ Fin n) (x y : ABNOut n) :
    SameSpectators e x y ↔ wirePatch e x (wireSlice e y)=y := by
  constructor
  · intro h
    funext j
    by_cases hj : ∃ i,e i=j
    · obtain ⟨i,rfl⟩ := hj
      rw [wirePatch_at]
      rfl
    · rw [wirePatch_outside e _ _ _ hj]
      exact h j hj
  · intro h j hj
    have hh := congrFun h j
    rw [wirePatch_outside e _ _ _ hj] at hh
    exact hh

/-- Matrix of an operator on selected wires, tensored with the identity
on every remaining wire. -/
def wireLift {n k : ℕ} (e : Fin k ↪ Fin n) (A : Matrix (ABNOut k) (ABNOut k) ℂ) :
    Matrix (ABNOut n) (ABNOut n) ℂ := by
  classical
  exact Matrix.of fun x y => if SameSpectators e x y then A (wireSlice e x) (wireSlice e y) else 0

theorem wireLift_mulVec {n k : ℕ} (e : Fin k ↪ Fin n) (A : Matrix (ABNOut k) (ABNOut k) ℂ)
    (v : ABNOut n → ℂ) (x : ABNOut n) :
    (wireLift e A *ᵥ v) x = ∑ z : ABNOut k, A (wireSlice e x) z * v (wirePatch e x z) := by
  classical
  unfold Matrix.mulVec dotProduct wireLift
  simp only [Matrix.of_apply,ite_mul,zero_mul]
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun z _ => wirePatch e x z)
  · intro z _
    apply Finset.mem_filter.2
    exact ⟨Finset.mem_univ _,fun j hj => (wirePatch_outside e x z j hj).symm⟩
  · intro z _ z' _ h
    have hh := congrArg (wireSlice e) h
    simpa using hh
  · intro y hy
    refine ⟨wireSlice e y,Finset.mem_univ _,?_⟩
    exact (sameSpectators_iff_wirePatch e x y).1 (Finset.mem_filter.1 hy).2
  · intro z _
    rw [wireSlice_patch]

private theorem matrix_eq_of_mulVec_eq {n : ℕ} {A B : Matrix (ABNOut n) (ABNOut n) ℂ}
    (h : ∀ v : ABNOut n → ℂ, A *ᵥ v=B *ᵥ v) : A=B := by
  ext x y
  have hh := congrFun (h (outKet y)) x
  rwa [mulVec_outKet,mulVec_outKet] at hh

theorem wireLift_mul {n k : ℕ} (e : Fin k ↪ Fin n)
    (A B : Matrix (ABNOut k) (ABNOut k) ℂ) :
    wireLift e (A*B)=wireLift e A * wireLift e B := by
  apply matrix_eq_of_mulVec_eq
  intro v
  funext x
  rw [←Matrix.mulVec_mulVec,wireLift_mulVec,wireLift_mulVec]
  simp_rw [Matrix.mul_apply,wireLift_mulVec,wireSlice_patch,wirePatch_patch,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem wireLift_one {n k : ℕ} (e : Fin k ↪ Fin n) :
    wireLift e (1 : Matrix (ABNOut k) (ABNOut k) ℂ)=1 := by
  apply matrix_eq_of_mulVec_eq
  intro v; funext x
  rw [wireLift_mulVec,Matrix.one_mulVec,Finset.sum_eq_single (wireSlice e x)]
  · simp
  · intro z _ hz
    simp [Matrix.one_apply_ne (Ne.symm hz)]
  · simp

def WireDisjoint {n k l : ℕ} (e : Fin k ↪ Fin n) (f : Fin l ↪ Fin n) : Prop :=
  ∀ i j, e i≠f j

theorem wireSlice_patch_disjoint {n k l : ℕ} {e : Fin k ↪ Fin n} {f : Fin l ↪ Fin n}
    (h : WireDisjoint e f) (x : ABNOut n) (z : ABNOut l) :
    wireSlice e (wirePatch f x z)=wireSlice e x := by
  funext i
  exact wirePatch_outside f x z (e i) (fun ⟨j,hj⟩ => h i j hj.symm)

theorem wirePatch_comm_disjoint {n k l : ℕ} {e : Fin k ↪ Fin n} {f : Fin l ↪ Fin n}
    (h : WireDisjoint e f) (x : ABNOut n) (u : ABNOut k) (v : ABNOut l) :
    wirePatch e (wirePatch f x v) u=wirePatch f (wirePatch e x u) v := by
  funext j
  by_cases he : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := he
    rw [wirePatch_at,wirePatch_outside f _ _ _ (fun ⟨a,ha⟩ => h i a ha.symm),wirePatch_at]
  · by_cases hf : ∃ i,f i=j
    · obtain ⟨a,rfl⟩ := hf
      rw [wirePatch_outside e _ _ _ he,wirePatch_at,wirePatch_at]
    · rw [wirePatch_outside e _ _ _ he,wirePatch_outside f _ _ _ hf,
          wirePatch_outside f _ _ _ hf,wirePatch_outside e _ _ _ he]

/-- Arbitrary operators on disjoint physical wires commute on the full
register, including entangled inputs. -/
theorem wireLift_comm_disjoint {n k l : ℕ} {e : Fin k ↪ Fin n} {f : Fin l ↪ Fin n}
    (h : WireDisjoint e f) (A : Matrix (ABNOut k) (ABNOut k) ℂ)
    (B : Matrix (ABNOut l) (ABNOut l) ℂ) :
    wireLift e A * wireLift f B = wireLift f B * wireLift e A := by
  apply matrix_eq_of_mulVec_eq
  intro v; funext x
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  simp_rw [wireLift_mulVec,wireSlice_patch_disjoint h,
    wireSlice_patch_disjoint (fun j i => (h i j).symm : WireDisjoint f e),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro u _
  rw [wirePatch_comm_disjoint h]
  ring

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
