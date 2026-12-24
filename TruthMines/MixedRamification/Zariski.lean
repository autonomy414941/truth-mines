module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraic cones and polynomial separation

The algebraic closure below uses all complex multivariate polynomial
equations in the given homogeneous coordinates. A product uses two
independently scaled coordinate blocks.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

abbrev Points (I : Type) := I → ℂ
abbrev Equation (I : Type) := MvPolynomial I ℂ

def hull (S : Set (Points I)) : Set (Points I) :=
  {x | ∀ p : Equation I, (∀ y ∈ S, eval y p = 0) → eval x p = 0}

def ZClosed (S : Set (Points I)) : Prop := hull S ⊆ S

theorem subset_hull (S : Set (Points I)) : S ⊆ hull S :=
  fun x hx _ hp => hp x hx

theorem closed_hull (S : Set (Points I)) : ZClosed (hull S) :=
  fun _ hx p hp => hx p (fun _ hy => hy p hp)

theorem hull_mono {S T : Set (Points I)} (h : S ⊆ T) : hull S ⊆ hull T :=
  fun _ hx p hp => hx p (fun y hy => hp y (h hy))

theorem ZClosed.separate {S : Set (Points I)} (h : ZClosed S) {x : Points I} (hx : x ∉ S) :
    ∃ p : Equation I, (∀ y ∈ S, eval y p = 0) ∧ eval x p ≠ 0 := by
  by_contra! e
  exact hx (h (fun p hp => e p hp))

theorem closed_of_separate {S : Set (Points I)}
    (h : ∀ x ∉ S, ∃ p : Equation I, (∀ y ∈ S, eval y p = 0) ∧ eval x p ≠ 0) : ZClosed S := by
  intro x hx
  by_contra he
  obtain ⟨p,hp,hn⟩ := h x he
  exact hn (hx p hp)

theorem ZClosed.inter {S T : Set (Points I)} (hs : ZClosed S) (ht : ZClosed T) :
    ZClosed (S ∩ T) :=
  fun _ h => ⟨hs (hull_mono Set.inter_subset_left h),ht (hull_mono Set.inter_subset_right h)⟩

theorem ZClosed.union {S T : Set (Points I)} (hs : ZClosed S) (ht : ZClosed T) :
    ZClosed (S ∪ T) := by
  apply closed_of_separate
  intro x hx
  obtain ⟨p,hp,hn⟩ := hs.separate (fun he => hx (Or.inl he))
  obtain ⟨q,hq,hm⟩ := ht.separate (fun he => hx (Or.inr he))
  refine ⟨p*q,?_,by rw [map_mul]; exact mul_ne_zero hn hm⟩
  intro y hy
  rw [map_mul]
  rcases hy with h|h
  · rw [hp _ h,zero_mul]
  · rw [hq _ h,mul_zero]

def Substitution (f : Points I → Points J) : Prop :=
  ∀ j, ∃ p : Equation I, ∀ x, eval x p = f x j

theorem Substitution.polynomial {f : Points I → Points J} (hf : Substitution f)
    (p : Equation J) : ∃ q : Equation I, ∀ x, eval x q = eval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,by simp [hu,hv]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hf i
    exact ⟨u*v,by simp [hu,hv]⟩

theorem ZClosed.preimage {S : Set (Points J)} (hs : ZClosed S)
    {f : Points I → Points J} (hf : Substitution f) : ZClosed (f ⁻¹' S) := by
  intro x hx
  apply hs
  intro p hp
  obtain ⟨q,hq⟩ := hf.polynomial p
  rw [← hq]
  exact hx q (fun y hy => (hq y).trans (hp _ hy))

theorem closed_zero : ZClosed ({0} : Set (Points I)) := by
  intro x hx
  apply Set.mem_singleton_iff.mpr
  funext i
  simpa using hx (X i) (by simp)

def join (x : Points I) (y : Points K) : Points (I ⊕ K) := Sum.elim x y
def left (u : Points (I ⊕ K)) : Points I := fun i => u (.inl i)
def right (u : Points (I ⊕ K)) : Points K := fun i => u (.inr i)

@[simp] theorem left_join (x : Points I) (y : Points K) : left (join x y) = x := rfl
@[simp] theorem right_join (x : Points I) (y : Points K) : right (join x y) = y := rfl

@[simp] theorem join_parts (u : Points (I ⊕ K)) : join (left u) (right u) = u := by
  funext i
  cases i <;> rfl

theorem subs_join {f : Points I → Points J} {g : Points I → Points K}
    (hf : Substitution f) (hg : Substitution g) : Substitution (fun x => join (f x) (g x)) := by
  rintro (i|i)
  · exact hf i
  · exact hg i

theorem subs_coord (f : J → I) : Substitution (fun x i => x (f i)) :=
  fun i => ⟨X (f i), fun _ => eval_X _⟩

theorem subs_const (v : Points J) : Substitution (fun _ : Points I => v) :=
  fun i => ⟨C (v i), fun _ => eval_C _⟩

end Graph

end

end TruthMines.MixedRamification
