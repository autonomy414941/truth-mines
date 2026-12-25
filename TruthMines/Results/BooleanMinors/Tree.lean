module

public import TruthMines.Results.BooleanMinors.Sparse
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

def Tree (b : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Option (Fin b × Tree b n)

instance treeFinite (b n : ℕ) : Fintype (Tree b n) := by
  induction n with
  | zero => rw [Tree]; infer_instance
  | succ n ih => rw [Tree]; infer_instance

variable {b n : ℕ}

def branch (i : Fin b) (x : Tree b n → Bit) (t : Bit) : Tree b (n+1) → Bit :=
  fun (o : Option (Fin b × Tree b n)) => match o with
    | none => t
    | some (j,k) => if i = j then x k else t

/-- At each level any child can be played with the entire rest of the tree
held at either bit, without affecting its value. -/
def Good (b : ℕ) : (n : ℕ) → Op (Tree b n) → Prop
  | 0, _ => True
  | n+1, f => ∀ i : Fin b, ∃ g : Op (Tree b n), Good b n g ∧
      ∀ x t, f (branch i x t) = g x

def put (p : I → Option J) (x : J → Bit) (t : Bit) : I → Bit :=
  fun i => (p i).elim t x

def live (p : I → Option J) : Finset I := univ.filter (fun i => (p i).isSome)

omit [Fintype J] in
@[simp] theorem live_iff (p : I → Option J) (i : I) : i ∈ live p ↔ p i ≠ none := by
  simp [live]; cases p i <;> simp

def Hit (f : Op I) (b n : ℕ) (p : I → Option (Tree b n)) : Prop :=
  ∃ g : Op (Tree b n), Good b n g ∧ ∀ x t, f (put p x t) = g x

def Rich (f : Op I) (b n : ℕ) : Prop :=
  ∃ p : I → Tree b n, Good b n (fun x => f (x ∘ p))

omit [Fintype I] in
theorem rich_zero (f : Op I) (b : ℕ) : Rich f b 0 :=
  ⟨fun _ => (), trivial⟩

omit [Fintype I] in
theorem Rich.hit {f : Op I} (h : Rich f b n) : ∃ p, Hit f b n p := by
  obtain ⟨p,hp⟩ := h
  exact ⟨some ∘ p, _, hp, fun _ _ => rfl⟩

open scoped Classical in
def cost (b n d : ℕ) := 1 + Fintype.card ((Tree b n → Bit) × Bit) * (d+1)

theorem Hit.compress {f : Op I} {p : I → Option (Tree b n)} (h : Hit f b n p)
    (hf : Low (d+1) f) :
    ∃ q, Hit f b n q ∧ live q ⊆ live p ∧ (live q).card ≤ cost b n d := by
  classical
  obtain ⟨g,hg,hp⟩ := h
  let R := (Tree b n → Bit) × Bit
  let v (a : R) (z : I → Bit) := fun i => z i * (put p a.1 a.2 i + a.2)
  let F (a : R) (z : I → Bit) := f (v a z + fun _ => a.2)
  have he (a) : Low (d+1) (F a) :=
    (hf.shift _).map (v a) (by intro x y; ext i; simp [v,add_mul])
  obtain ⟨z,hz,hs⟩ := squeeze F he (fun _ => 1)
  let q := fun i => if z i = 0 then none else p i
  have heq (x t) : f (put q x t) = g x := by
    have hu : put q x t = v (x,t) z + fun _ => t := by
      ext i
      rcases bits (z i) with e|e <;> simp [q,v,e,put,xorSwitch]
    rw [hu]
    change F (x,t) z = _
    rw [hz]
    refine Eq.trans (congrArg f ?_) (hp x t)
    ext i; simp [v,xorSwitch]
  refine ⟨q,⟨g,hg,heq⟩,?_,(card_le_card ?_).trans hs⟩
  · intro i hi; simp only [live_iff, q] at *; split at hi <;> simp_all
  · intro i hi; simp only [live_iff, q,mem_supp] at *; intro he; simp [he] at hi

end TruthMines.Results.BooleanMinors
