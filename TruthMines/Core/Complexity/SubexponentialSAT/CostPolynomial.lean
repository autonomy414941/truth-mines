module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafDecide

/-! Elementary polynomial growth envelopes for fixed finite register
program costs. All exponents and coefficients are independent of the
runtime input. These bounds are used for the non-enumerating factors. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset

def PolyBound (f : ℕ→ℕ) : Prop := ∃ a e : ℕ,∀ B : ℕ,f B≤a*(B+1)^e

theorem PolyBound.const (c : ℕ) : PolyBound (fun _ => c) :=
  ⟨c,0,by simp⟩

theorem PolyBound.id : PolyBound (fun B => B) :=
  ⟨1,1,by simp⟩

theorem PolyBound.of_le {f g : ℕ→ℕ} (h : PolyBound g) (hle : ∀ B,f B≤g B) : PolyBound f := by
  obtain ⟨a,e,ha⟩ := h
  exact ⟨a,e,fun B => (hle B).trans (ha B)⟩

theorem PolyBound.add {f g : ℕ→ℕ} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun B => f B+g B) := by
  obtain ⟨a,e,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a+b,max e j,fun B => ?_⟩
  have h1 := (ha B).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega : 0<B+1) (le_max_left e j)))
  have h2 := (hb B).trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega : 0<B+1) (le_max_right e j)))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

theorem PolyBound.mul {f g : ℕ→ℕ} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun B => f B*g B) := by
  obtain ⟨a,e,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a*b,e+j,fun B => ?_⟩
  calc
    _ ≤ (a*(B+1)^e)*(b*(B+1)^j) := Nat.mul_le_mul (ha B) (hb B)
    _ = _ := by rw [pow_add]; ring

theorem PolyBound.pow {f : ℕ→ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun B => (f B)^k) := by
  induction k with
  | zero => simpa using PolyBound.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem PolyBound.max {f g : ℕ→ℕ} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun B => max (f B) (g B)) :=
  (hf.add hg).of_le (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem PolyBound.sup {ι : Type} [DecidableEq ι] (I : Finset ι) (f : ι→ℕ→ℕ)
    (h : ∀ i∈I,PolyBound (f i)) : PolyBound (fun B => I.sup fun i => f i B) := by
  induction I using Finset.induction_on with
  | empty => simpa using PolyBound.const 0
  | insert i I hi ih =>
    have h1 := h i (mem_insert_self ..)
    have h2 := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa only [Finset.sup_insert] using h1.max h2

theorem PolyBound.comp {f g : ℕ→ℕ} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun B => f (g B)) := by
  obtain ⟨a,e,ha⟩ := hf
  exact ((PolyBound.const a).mul ((hg.add (PolyBound.const 1)).pow e)).of_le (fun B => ha (g B))

macro "poly_bound" : tactic => `(tactic|(
  repeat' first
  | exact PolyBound.const _
  | exact PolyBound.id
  | apply PolyBound.add
  | apply PolyBound.mul
  | apply PolyBound.pow
  | apply PolyBound.max
  | (apply PolyBound.sup; intro i hi)))


end TruthMines.Core.Complexity.SubexponentialSAT
