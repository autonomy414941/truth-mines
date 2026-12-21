module

public import TruthMines.BooleanMinors.Select
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section

namespace TruthMines.BooleanMinors

def iv (x : Bit) : ℤ := if x = 0 then 0 else 1

@[simp] theorem iv_zero : iv 0 = 0 := by simp [iv]
@[simp] theorem iv_one : iv 1 = 1 := by simp [iv]

def wt {J : Type} [Fintype J] (x : J → Bit) : ℤ := ∑ j, iv (x j)

def Sym {I : Type} (k : ℕ) (f : Op I) : Prop :=
  ∃ p : I → Fin k, ∀ x y, wt x = wt y → f (x ∘ p) = f (y ∘ p)

def width (d n : ℕ) := 2 + 3^n * (d+1)
abbrev Domain (d n : ℕ) := Tree (width d n) n

structure Run (d k n : ℕ) where
  f : Op (Domain d n)
  low : Low (d+1) f
  miss : ¬ Sym k f
  st : ℕ → Stage f (width d n)
  r : ℕ → Domain d n → Bit
  start : 0 ∈ (st 0).past
  nextStage : ∀ i < n, (st i).Next (r i) (st (i+1))

variable {d k n : ℕ}
theorem exists_run (f : Op (Domain d n)) (hd : Low (d+1) f)
    (hm : ¬ Sym k f) (hg : Good (width d n) n f) : Nonempty (Run d k n) := by
  classical
  let S := Stage f (width d n)
  let s : S := ⟨n,some,⟨f,hg,fun _ _ => rfl⟩,{0}⟩
  have act (a : S) : ∃ r t,
      (0 < a.height → 1 + a.past.card * (d+1) < width d n → a.Next r t) := by
    by_cases h : 0 < a.height ∧ 1 + a.past.card * (d+1) < width d n
    · obtain ⟨r,t,ht⟩ := a.advance hd h.1 h.2
      exact ⟨r,t,fun _ _ => ht⟩
    exact ⟨0,a,fun u v => (h ⟨u,v⟩).elim⟩
  choose r t ht using act
  let st : ℕ → S := Nat.rec s fun _ a => t a
  have he (i) (hi : i < n) (ha : (st i).height + i = n)
      (hb : (st i).past.card ≤ 3^i) : (st i).Next (r (st i)) (st (i+1)) := by
    apply ht
    · omega
    · unfold width
      have := Nat.mul_le_mul_right (d+1) (hb.trans (Nat.pow_le_pow_right (by decide : 0 < 3) hi.le))
      omega
  have bound (i) (hi : i ≤ n) : (st i).height + i = n ∧ (st i).past.card ≤ 3^i := by
    induction i with
    | zero => exact ⟨rfl,by simp [st,s]⟩
    | succ i ih =>
      have u := ih (by omega)
      have v := he i hi u.1 u.2
      constructor
      · have := v.drop; omega
      rw [v.history,pow_succ']
      exact ((st i).size _).trans (Nat.mul_le_mul_left 3 u.2)
  exact ⟨f,hd,hm,st,fun i => r (st i),by simp [st,s],
    fun i hi => he i hi (bound i hi.le).1 (bound i hi.le).2⟩

theorem Stage.extend_old {I : Type} {f : Op I} {b : ℕ} (a : Stage f b) (r) (x)
    (hx : x ∈ a.past) : x ∈ a.extend r := by
  classical
  exact Finset.mem_union.mpr (Or.inl hx)

theorem Stage.extend_more {I : Type} {f : Op I} {b : ℕ} (a : Stage f b) (r) (x)
    (hx : x ∈ a.past) : x+a.flip ∈ a.extend r ∧ x+r ∈ a.extend r := by
  classical
  unfold Stage.extend
  simp only [Finset.mem_union]
  exact ⟨Or.inr (Or.inl (Finset.mem_image_of_mem _ hx)),Or.inr (Or.inr (Finset.mem_image_of_mem _ hx))⟩

namespace Run

variable (R : Run d k n)

theorem shrink {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x) (hx : (R.st j).inside x) :
    (R.st i).inside x := by
  induction h with
  | refl => exact hx
  | @step j h ih => exact ih (by omega) ((R.nextStage j hj).shrink _ hx)

theorem enlarge {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x) (hx : x ∈ (R.st i).past) :
    x ∈ (R.st j).past := by
  classical
  induction h with
  | refl => exact hx
  | @step j h ih =>
    rw [(R.nextStage j hj).history]
    exact (R.st j).extend_old _ _ (ih (by omega))

end Run

end TruthMines.BooleanMinors
