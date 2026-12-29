module

public import TruthMines.Results.JacobianIntermediate.Route

/-!
# Weights of nonzero terms, with the degree convention
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

/-- Additive on products of nonzero terms. Zero is treated separately. -/
structure WeightFn (R : Type*) [CommRing R] [IsDomain R] where
  val : R → ℤ
  mul : ∀ {x y : R}, x≠0 → y≠0 → val (x*y)=val x+val y
  add : ∀ {x y : R}, x≠0 → y≠0 → x+y≠0 → val (x+y)≤max (val x) (val y)

namespace WeightFn

variable {R : Type*} [CommRing R] [IsDomain R] (W : WeightFn R) {x y : R}

theorem one : W.val 1=0 := by
  have h := W.mul one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem pow (hx : x≠0) (n : ℕ) : W.val (x^n)=↑n*W.val x := by
  induction n with
  | zero => rw [pow_zero,W.one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,W.mul (pow_ne_zero n hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem neg (hx : x≠0) : W.val (-x)=W.val x := by
  have h := W.mul (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
  rw [neg_mul_neg,W.mul hx hx] at h
  omega

theorem sub (hx : x≠0) (hy : y≠0) (h : x-y≠0) :
    W.val (x-y)≤max (W.val x) (W.val y) := by
  rw [sub_eq_add_neg] at h ⊢
  simpa only [W.neg hy] using W.add hx (neg_ne_zero.mpr hy) h

theorem sub_eq (hx : x≠0) (hy : y≠0) (hh : W.val y<W.val x) :
    x-y≠0 ∧ W.val (x-y)=W.val x := by
  have hn : x-y≠0 := sub_ne_zero.mpr fun e => hh.ne (congrArg W.val e.symm)
  have h := W.add hn hy (by rw [sub_add_cancel];exact hx)
  rw [sub_add_cancel] at h
  have h' := W.sub hx hy hn
  exact ⟨hn,by omega⟩

theorem sum_bound {s : Finset ℕ} {f : ℕ → R} {v : ℤ}
    (hb : ∀ i ∈ s, f i≠0 → W.val (f i)≤v) (hn : ∑ i ∈ s, f i ≠ 0) :
    W.val (∑ i ∈ s, f i)≤v := by
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert i s h ih =>
    rw [Finset.sum_insert h] at hn ⊢
    have h₁ := hb i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    by_cases e : f i=0
    · rw [e,zero_add] at hn ⊢
      exact h₂ hn
    by_cases e' : ∑ j ∈ s, f j=0
    · rw [e',add_zero]
      exact h₁ e
    exact (W.add e e' hn).trans (max_le (h₁ e) (h₂ e'))

theorem sum_eq {s : Finset ℕ} {f : ℕ → R} {k : ℕ} (hk : k∈s)
    (hn : f k≠0) (hb : ∀ i ∈ s, i≠k → f i≠0 → W.val (f i)<W.val (f k)) :
    (∑ i ∈ s, f i) ≠ 0 ∧ W.val (∑ i ∈ s, f i)=W.val (f k) := by
  rw [← Finset.add_sum_erase _ _ hk]
  let y := ∑ i ∈ s.erase k, f i
  by_cases e : y=0
  · change f k+y≠0 ∧ W.val (f k+y)=_
    rw [e,add_zero]
    exact ⟨hn,rfl⟩
  have hh : W.val y≤W.val (f k)-1 := W.sum_bound (fun i hi h => by
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have := hb i hi hne h
    omega) e
  simpa only [sub_neg_eq_add] using W.sub_eq hn (neg_ne_zero.mpr e) (by rw [W.neg e];omega)

end WeightFn

end
end TruthMines.JacobianIntermediate
