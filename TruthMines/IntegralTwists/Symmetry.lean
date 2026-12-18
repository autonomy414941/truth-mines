import TruthMines.IntegralTwists.Extraction

/-!
# Signs and integral reflections

Changing the sign of y permits a sign change on the twist exactly
for odd k. We identify these two signs temporarily. A reflection
preserving the resulting values has at most one possible centre.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def Sign (k : ℕ) (u : ℤ) := u = 1 ∨ (Odd k ∧ u = -1)

lemma Sign.sq {k : ℕ} {u : ℤ} (h : Sign k u) : u^2 = 1 := by
  rcases h with rfl | ⟨_,rfl⟩ <;> norm_num

lemma Sign.abs {k : ℕ} {u : ℤ} (h : Sign k u) : |u| = 1 := by
  rcases h with rfl | ⟨_,rfl⟩ <;> norm_num

/-- Use one nonnegative representative when both signs occur together. -/
def tag (k : ℕ) (d : ℤ) := if Odd k then |d| else d

lemma abs_tag (k : ℕ) (d : ℤ) : |tag k d| = |d| := by
  unfold tag; split <;> simp

lemma tag_eq_iff {k : ℕ} {d e : ℤ} :
    tag k d = tag k e ↔ ∃ u : ℤ, Sign k u ∧ e = u*d := by
  constructor
  · intro h
    by_cases ho : Odd k
    · simp only [tag, ho, ite_true, abs_eq_abs] at h
      rcases h with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul,h]⟩
      · exact ⟨-1, Or.inr ⟨ho,rfl⟩, by rw [neg_one_mul,h,neg_neg]⟩
    · simp only [tag, ho, ite_false] at h
      exact ⟨1, Or.inl rfl, by rw [one_mul,h]⟩
  · rintro ⟨u,h,rfl⟩
    rcases h with rfl | ⟨ho,rfl⟩
    · simp
    · simp [tag,ho]

def Mirror (F : ℤ[X]) (k : ℕ) (c : ℤ) :=
  ∃ u : ℤ, Sign k u ∧ ∀ x : ℤ, F.eval (c-x) = u * F.eval x

/-- Keep the closed right half if there is an integral reflection. -/
def Side (F : ℤ[X]) (k : ℕ) (x : ℤ) := ∀ c : ℤ, Mirror F k c → c ≤ x+x

lemma no_period {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {p : K[X]}
    (hp : 0 < p.natDegree) {b : K} (h : ∀ x : K, p.eval (x+b) = p.eval x) : b = 0 := by
  by_contra hb
  have hi : Function.Injective (fun i : ℕ => (i : K)*b) :=
    fun _ _ he => Nat.cast_injective (mul_right_cancel₀ hb he)
  have he : p = C (p.eval 0) := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨i,rfl⟩
    change p.eval ((i : K)*b) = (C (p.eval 0)).eval _
    rw [eval_C]
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, add_mul, one_mul,h,ih]
  exact hp.ne (by rw [he, natDegree_C])

variable {F : ℤ[X]} {k : ℕ}

lemma mirror_unique (hn : 0 < F.natDegree) {c d : ℤ}
    (hc : Mirror F k c) (hd : Mirror F k d) : c = d := by
  obtain ⟨u,hu,h⟩ := hc
  obtain ⟨v,hv,g⟩ := hd
  apply sub_eq_zero.mp
  apply no_period (p := F^2) (by rw [natDegree_pow]; omega)
  intro x
  rw [show x+(c-d) = c-(d-x) by ring, eval_pow, h, g, eval_pow, mul_pow, hu.sq, mul_pow,
    hv.sq, one_mul, one_mul]

lemma on_side (hn : 0 < F.natDegree) (k : ℕ) (x : ℤ) :
    ∃ z, Side F k z ∧ ∃ u, Sign k u ∧ F.eval z = u * F.eval x := by
  by_cases hs : Side F k x
  · exact ⟨x,hs,1,Or.inl rfl,by simp⟩
  unfold Side at hs
  push Not at hs
  obtain ⟨c,hc,hl⟩ := hs
  obtain ⟨u,hu,h⟩ := hc
  refine ⟨c-x, ?_,u,hu,h x⟩
  intro d hd
  rw [mirror_unique hn hd ⟨u,hu,h⟩]
  omega

end IntegralTwists
