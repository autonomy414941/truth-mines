module

public import TruthMines.Results.NonOverlappingCodes.QuadraticBound

/-!
# Soundness of split certificates for non-overlapping codes

A node specifies only a lower bound on each side at each level. The
identity for P accounts for all products of assigned mass. A split can
choose any degree j below n, even if an earlier split is still undecided.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes
namespace FractionalBound

open PowerSeries Finset

variable {A B P U V W : PowerSeries ℕ} {a b k n M : ℕ}

lemma Residual.swap (r : Residual n A B P U V) : Residual n B A P V U := by
  intro i hi
  rw [add_comm V U, r i hi, show P+B*U+A*V+U*V = P+A*V+B*U+V*U by ring]

lemma mul_vanish (hu : Starts k U) (hv : coeff 0 V = 0) : coeff k (V*U) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro p hp
  have he := mem_antidiagonal.mp hp
  by_cases h : p.1 = 0
  · simp [h, hv]
  rw [hu p.2 (by omega), mul_zero]

lemma Residual.starts (r : Residual n A B P U V)
    (hA : coeff 0 A = 0) (hB : coeff 0 B = 0) (hU : coeff 0 U = 0)
    (hP : Starts k P) (hk : k ≤ n) : Starts k U ∧ Starts k V := by
  suffices hh : ∀ i < k, coeff i U = 0 ∧ coeff i V = 0 from
    ⟨fun i hi => (hh i hi).1, fun i hi => (hh i hi).2⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hu : Starts i U := fun j hj => (ih j hj (by omega)).1
    have hv : Starts i V := fun j hj => (ih j hj (by omega)).2
    have e := r i (by omega)
    simp only [map_add, hP _ hi, mul_vanish hu hB, mul_vanish hv hA,
      mul_vanish hv hU] at e
    omega

lemma Residual.consume {j x : ℕ} {Q : PowerSeries ℕ}
    (r : Residual n A B P U V) (hj : 0 < j) (hn : j < n)
    (hU : coeff 0 U = 0) (hx : x ≤ coeff j U)
    (he : P + monomial j x * B = Q + monomial j x) :
    ∃ T : PowerSeries ℕ, coeff 0 T = 0 ∧ coeff n T = coeff n U ∧
      Residual n (A + monomial j x) B Q T V := by
  let D : PowerSeries ℕ := monomial j x
  let T : PowerSeries ℕ := PowerSeries.mk (fun i => coeff i U - coeff i D)
  have e : U = T + D := by
    ext i
    rw [map_add, show coeff i T = coeff i U - coeff i D by exact coeff_mk _ _]
    apply (Nat.sub_add_cancel _).symm
    rw [show coeff i D = _ from coeff_monomial i j x]
    split
    · subst i; exact hx
    omega
  have zero : coeff 0 D = 0 := by simp [D, coeff_monomial, hj.ne]
  have nth : coeff n D = 0 := by simp [D, coeff_monomial, hn.ne']
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [e, map_add, zero, add_zero] at hU
    exact hU
  · conv_rhs => rw [e, map_add, nth, add_zero]
  · intro i hi
    have s := r i hi
    rw [e, show T + D + V = T + V + D by ring,
      show P + B * (T + D) + A * V + (T + D) * V =
        Q + B * T + (A + D) * V + T * V + D by
          calc
            _ = P + D*B + B*T + (A+D)*V + T*V := by ring
            _ = _ := by rw [he]; ring,
      map_add, map_add (coeff i) (_ + _ + _ + _) D] at s
    exact Nat.add_right_cancel s

/-- A proof tree. Leaves choose weights. Internal nodes allocate a
specified number of additional words to one side or the other. -/
inductive Tree (n M : ℕ) : PowerSeries ℕ → PowerSeries ℕ → PowerSeries ℕ → Prop
  | leaf {A B P W : PowerSeries ℕ} {k a b : ℕ}
      (hk : 0 < k) (kn : k ≤ n) (hm : 0 < a+b) (hp : Starts k P)
      (left : Covers n k a b B P W) (right : Covers n k b a A P W)
      (bound : coeff n (P*W) ≤ M) : Tree n M A B P
  | sharpen {A B P W Z : PowerSeries ℕ} {k a b h γ ρ : ℕ} {d : ℕ → ℕ}
      (hk : 0 < k) (kn : k ≤ n) (hm : 0 < a+b) (hp : Starts k P)
      (left : Covers n k a b B P W) (right : Covers n k b a A P W)
      (hn : 2*h ≤ n) (lA : Below h k A Z) (lB : Below h k B Z)
      (w : Minorant n k h γ ρ d W) (hr : 0 < ρ)
      (bound : ρ*(a+b)^2*coeff n (P*W) ≤
        ρ*(a+b)^2*M + γ*saving a b (mass k h d (P*Z)) (mass k h d (P*W))) :
      Tree n M A B P
  | split {A B P Q R : PowerSeries ℕ} {j x y : ℕ}
      (hj : 0 < j) (jn : j < n) (cover : x+y ≤ coeff j P + 1)
      (eqL : P + monomial j x * B = Q + monomial j x)
      (eqR : P + monomial j y * A = R + monomial j y)
      (left : Tree n M (A + monomial j x) B Q)
      (right : Tree n M A (B + monomial j y) R) : Tree n M A B P

/-- Every residual profile consistent with the root obeys the bound. -/
theorem Tree.sound (t : Tree n M A B P)
    (hA : coeff 0 A = 0) (hB : coeff 0 B = 0)
    (hU : coeff 0 U = 0) (hV : coeff 0 V = 0)
    (r : Residual n A B P U V) : coeff n (U + V) ≤ M := by
  induction t generalizing U V with
  | leaf hk kn hm hp left right bound =>
    obtain ⟨hu, hv⟩ := r.starts hA hB hU hp kn
    exact (residual_bound hk hm hu hv r left right).trans bound
  | sharpen hk kn hm hp left right hn lA lB w hr bound =>
    obtain ⟨hu, hv⟩ := r.starts hA hB hU hp kn
    have e := (quadratic_bound hk hm hu hv r left right hn lA lB w).trans bound
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right e)
      (Nat.mul_pos hr (Nat.pow_pos hm))
  | @split A B P Q R j x y hj jn cover eqL eqR _ _ ihL ihR =>
    have e := r j jn.le
    simp only [map_add] at e
    rcases (show x ≤ coeff j U ∨ y ≤ coeff j V by omega) with hx|hy
    · obtain ⟨T,hT,hn,rT⟩ := r.consume hj jn hU hx eqL
      rw [map_add, ← hn, ← map_add]
      exact ihL (by rw [map_add, hA, coeff_monomial, ite_eq_right hj.ne, zero_add]) hB hT hV rT
    · obtain ⟨T,hT,hn,rT⟩ := r.swap.consume hj jn hV hy eqR
      rw [map_add, ← hn, ← map_add]
      exact ihR hA (by rw [map_add, hB, coeff_monomial, ite_eq_right hj.ne, zero_add]) hU hT rT.swap

end FractionalBound

end TruthMines.NonOverlappingCodes
