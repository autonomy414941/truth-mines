module

public import TruthMines.Results.JacobianIntermediate.Term
public import TruthMines.Results.JacobianIntermediate.Rational
public import TruthMines.Results.JacobianIntermediate.Form

/-!
# Weights of forms on arbitrary terminal charts
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {l i : ℕ} {z c : K} {A B : ℕ → Polynomial K}
variable {x y t u v : Plane K}

namespace Route
variable (L : Route P Q)

include L in
theorem base_nonzero (h : B i≠0) : Polynomial.aeval P (B i)≠0 :=
  fun e => (L.base h).ne ((congrArg L.f e).trans (map_zero _))

theorem limit (hf : F≠0) (hg : G≠0) (hn : form P B d F G≠0)
    {p : ℤ} (h : ∀ i ≤ d, score d i (L.wt F) (L.wt G)≤p) :
    L.wt (form P B d F G)≤p := by
  apply L.weight.sum_bound _ hn
  intro i hi he
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul he)
  have ha : B i≠0 := fun e => h₁ (by rw [e,map_zero])
  change L.wt _ ≤ p
  rw [L.wt_mul (mul_ne_zero h₁ (pow_ne_zero i hf)) (pow_ne_zero _ hg),
    L.wt_mul h₁ (pow_ne_zero _ hf),L.base_wt ha,zero_add,L.wt_pow hf,L.wt_pow hg]
  exact h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem maximum (hf : F≠0) (hg : G≠0) (hk : k≤d) (hn : B k≠0)
    (hh : ∀ i ≤ d, B i≠0 → i≠k →
      score d i (L.wt F) (L.wt G)<score d k (L.wt F) (L.wt G)) :
    L.wt (form P B d F G)=score d k (L.wt F) (L.wt G) := by
  apply (L.weight.dominant (c:=fun i => Polynomial.aeval P (B i)) hf hg hk
    (L.base_nonzero hn) ?_ ?_).2
  · intro i _ hi
    exact L.base_wt (show B i≠0 from fun e => hi (by rw [e,map_zero]))
  intro i hi hne
  exact hh i hi (fun e => hne (by rw [e,map_zero]))

theorem dominates (hf : F≠0) (hg : G≠0) (hi : i≤d) (hn : B i≠0)
    (h : L.wt F≠L.wt G) :
    score d i (L.wt F) (L.wt G) ≤ L.wt (form P B d F G) := by
  obtain ⟨j,k,hj,hk,h₁,h₂,ht⟩ := extremes (A:=B) (d:=d) ⟨i,hi,hn⟩
  obtain ⟨hl,hr⟩ := ht i hi hn
  rcases lt_or_gt_of_ne h with he|he
  · have hx := L.maximum hf hg hj h₁ (fun a ha ha' hh =>
      score_down he (lt_of_le_of_ne (ht a ha ha').1 hh.symm) ha)
    rw [hx]
    rcases hl.eq_or_lt with e|e
    · rw [e]
    exact (score_down he e hi).le
  have hx := L.maximum hf hg hk h₂ (fun a ha ha' hh =>
    score_up he (lt_of_le_of_ne (ht a ha ha').2 hh) hk)
  rw [hx]
  rcases hr.eq_or_lt with e|e
  · rw [e]
  exact (score_up he e hk).le

end Route

end
end TruthMines.JacobianIntermediate
