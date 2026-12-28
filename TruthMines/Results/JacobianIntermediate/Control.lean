module

public import TruthMines.Results.JacobianIntermediate.Dominate
public import TruthMines.Results.JacobianIntermediate.Support

/-!
# Control of every nonzero denominator term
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

private theorem add_limit (L : Route P Q) {p : ℤ} (h : U+V≠0)
    (hu : U≠0 → L.wt U≤p) (hv : V≠0 → L.wt V≤p) : L.wt (U+V)≤p := by
  by_cases e : U=0
  · rw [e,zero_add] at h ⊢
    exact hv h
  by_cases e' : V=0
  · rw [e',add_zero]
    exact hu e
  exact (L.weight.add e e' h).trans (max_le (hu e) (hv e'))

/-- When both arguments have equal weight and Q is bounded, Bézout
gives a lower bound, including when the denominator has nonsplit factors. -/
theorem Certificate.at_tie (h : Certificate P Q F G V d) (L : Route P Q)
    (hf : F≠0) (hg : G≠0) (hh : L.wt F=L.wt G) (hq : L.wt Q≤0) :
    ↑d*L.wt G ≤ L.wt V := by
  obtain ⟨k,S,C,E,hs,he⟩ := h
  have hs' : Polynomial.aeval P S≠0 :=
    fun e => (L.base hs).ne ((congrArg L.f e).trans (map_zero _))
  have hv := mul_ne_zero hs' (pow_ne_zero (k+d) hg)
  rw [he] at hv
  have ht (i : ℕ) (hi : i≤k) :
      score k i (L.wt F) (L.wt G)≤↑k*L.wt G := by
    rw [score_eq hi,hh,sub_self,mul_zero,add_zero]
  have ha : L.wt (form P C k F G*Q+form P E k F G)≤↑k*L.wt G := by
    apply add_limit L (left_ne_zero_of_mul hv) _ (fun hn => L.limit hf hg hn ht)
    intro hn
    have hn' := left_ne_zero_of_mul hn
    rw [L.wt_mul hn' (right_ne_zero_of_mul hn)]
    exact (add_le_of_nonpos_right hq).trans (L.limit hf hg hn' ht)
  have e := congrArg L.wt he
  rw [L.wt_mul hs' (pow_ne_zero _ hg),L.base_wt hs,L.wt_pow hg,
    L.wt_mul (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv),Nat.cast_add,add_mul] at e
  omega

theorem Presentation.control (h : Presentation P Q F G A B d)
    (hf : F≠0) (hg : G≠0) (hw : ∀ M : Pole P Q, M.wt F≠M.wt G)
    (hi : i≤d) (hn : B i≠0) (L : Route P Q) :
    score d i (L.wt F) (L.wt G) ≤ L.wt (form P B d F G) := by
  by_cases e : L.wt F=L.wt G
  · have hq : L.wt Q≤0 := le_of_not_gt fun he => hw ⟨L,he⟩ e
    rw [score_eq hi,e,sub_self,mul_zero,add_zero]
    exact h.bezout.at_tie L hf hg e hq
  exact L.dominates hf hg hi hn e

theorem Presentation.at_infinity [CharZero K] (h : Presentation P Q F G A B d)
    (hf : F≠0) (hg : G≠0) {L : Pole P Q} (hl : L.wt G<L.wt F) : B d=0 := by
  by_contra hn
  have hb := L.dominates hf hg le_rfl hn hl.ne'
  have hx (j : ℕ) (hj : j≤d) :
      score d j (L.wt F) (L.wt G)≤score d d (L.wt F) (L.wt G) := by
    rcases hj.eq_or_lt with e|e
    · rw [e]
    exact (score_up hl e le_rfl).le
  have hn' : form P A d F G≠0 := h.equation.symm ▸ mul_ne_zero L.lens.q_ne h.denominator
  have he := L.limit hf hg hn' hx
  rw [h.equation,L.wt_mul L.lens.q_ne h.denominator] at he
  exact (not_lt.mpr (he.trans hb)) (lt_add_of_pos_left _ L.positive)

end
end TruthMines.JacobianIntermediate
