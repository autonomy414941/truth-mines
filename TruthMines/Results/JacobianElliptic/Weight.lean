module

public import TruthMines.Results.JacobianIntermediate.Operations

/-!
# The weight of a fraction and bounds allowing a zero term
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

/-- The fraction weight, with its product and triangle rules. -/
def liftWeight (W : WeightFn (MvPolynomial (Fin 2) K)) : WeightFn (Plane K) where
  val := W.rat
  mul := by
    intro x y hx hy
    simpa only [div_inv_eq_mul,W.rat_inv hy,sub_neg_eq_add] using
      W.rat_div hx (inv_ne_zero hy)
  add := by
    intro x y hx hy hs
    obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
    obtain ⟨U,V,hu,hv,_,he'⟩ := fraction hy
    have eq : x+y=inc (F*V+U*G)/inc (G*V) := by
      rw [he,he',map_add,map_mul,map_mul,map_mul,div_add_div _ _ (inc_ne hg) (inc_ne hv),
        mul_comm (inc G) (inc U)]
    have hn : F*V+U*G≠0 := fun e => hs (by rw [eq,e,map_zero,zero_div])
    rw [W.rat_eq hf hg he,W.rat_eq hu hv he',W.rat_eq hn (mul_ne_zero hg hv) eq,W.mul hg hv]
    have h := W.add (mul_ne_zero hf hv) (mul_ne_zero hu hg) hn
    rw [W.mul hf hv,W.mul hu hg] at h
    omega

theorem lift_inc (W : WeightFn (MvPolynomial (Fin 2) K)) (hf : F≠0) :
    (liftWeight W).val (inc F) = W.val F := by
  change W.rat _=_
  rw [W.rat_eq hf one_ne_zero (by rw [map_one,div_one]),W.one,sub_zero]

section
variable {R : Type*} [Field R] {W : WeightFn R} {r s : ℤ} {u v : R}

theorem value_div (W : WeightFn R) (hu : u≠0) (hv : v≠0) :
    W.val (u/v)=W.val u-W.val v := by
  have h := W.mul (div_ne_zero hu hv) hv
  rw [div_mul_cancel₀ _ hv] at h
  omega

/-- A weight upper bound, valid without a nonvanishing assumption. -/
def AtMost (W : WeightFn R) (r : ℤ) (u : R) : Prop := u≠0 → W.val u≤r

namespace AtMost

theorem weaken (h : AtMost W r u) (ht : r≤s) : AtMost W s u := fun he => (h he).trans ht

theorem add (h : AtMost W r u) (h' : AtMost W r v) : AtMost W r (u+v) := by
  by_cases e : u=0
  · rwa [e,zero_add]
  by_cases e' : v=0
  · rwa [e',add_zero]
  exact fun he => (W.add e e' he).trans (max_le (h e) (h' e'))

theorem neg (h : AtMost W r u) : AtMost W r (-u) := by
  intro he
  rw [W.neg (neg_ne_zero.mp he)]
  exact h (neg_ne_zero.mp he)

theorem sub (h : AtMost W r u) (h' : AtMost W r v) : AtMost W r (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem mul (h : AtMost W r u) (h' : AtMost W s v) : AtMost W (r+s) (u*v) := by
  intro he
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
  rw [W.mul h₁ h₂]
  exact add_le_add (h h₁) (h' h₂)

theorem self (W : WeightFn R) (u : R) : AtMost W (W.val u) u := fun _ => le_rfl

end AtMost
end

end
end TruthMines.JacobianElliptic
