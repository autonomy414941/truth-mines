module

public import TruthMines.Results.JacobianElliptic.Flow
public import TruthMines.Results.JacobianElliptic.Weight

/-!
# Growth of an invariant differential in any integer weight
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

/-- Constants have weight zero, and differentiating costs at most b. -/
structure Estimate (P : MvPolynomial (Fin 2) K) (W : WeightFn (Plane K)) (r : ℤ) : Prop where
  scalar : ∀ c : K, c≠0 → W.val (inc (MvPolynomial.C c))=0
  bound : ∀ {x}, x≠0 → AtMost W (W.val x+r) (diff P x)

variable {W : WeightFn (Plane K)} {r : ℤ}

theorem Estimate.lift (W : WeightFn (MvPolynomial (Fin 2) K))
    (hc : ∀ c : K, c≠0 → W.val (MvPolynomial.C c)=0)
    (hb : ∀ F, F≠0 → jacobianBracket P F≠0 →
      W.val (jacobianBracket P F)≤W.val F+r) :
    Estimate P (liftWeight W) r := by
  have h (F) (hf : F≠0) :
      AtMost (liftWeight W) ((liftWeight W).val (inc F)+r) (diff P (inc F)) := by
    rw [diff_inc,lift_inc W hf]
    intro hn
    have he := (map_ne_zero_iff inc inc_inj).mp hn
    rw [lift_inc W he]
    exact hb F hf he
  refine ⟨fun c h' => (lift_inc W ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr h')).trans
    (hc c h'),?_⟩
  intro x hx he
  obtain ⟨F,G,hf,hg,_,e⟩ := fraction hx
  have e' : (liftWeight W).val x = (liftWeight W).val (inc F) - (liftWeight W).val (inc G) := by
    rw [e,value_div _ (inc_ne hf) (inc_ne hg)]
  have h₁ := (AtMost.self (liftWeight W) x).mul (h G hg)
  rw [show (liftWeight W).val x+((liftWeight W).val (inc G)+r) =
    (liftWeight W).val (inc F)+r by omega] at h₁
  have h₂ := (h F hf).sub h₁
  have hz : diff P (inc F)-x*diff P (inc G)=inc G*diff P x := by
    rw [e,diff_div P _ (inc_ne hg)]
  rw [hz] at h₂
  have ht := h₂ (mul_ne_zero (inc_ne hg) he)
  rw [(liftWeight W).mul (inc_ne hg) he] at ht
  omega

theorem weighted_scale {R : Type*} [Field R] (W : WeightFn R) {c x : R}
    (hc : c≠0) (hv : W.val c=0) (hx : x≠0) : W.val (c*x)=W.val x := by
  rw [W.mul hc hx,hv,zero_add]

theorem Estimate.two [CharZero K] (h : Estimate P W r) : W.val 2=0 := by
  simpa only [map_ofNat] using h.scalar 2 (by norm_num)

theorem Estimate.three [CharZero K] (h : Estimate P W r) : W.val 3=0 := by
  simpa only [map_ofNat] using h.scalar 3 (by norm_num)

theorem Estimate.six [CharZero K] (h : Estimate P W r) : W.val 6=0 := by
  simpa only [map_ofNat] using h.scalar 6 (by norm_num)

end
end TruthMines.JacobianElliptic
