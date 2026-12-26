module

public import TruthMines.Results.GeometricFractions.Window

/-!
# Accuracy of finite continued fraction tails

The next tail is propagated with a factor of order z. Iteration gives
arbitrarily high orders of approximation for all the monomials at once.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions.Window

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open Asymptotics

variable {K I : Type} [Field K] {σ : K →+* ℝ} {b : Pattern I K}

private theorem residual (h g t x y z : ℝ) (ht : 1+t ≠ 0)
    (he : (Frame.step t).low y * x = z * (Frame.step t).high y) :
    (h + t/(1+t)*g)*x - z*(-(t/(1+t))*h+(1-t)/(1+t)*g) =
      ((1-t)/(1+t)*z - t/(1+t)*x)*(h*y-g) := by
  change (1+t+t*y)*x = z*(-t+(1-t)*y) at he
  field_simp
  linear_combination h * he

variable (w : Window σ b)

theorem error (hd : ∀ j i, 0 ≤ σ (b.t j i)) (k j : ℕ) (i : I) :
    (fun n => w.h k j i n * w.x j i n - w.g k j i n) =O[atTop] scale σ (w.z j) k := by
  induction k generalizing j with
  | zero => unfold scale; simpa [h,g,sample,Pattern.pair] using w.bound j i
  | succ k ih =>
    have hl := ((isBigO_refl (fun n => σ (w.z j n)) atTop).const_mul_left
      (σ (lower (b.t j i)))).sub ((w.first hd j i).const_mul_left (σ (slope (b.t j i))))
    apply (hl.mul ((ih (j+1)).trans (w.next_scale j k))).congr'
    · filter_upwards [w.next j, w.recurrence j i] with n he hx
      rw [w.h_step he,w.g_step he]
      simp only [slope,lower,map_div₀,map_add,map_sub,map_one]
      exact (residual _ _ _ _ _ _ (by have := hd j i; linarith) hx).symm
    · exact Eventually.of_forall fun _ => by simp [scale,pow_succ']

theorem near (hd : ∀ j i, 0 ≤ σ (b.t j i)) (k j : ℕ) (i : I) :
    Near (scale σ (w.z j) k) (fun n => w.h k j i n * w.x j i n) (w.g k j i) :=
  ⟨((sample_bound (w.small j) _).mul (w.bound j i)).congr_right (by simp),
    sample_bound (w.small j) _, w.error hd k j i⟩

variable [Fintype I] {d : I → ℕ}

def product (d : I → ℕ) (k n : ℕ) := ∏ i, w.h k 0 i n ^ d i

def powers (s : Index d) (n : ℕ) := ∏ i, w.x 0 i n ^ s.exp i

theorem near_poly (hd : ∀ j i, 0 ≤ σ (b.t j i)) (k : ℕ) (s : Index d) :
    Near (scale σ (w.z 0) k) (fun n => w.product d k n * w.powers s n)
      (sample σ (w.z 0) (b.poly d k s)) := by
  let e := scale σ (w.z 0) k
  have hh (i : I) := Near.refl e (show w.h k 0 i =O[atTop] fun _ => (1 : ℝ)
    from sample_bound (w.small 0) _)
  have he := Near.prod (S := univ) (fun i =>
    ((w.near hd k 0 i).pow (s.exp i)).mul ((hh i).pow (d i - s.exp i)))
  have hp : (fun n => w.product d k n * w.powers s n) =
      fun n => ∏ i, (w.h k 0 i n * w.x 0 i n) ^ s.exp i * w.h k 0 i n ^ (d i - s.exp i) :=
    funext fun n => (basisTerm_eq (fun i => w.h k 0 i n) _ (fun i => w.x 0 i n)
      (fun _ => rfl) s).symm
  have hq : sample σ (w.z 0) (b.poly d k s) =
      fun n => ∏ i, w.g k 0 i n ^ s.exp i * w.h k 0 i n ^ (d i - s.exp i) := by
    funext n
    simp only [sample,Pattern.poly,basisTerm,Polynomial.eval_prod,map_prod,map_mul,map_pow,
      Polynomial.eval_mul,Polynomial.eval_pow,h,g]
  rw [hp,hq]
  exact he

theorem near_pade (hd : ∀ j i, 0 ≤ σ (b.t j i)) {k : ℕ} (s : Index d) (Q R : K[X])
    (hp : Agree k ((Q : K⟦X⟧) * b.terms d s) R) :
    Near (scale σ (w.z 0) k)
      (fun n => sample σ (w.z 0) Q n * (w.product d k n * w.powers s n))
      (sample σ (w.z 0) R) := by
  have hq := (Near.refl _ (sample_bound (w.small 0) Q)).mul (w.near_poly hd k s)
  apply hq.trans
  have he : Agree k (↑(Q * b.poly d k s) : K⟦X⟧) R := by
    rw [Polynomial.coe_mul]
    exact ((Agree.refl _ _).mul ((b.matches_poly d k s).mono (by omega)).symm).trans hp
  have hf := Near.of_agree (w.small 0) he
  unfold sample at hf ⊢
  simpa only [Polynomial.eval_mul,map_mul] using hf

end TruthMines.GeometricFractions.Window

