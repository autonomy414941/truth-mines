module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Sections

/-!
# Bihomogeneous relations for the projected graph

Take all products of powers through d of n affine coordinates of
the source and one of the target. Separate homogenization in each
factor gives bidegree (nd,d), with (d+1)^(n+1) candidate sections.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

variable {n d : ℕ} {I K : Type}

abbrev Exps (n d : ℕ) := Index n d × Fin (d+1)

def homogPower {R : Type*} [CommRing R] (e : Fin (d+1)) (x y : R) :=
  x^e.val * y^(d-e.val)

theorem homogPower_scale {R : Type*} [CommRing R] (e : Fin (d+1)) (x y u : R) :
    homogPower e (u*x) (u*y) = u^d * homogPower e x y := by
  rw [homogPower, homogPower, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ e.isLt)]

theorem homogPower_bound (e : Fin (d+1)) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖homogPower e x y‖ ≤ 1 := by
  rw [homogPower, norm_mul, norm_pow, norm_pow]
  apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
  exact pow_le_one₀ (norm_nonneg _) hy

theorem homogPower_analytic (e : Fin (d+1)) {x y : Chart n → ℂ} {p : Chart n}
    (hx : AnalyticAt ℂ x p) (hy : AnalyticAt ℂ y p) :
    AnalyticAt ℂ (fun z => homogPower e (x z) (y z)) p :=
  (hx.fun_pow _).fun_mul (hy.fun_pow _)

variable (a : Fin n → I) (o : I) (j k : K)

def biMon {R : Type*} [CommRing R] (e : Exps n d) (x : I → R) (y : K → R) : R :=
  (∏ i, homogPower (e.1 i) (x (a i)) (x o)) * homogPower e.2 (y j) (y k)

theorem biMon_homogeneous (e : Exps n d) :
    Homogeneous (d*n) d (biMon a o j k e) := by
  intro r s x y
  simp only [biMon, Pi.smul_apply, smul_eq_mul, homogPower_scale,
    Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_mul]
  ring

theorem biMon_along (e : Exps n d) : Along n (biMon a o j k e) := by
  intro p x y hx hy
  apply AnalyticAt.fun_mul
  · exact Finset.analyticAt_fun_prod univ (fun i _ => homogPower_analytic _ (hx (a i)) (hx o))
  · exact homogPower_analytic _ (hy j) (hy k)

theorem biMon_bound [Fintype I] [Fintype K] (e : Exps n d) (x : I → ℂ) (y : K → ℂ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖biMon a o j k e x y‖ ≤ 1 := by
  rw [biMon, norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (homogPower_bound _ ((norm_le_pi_norm _ _).trans hy.le)
      ((norm_le_pi_norm _ _).trans hy.le))).trans ?_
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  exact homogPower_bound _ ((norm_le_pi_norm _ _).trans hx.le) ((norm_le_pi_norm _ _).trans hx.le)

theorem large_degree (N n : ℕ) : ∃ d, N * (d*n+d+1)^n < Fintype.card (Exps n d) := by
  let d := N * (n+1)^n
  refine ⟨d, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, index_card]
  calc
    _ ≤ N * ((d+1) * (n+1))^n := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      nlinarith
    _ = (d+1)^n * d := by rw [mul_pow]; unfold d; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) (by positivity)

theorem relation_power {T : Type} [Fintype I] [Fintype K] {P : Coordinates I T}
    {Q : Coordinates K T} {π : Chart n → T} (A : Cover P Q π)
    (hd : A.centres.card * (d*n+d+1)^n < Fintype.card (Exps n d)) :
    ∃ c : Exps n d → ℂ, c ≠ 0 ∧ ∀ t, ∑ e, c e * biMon a o j k e (P.val t) (Q.val t) = 0 :=
  A.relation _ (biMon_homogeneous a o j k) (biMon_along a o j k)
    (fun t e => biMon_bound _ _ _ _ e _ _ (P.unit t) (Q.unit t)) hd

end Graph

end

end TruthMines.MixedRamification
