module

public import TruthMines.Results.HadamardCeiling.Rectangles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical


variable {I J A B X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
variable [PseudoMetricSpace X]

def drift (f g : I → X) : ℝ := 𝔼 x, dist (f x) (g x)^2

theorem drift_nonneg (f g : I → X) : 0 ≤ drift f g :=
  expect_nonneg fun _ _ => sq_nonneg _

/-- Resample the second argument after relabelling by an equivalence. -/
def fibre (e : B × A ≃ I) (f : I → X) : ℝ :=
  𝔼 b, pair fun a => f (e (b,a))

theorem moveEstimate (a b c d : X) {q : ℝ} (hq : 0 < q) :
    dist a d ^ 2 ≤ (1+1/q)*dist b c ^ 2 +
      2*(q+1)*(dist a b ^ 2 + dist d c ^ 2) := by
  have ht : dist a d ≤ dist b c + (dist a b + dist d c) := by
    linarith [dist_triangle a b d, dist_triangle b c d, dist_comm d c]
  have ht' := pow_le_pow_left₀ dist_nonneg ht 2
  refine ht'.trans ?_
  have hsq : (dist a b + dist d c)^2 ≤ 2*(dist a b^2+dist d c^2) := by
    nlinarith [sq_nonneg (dist a b - dist d c)]
  field_simp
  nlinarith only [sq_nonneg (dist b c-q*(dist a b+dist d c)),
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ q*(q+1) by positivity)]

theorem pair_move [Nonempty I] (f g : I → X) {q : ℝ} (hq : 0 < q) :
    pair f ≤ (1+1/q)*pair g + 4*(q+1)*drift f g := by
  have h := mean_le fun i => mean_le fun j => moveEstimate (f i) (g i) (g j) (f j) hq
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at h
  unfold pair drift
  linarith

theorem fibre_move [Nonempty A] (e : B × A ≃ I) (f g : I → X)
    {q : ℝ} (hq : 0 < q) :
    fibre e f ≤ (1+1/q)*fibre e g + 4*(q+1)*drift f g := by
  unfold drift
  rw [← change_mean e (fun x => dist (f x) (g x)^2), mean_prod]
  unfold fibre
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  exact mean_le fun b => pair_move (fun a => f (e (b,a))) (fun a => g (e (b,a))) hq

theorem drift_equiv (e : J ≃ I) (f g : I → X) :
    drift (f ∘ e) (g ∘ e) = drift f g :=
  change_mean e (fun i => dist (f i) (g i)^2)

private theorem forget_second [Nonempty J] (f : I → X) :
    pair (fun z : I × J => f z.1) = pair f := by
  unfold pair
  simp only [mean_prod, Fintype.expect_const]



variable {m n : ℕ}

abbrev Label (m n : ℕ) := Board m n × Word m
abbrev Rows (m n : ℕ) := Fin m → Word n

def grid (u : Word m) : Rows m n × Word n ≃ Board m n :=
  (Equiv.prodComm _ _).trans
    (Equiv.prodCongrRight fun r => Equiv.addRight (inc u r).2)

def largeFibre (m n : ℕ) : (Word m × Rows m n) × Word n ≃ Label m n :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongrRight fun u => grid u).trans (Equiv.prodComm _ _))

def smallFibre (m n : ℕ) : Board m n × Word m ≃ Label m n := Equiv.refl _

private theorem grid_add (u : Word m) (w : Rows m n) (r v : Word n) :
    grid u (w,r)+inc u v = grid u (w,r+v) := by
  change (r, w+(inc u r).2) + inc u v = (r+v, w+(inc u (r+v)).2)
  rw [map_add]
  exact Prod.ext rfl (add_assoc _ _ _)

private theorem walk (u : Word m) (f : Board m n → X) :
    (𝔼 v : Word n, 𝔼 x, dist (f x) (f (x+inc u v))^2) = fibre (grid u) f := by
  rw [expect_comm, ← change_mean (grid u) (fun x =>
    𝔼 v : Word n, dist (f x) (f (x+inc u v))^2), mean_prod]
  unfold fibre pair
  refine mean_eq _ _ fun w => mean_eq _ _ fun r => ?_
  simp_rw [grid_add]
  exact shift_mean r (fun z => dist (f (grid u (w,r))) (f (grid u (w,z)))^2)

private theorem rect_fibre (hX : Quadrilateral X) (f : Board m n → X) :
    pair f ≤ (m+1 : ℝ) * (𝔼 u : Word m, fibre (grid u) f) := by
  have h := rectangle hX f
  simp_rw [walk] at h
  exact h


private def slice (f : Label m n → X) (u : Word m) (x : Board m n) : X := f (x,u)

private theorem freeze [Nonempty I] [Nonempty J] (f : I × J → X) {q : ℝ} (hq : 0 < q) :
    pair f ≤ (1+1/q) * (𝔼 a, pair (fun i => f (i,a))) +
      4*(q+1)*fibre (Equiv.refl (I × J)) f := by
  have h : pair f ≤ 𝔼 a : J, ((1+1/q) * pair (fun z : I × J => f (z.1,a)) +
      4*(q+1)*drift f (fun z => f (z.1,a))) :=
    le_expect univ_nonempty fun a _ => pair_move _ _ hq
  have hp (a : J) : pair (fun z : I × J => f (z.1,a)) = pair (fun i => f (i,a)) :=
    forget_second (J := J) (fun i => f (i,a))
  simp_rw [hp, expect_add_distrib, ← mul_expect] at h
  have hd : (𝔼 a : J, drift f (fun z => f (z.1,a))) = fibre (Equiv.refl (I × J)) f := by
    unfold drift
    rw [expect_comm, mean_prod]
    rfl
  rwa [hd] at h

private theorem self_compare (hX : Quadrilateral X) (f : Label m n → X)
    {q : ℝ} (hq : 0 < q) :
    (𝔼 a, pair (slice f a)) ≤ (m+1 : ℝ) *
      ((1+1/q) * fibre (largeFibre m n) f + 4*(q+1)*fibre (smallFibre m n) f) := by
  have h := mean_le fun a => rect_fibre hX (slice f a)
  rw [← mul_expect] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 := mean_le fun a : Word m => mean_le fun u : Word m =>
    fibre_move (grid u) (slice f a) (slice f u) hq
  simp_rw [expect_add_distrib, ← mul_expect, Fintype.expect_const] at h1
  have h2 : (𝔼 u, fibre (grid u) (slice f u)) = fibre (largeFibre m n) f := by
    unfold fibre
    conv_rhs => rw [mean_prod]
    rfl
  have h3 : (𝔼 a, 𝔼 u, drift (slice f a) (slice f u)) = fibre (smallFibre m n) f := by
    unfold drift
    conv_lhs =>
      enter [2, a]
      rw [expect_comm]
    rw [expect_comm]
    rfl
  rwa [h2, h3] at h1

def bigK (m q : ℝ) := (1+1/q)^2*(m+1)
def smallK (m q : ℝ) := ((1+1/q)*(m+1)+1)*4*(q+1)

/-- Control resampling of a whole label by resampling in two much
smaller fibres, preserving the leading term of the large fibre. -/
theorem split_bound (hX : Quadrilateral X) (f : Label m n → X) {q : ℝ} (hq : 0 < q) :
    pair f ≤ bigK m q * fibre (largeFibre m n) f +
      smallK m q * fibre (smallFibre m n) f := by
  have h : pair f ≤ (1+1/q) * (𝔼 a, pair (slice f a)) +
      4*(q+1)*fibre (smallFibre m n) f := freeze f hq
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (self_compare hX f hq) (by positivity)) le_rfl).trans ?_)
  unfold bigK smallK
  exact le_of_eq (by ring)

end TruthMines.Results.HadamardCeiling
