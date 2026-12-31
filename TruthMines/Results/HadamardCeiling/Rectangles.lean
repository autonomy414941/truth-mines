module

public import TruthMines.Results.HadamardCeiling.Statement
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
The affine chart of the rank-one walk. All directions have first
coordinate one. A translate of the coordinate simplex gives a basis,
so the leading factor for m label bits is exactly m+1.
-/

abbrev Word (m : ℕ) := Fin m → ZMod 2
abbrev Board (m n : ℕ) := Word n × (Fin m → Word n)

variable {I J X : Type} [Fintype I] [Fintype J]

theorem mean_prod (f : I × J → ℝ) :
    (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← univ_product_univ]
  exact expect_product _ _ _

theorem mean_eq (f g : I → ℝ) (h : ∀ i, f i = g i) :
    (𝔼 i, f i) = 𝔼 i, g i := congrArg (fun u : I → ℝ => 𝔼 x, u x) (funext h)

theorem mean_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i := expect_le_expect fun i _ => h i

theorem change_mean (e : I ≃ J) (f : J → ℝ) :
    (𝔼 i, f (e i)) = 𝔼 j, f j := Fintype.expect_equiv e _ _ fun _ => rfl

theorem shift_mean {A : Type} [AddCommGroup A] [Fintype A] (a : A) (f : A → ℝ) :
    (𝔼 y, f (a+y)) = 𝔼 y, f y := change_mean (Equiv.addLeft a) f

theorem shift_right {A : Type} [AddCommGroup A] [Fintype A] (a : A) (f : A → ℝ) :
    (𝔼 y, f (y+a)) = 𝔼 y, f y := change_mean (Equiv.addRight a) f

theorem word_self {m : ℕ} (u : Word m) : u+u = 0 := by
  funext i
  exact (show ∀ x : ZMod 2, x+x = 0 by decide) (u i)

theorem board_self {m n : ℕ} (u : Board m n) : u+u = 0 := by
  exact Prod.ext (word_self u.1) (funext fun i => word_self (u.2 i))

variable [PseudoMetricSpace X]

section Movement

variable {A : Type} [AddCommGroup A] [Fintype A]

private def moveCost (f : A → X) (u : A) : ℝ :=
  𝔼 x, dist (f x) (f (x+u)) ^ 2

private theorem addCost (hX : Quadrilateral X) (f : A → X) (u v : A) (hu : u+u = 0) :
    moveCost f (u+v) ≤ moveCost f u + moveCost f v := by
  have h := mean_le fun x : A => hX (f x) (f (x+u)) (f (x+(u+v))) (f (x+v))
  simp only [expect_add_distrib] at h
  have hb : (𝔼 x, dist (f (x+u)) (f (x+v)) ^ 2) = moveCost f (u+v) := by
    unfold moveCost
    simpa only [← add_assoc, show ∀ x, x+u+u=x by
      intro x; rw [add_assoc, hu, add_zero]] using
        shift_right u (fun x => dist (f x) (f (x+(u+v))) ^ 2)
  have hc : (𝔼 x, dist (f (x+u)) (f (x+(u+v))) ^ 2) = moveCost f v := by
    simpa only [moveCost, add_assoc] using shift_right u (fun x => dist (f x) (f (x+v)) ^ 2)
  have hd : (𝔼 x, dist (f (x+(u+v))) (f (x+v)) ^ 2) = moveCost f u := by
    unfold moveCost
    rw [← shift_right v (fun x => dist (f x) (f (x+u))^2)]
    exact mean_eq _ _ fun x => by rw [add_assoc x v u, add_comm v u, dist_comm]
  have he : (𝔼 x, dist (f (x+v)) (f x) ^ 2) = moveCost f v :=
    mean_eq _ _ fun x => by rw [dist_comm]
  rw [hb, hc, hd, he] at h
  unfold moveCost at *
  linarith

omit [Fintype I] in
private theorem sumCost (hX : Quadrilateral X) (f : A → X) (ha : ∀ x : A, x+x = 0)
    (v : I → A) (s : Finset I) :
    moveCost f (∑ i ∈ s, v i) ≤ ∑ i ∈ s, moveCost f (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [moveCost]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (addCost hX f _ _ (ha _)).trans (add_le_add le_rfl ih)

private theorem pair_cost (f : A → X) : pair f = 𝔼 x, moveCost f x := by
  unfold pair moveCost
  conv_rhs => rw [expect_comm]
  exact mean_eq _ _ fun x => (shift_mean x (fun z => dist (f x) (f z)^2)).symm

end Movement


variable {m n : ℕ}

/-- The matrix with top row v followed by the rows u_i v. -/
def inc (u : Word m) : Word n →+ Board m n where
  toFun v := (v, fun i => u i • v)
  map_zero' := Prod.ext rfl (funext fun i => smul_zero (u i))
  map_add' a b := Prod.ext rfl (funext fun i => smul_add (u i) a b)

private theorem sum_inc (u : Word m) (r : Word n) (w : Fin m → Word n) :
    inc u (r + ∑ i, w i) + ∑ i, inc (u + Pi.single i 1) (w i) =
      (r, (inc u r).2 + w) := by
  have h (i : Fin m) :
      inc (u + Pi.single i 1) (w i) = inc u (w i) + (0, Pi.single i (w i)) := by
    apply Prod.ext
    · exact (add_zero _).symm
    · funext j
      change (u j + (Pi.single i 1 : Word m) j) • w i =
        u j • w i + (Pi.single i (w i) : Fin m → Word n) j
      rw [add_smul, Pi.single_apply, Pi.single_apply]
      split <;> simp
  have hs : (∑ i, ((0, Pi.single i (w i)) : Board m n)) = (0, w) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  simp_rw [h]
  rw [sum_add_distrib, hs, map_add, map_sum]
  generalize (∑ i, inc u (w i)) = b
  rw [add_assoc, ← add_assoc b b, board_self, zero_add]
  apply Prod.ext
  · exact add_zero _
  · rfl

private theorem uniform_coordinate {B : Type} [Fintype B] [AddCommGroup B]
    (i : Fin m) (g : B → ℝ) :
    (𝔼 w : Fin m → B, g (w i)) = 𝔼 v, g v := by
  calc
    _ = 𝔼 v : B, 𝔼 w : Fin m → B, g (w i + v) := by
      have h (v : B) :
          (𝔼 w : Fin m → B, g (w i + v)) = 𝔼 w : Fin m → B, g (w i) :=
        shift_right (fun _ : Fin m => v) (fun w => g (w i))
      simp_rw [h, Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      simp_rw [shift_mean _ g, Fintype.expect_const]

private theorem basis_average {A B : Type} [Fintype A] [Fintype B]
    [AddCommGroup B] (g : A → ℝ) (T : B × (Fin m → B) ≃ A)
    (w : B → ℝ) (v : Fin m → B → ℝ)
    (h : ∀ (r : B) s, g (T (r,s)) ≤ w (r + ∑ i, s i) + ∑ i, v i (s i)) :
    (𝔼 x, g x) ≤ (𝔼 r, w r) + ∑ i, 𝔼 b, v i b := by
  rw [← change_mean T g, mean_prod, expect_comm]
  refine (mean_le fun s => mean_le fun r => h r s).trans ?_
  have hs (s : Fin m → B) : (𝔼 r, w (r+∑ i, s i)) = 𝔼 r, w r := shift_right _ w
  simp_rw [expect_add_distrib, hs, Fintype.expect_const, expect_sum_comm]
  refine le_of_eq (congrArg ((𝔼 r, w r) + ·) (sum_congr rfl ?_))
  intro i _
  exact uniform_coordinate i (v i)

private def unitWord (i : Fin m) : Word m := Pi.single i 1

private def along (f : Board m n → X) (u : Word m) : ℝ :=
  𝔼 v : Word n, moveCost f (inc u v)

private theorem fixed_basis (hX : Quadrilateral X) (f : Board m n → X) (u : Word m) :
    pair f ≤ along f u + ∑ i : Fin m, along f (u + unitWord i) := by
  let T : Board m n ≃ Board m n :=
    Equiv.prodCongrRight fun r => Equiv.addLeft (inc u r).2
  rw [pair_cost]
  unfold along
  refine basis_average (moveCost f) T (fun z => moveCost f (inc u z))
    (fun i z => moveCost f (inc (u + unitWord i) z)) ?_
  intro r w
  have htw : T (r,w) = (r, (inc u r).2+w) := rfl
  rw [htw, ← sum_inc]
  let v := fun i => inc (u + unitWord i) (w i)
  have h1 := sumCost hX f board_self v univ
  have h2 := addCost hX f (inc u (r + ∑ i, w i)) (∑ i, v i) (board_self _)
  exact h2.trans (add_le_add le_rfl h1)


/-- Square comparison with a uniformly translated coordinate simplex. -/
theorem rectangle (hX : Quadrilateral X) (f : Board m n → X) :
    pair f ≤ (m+1 : ℝ) * (𝔼 u : Word m, 𝔼 v : Word n,
      𝔼 x, dist (f x) (f (x+inc u v)) ^ 2) := by
  have h : pair f ≤ 𝔼 u, (along f u + ∑ i : Fin m, along f (u + unitWord i)) :=
    le_expect univ_nonempty fun u _ => fixed_basis hX f u
  rw [expect_add_distrib, expect_sum_comm] at h
  have hh (i : Fin m) :
      (𝔼 u, along f (u + unitWord i)) = 𝔼 u, along f u :=
    shift_right (unitWord i) (along f)
  simp_rw [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  change pair f ≤ (m+1 : ℝ) * 𝔼 u, along f u
  rw [add_mul, one_mul, add_comm]
  exact h

end TruthMines.Results.HadamardCeiling
