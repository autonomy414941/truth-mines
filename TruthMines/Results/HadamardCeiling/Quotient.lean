module

public import TruthMines.Results.HadamardCeiling.FirstMoment
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fintype.Card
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
Keep the top row and any number of further bits. Every surviving step
still has a uniform top row. Its coset can therefore be represented
by a point with top row zero, uniquely and with no exceptional masks.
-/

variable {m n l : ℕ} {X I J A B : Type} [MetricSpace X]
    [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem mean_onto [AddCommGroup A] [AddCommGroup B] (p : A →+ B)
    (hp : Function.Surjective p) (g : B → ℝ) : (𝔼 x, g (p x)) = 𝔼 y, g y := by
  have h (y : B) : (𝔼 x, g (p x + y)) = 𝔼 x, g (p x) := by
    obtain ⟨a, rfl⟩ := hp y
    simpa only [map_add] using shift_right a (fun x => g (p x))
  have hd : (𝔼 y, 𝔼 x, g (p x + y)) = 𝔼 x, g (p x) := by
    simp only [h, Fintype.expect_const]
  rw [← hd, expect_comm]
  simp only [shift_mean _ g, Fintype.expect_const]

def pieces (e : Fin l ↪ Fin m × Fin n) : Rows m n →+ Word l where
  toFun x i := x (e i).1 (e i).2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pieces_onto (e : Fin l ↪ Fin m × Fin n) : Function.Surjective (pieces e) := by
  intro y
  let g := Function.extend e y (fun _ => 0)
  refine ⟨fun i j => g (i,j), ?_⟩
  funext i
  change g (e i) = y i
  exact e.injective.extend_apply y (fun _ => 0) i

abbrev Cut (n l : ℕ) := Word n × Word l
abbrev Tags (m n l : ℕ) := Cut n l × Word m

variable (p : Rows m n →+ Word l)

def keep : Board m n →+ Cut n l where
  toFun x := (x.1, p x.2)
  map_zero' := Prod.ext rfl (map_zero p)
  map_add' _ _ := Prod.ext rfl (map_add p _ _)

def cosets (u : Word m) : Word l × Word n ≃ Cut n l :=
  (Equiv.prodComm _ _).trans
    (Equiv.prodCongrRight fun r => Equiv.addRight (p (inc u r).2))

def high : (Word m × Word l) × Word n ≃ Tags m n l :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongrRight fun u => cosets p u).trans (Equiv.prodComm _ _))

def low (m n l : ℕ) : Cut n l × Word m ≃ Tags m n l := Equiv.refl _

def band (e : B × A ≃ I) (f : I → X) : ℝ :=
  𝔼 b, spread fun a => f (e (b,a))

theorem band_move [Nonempty A] (e : B × A ≃ I) (f g : I → X) :
    band e f ≤ band e g + 2*motion f g := by
  unfold motion
  rw [← change_mean e (fun x => dist (f x) (g x)), mean_prod]
  unfold band
  rw [mul_expect, ← expect_add_distrib]
  exact mean_le fun b => spread_move (fun a => f (e (b,a))) (fun a => g (e (b,a)))


private theorem coset_add (u : Word m) (w : Word l) (r v : Word n) :
    cosets p u (w,r) + keep p (inc u v) = cosets p u (w,r+v) := by
  change (r, w + p (inc u r).2) + (v, p (inc u v).2) = (r+v, w+p (inc u (r+v)).2)
  rw [map_add, Prod.snd_add, map_add]
  exact Prod.ext rfl (add_assoc _ _ _)

private theorem on_coset (u : Word m) (f : Cut n l → X) :
    (𝔼 v : Word n, 𝔼 x, dist (f x) (f (x+keep p (inc u v)))) = band (cosets p u) f := by
  rw [expect_comm, ← change_mean (cosets p u) (fun x =>
    𝔼 v : Word n, dist (f x) (f (x+keep p (inc u v)))), mean_prod]
  unfold band spread
  refine mean_eq _ _ fun w => mean_eq _ _ fun r => ?_
  simp_rw [coset_add]
  exact shift_mean r (fun z => dist (f (cosets p u (w,r))) (f (cosets p u (w,z))))

theorem projected [CompleteSpace X] (hX : CN X) (hp : Function.Surjective p)
    (f : Cut n l → X) {t : ℕ} (ht : 256*((m:ℝ)+1)^2 ≤ 2^t) :
    spread f ≤ rate m t * (𝔼 u : Word m, band (cosets p u) f) := by
  have hs : Function.Surjective (keep p) := by
    rintro ⟨x,y⟩
    obtain ⟨z,rfl⟩ := hp y
    exact ⟨(x,z), rfl⟩
  have h1 : spread (f ∘ keep p) = spread f := by
    unfold spread
    rw [← mean_onto _ hs (fun x => 𝔼 y, dist (f x) (f y))]
    exact mean_eq _ _ fun x => mean_onto _ hs (fun y => dist (f (keep p x)) (f y))
  have h2 : bill (f ∘ keep p) = 𝔼 u : Word m, band (cosets p u) f := by
    refine mean_eq _ _ fun u => ?_
    rw [← on_coset]
    refine mean_eq _ _ fun v => ?_
    simp only [price, profile, Function.comp_apply, map_add]
    exact mean_onto _ hs (fun x => dist (f x) (f (x+keep p (inc u v))))
  rw [← h1, ← h2]
  exact first_moment hX _ ht

private theorem fixed_tag [Nonempty I] [Nonempty J] (f : I × J → X) :
    spread f ≤ (𝔼 a, spread (fun i => f (i,a))) + 2*band (Equiv.refl (I × J)) f := by
  have h : spread f ≤ 𝔼 a : J, (spread (fun z : I × J => f (z.1,a)) +
      2*motion f (fun z => f (z.1,a))) :=
    le_expect univ_nonempty fun a _ => spread_move _ _
  have hp (a : J) : spread (fun z : I × J => f (z.1,a)) = spread (fun i => f (i,a)) := by
    unfold spread
    simp only [mean_prod, Fintype.expect_const]
  simp_rw [hp, expect_add_distrib, ← mul_expect] at h
  have hd : (𝔼 a : J, motion f (fun z => f (z.1,a))) = band (Equiv.refl (I × J)) f := by
    unfold motion
    rw [expect_comm, mean_prod]
    rfl
  rwa [hd] at h


theorem split_first [CompleteSpace X] (hX : CN X) (hp : Function.Surjective p)
    (f : Tags m n l → X) {t : ℕ} (ht : 256*((m:ℝ)+1)^2 ≤ 2^t) :
    spread f ≤ rate m t * band (high p) f + (2+2*rate m t) * band (low m n l) f := by
  let g : Word m → Cut n l → X := fun a x => f (x,a)
  have h : spread f ≤ (𝔼 a, spread (g a)) + 2*band (low m n l) f := fixed_tag f
  have h0 := mean_le fun a => projected p hX hp (g a) ht
  rw [← mul_expect] at h0
  have h1 := mean_le fun a : Word m => mean_le fun u : Word m =>
    band_move (cosets p u) (g a) (g u)
  simp_rw [expect_add_distrib, ← mul_expect, Fintype.expect_const] at h1
  have h2 : (𝔼 u, band (cosets p u) (g u)) = band (high p) f := by
    unfold band
    conv_rhs => rw [mean_prod]
    rfl
  have h3 : (𝔼 a, 𝔼 u, motion (g a) (g u)) = band (low m n l) f := by
    unfold motion
    conv_lhs =>
      enter [2, a]
      rw [expect_comm]
    rw [expect_comm]
    rfl
  rw [h2,h3] at h1
  linarith only [h, h0, mul_le_mul_of_nonneg_left h1
    (show 0 ≤ rate m t by linarith [rate_one m t])]

end TruthMines.Results.HadamardCeiling
