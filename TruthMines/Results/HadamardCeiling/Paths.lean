module

public import TruthMines.Results.HadamardCeiling.Fibres
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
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
A time interval [0,s] carries one horizontal permutation at each
time strictly below s, together with the paths joining times at
unchanged labels. Subintervals share their endpoint.
-/

abbrev Layers (I : Type) := ℕ → Equiv.Perm I

variable {I A B X : Type} [Fintype I] [Fintype A] [Fintype B] [PseudoMetricSpace X]

def row (p : Layers I) (f : ℕ → I → X) (t : ℕ) : ℝ :=
  drift (f t) (f t ∘ p t) + drift (f t) (f (t+1))

def energy (p : Layers I) (s : ℕ) (f : ℕ → I → X) : ℝ :=
  ∑ t ∈ range s, row p f t

theorem energy_nonneg (p : Layers I) (s : ℕ) (f : ℕ → I → X) : 0 ≤ energy p s f :=
  sum_nonneg fun _ _ => add_nonneg (drift_nonneg _ _) (drift_nonneg _ _)

def Controls (p : Layers I) (s : ℕ) (C : ℝ) : Prop :=
  ∀ (X : Type) [PseudoMetricSpace X], Quadrilateral X →
    ∀ f : ℕ → I → X, pair (f 0) ≤ C * energy p s f

def liftLayers (e : B × A ≃ I) (p : Layers A) : Layers I := fun t =>
  e.symm.trans ((Equiv.prodCongr (Equiv.refl B) (p t)).trans e)

private theorem mean_fibre (e : B × A ≃ I) (g : I → ℝ) :
    (𝔼 b, 𝔼 a, g (e (b,a))) = 𝔼 x, g x := by
  rw [← change_mean e g, mean_prod]

private theorem lift_energy (e : B × A ≃ I) (p : Layers A) (s : ℕ) (f : ℕ → I → X) :
    (𝔼 b, energy p s (fun t a => f t (e (b,a)))) = energy (liftLayers e p) s f := by
  unfold energy
  rw [expect_sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold row drift
  rw [expect_add_distrib]
  refine congrArg₂ (· + ·) ?_ (mean_fibre e (fun i => dist (f t i) (f (t+1) i)^2))
  rw [← mean_fibre e (fun i => dist (f t i) ((f t ∘ liftLayers e p t) i)^2)]
  simp only [Function.comp_apply, liftLayers, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  rfl

private theorem fibre_layer {p : Layers A} {s : ℕ} {C : ℝ}
    (hc : Controls p s C) (hX : Quadrilateral X) (e : B × A ≃ I) (f : ℕ → I → X) :
    fibre e (f 0) ≤ C * energy (liftLayers e p) s f := by
  rw [← lift_energy, mul_expect]
  exact mean_le fun b => hc X hX fun t a => f t (e (b,a))

def offset (f : ℕ → I → X) (i t : ℕ) := f (i+t)


private theorem path_aux (g : ℕ → X) (s : ℕ) : dist (g 0) (g s) ^ 2 ≤
    (s : ℝ) * ∑ i ∈ range s, dist (g i) (g (i+1)) ^ 2 := by
  refine (pow_le_pow_left₀ dist_nonneg (dist_le_range_sum_dist g s) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (range s) (fun _ => (1:ℝ))
    (fun t => dist (g t) (g (t+1)))

theorem path_bound {i s : ℕ} (hi : i ≤ s) (p : Layers I) (f : ℕ → I → X) :
    drift (f 0) (f i) ≤ (s:ℝ) * energy p s f := by
  have h := mean_le fun x => path_aux (fun t => f t x) i
  rw [← mul_expect, expect_sum_comm] at h
  refine h.trans ?_
  apply mul_le_mul (by exact_mod_cast hi) _ (by
    exact sum_nonneg fun _ _ => drift_nonneg _ _) (Nat.cast_nonneg s)
  refine (sum_le_sum (g := row p f) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun _ _ _ => add_nonneg (drift_nonneg _ _) (drift_nonneg _ _)))
  exact fun t _ => le_add_of_nonneg_left (drift_nonneg _ _)

def tile (s : ℕ) (p : Layers I) : Layers I := fun t => p (t%s)

private theorem tile_cost (p : Layers I) (r s : ℕ) (f : ℕ → I → X) :
    energy (tile s p) (r*s) f =
      ∑ j ∈ range r, energy p s (offset f (j*s)) := by
  induction r with
  | zero => simp [energy]
  | succ r ih =>
    rw [Nat.succ_mul, sum_range_succ]
    unfold energy at ih ⊢
    rw [sum_range_add, ih]
    refine congrArg (_+·) (sum_congr rfl ?_)
    intro t ht
    have ht' := mem_range.mp ht
    have hmod : (r*s+t)%s = t := by
      rw [Nat.mul_comm r s, Nat.mul_add_mod, Nat.mod_eq_of_lt ht']
    simp only [row, tile, offset, hmod, Nat.add_assoc]

def stack (p q : Layers I) (r s : ℕ) : Layers I := fun t =>
  if t < r*s then tile s p t else q (t-r*s)

theorem stack_cost (p q : Layers I) (r s t : ℕ) (f : ℕ → I → X) :
    energy (stack p q r s) (r*s+t) f =
      (∑ j ∈ range r, energy p s (offset f (j*s))) + energy q t (offset f (r*s)) := by
  rw [← tile_cost]
  unfold energy
  rw [sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i hi
    simp only [row, stack, ite_eq_left (mem_range.mp hi)]
  · intro i _
    simp only [row, stack, offset, Nat.add_assoc, ite_eq_right (show ¬r*s+i < r*s by omega),
      Nat.add_sub_cancel_left]


/-- Cost of comparison through one of r equally likely intervals of a
path with w edges. -/
def through (q w C r : ℝ) : ℝ := (1+1/q)*C/r + 4*(q+1)*w

private theorem average_cost {r : ℕ} {q w C H D : ℝ} (hr : 0 < r)
    (hq : 0 < q) (hC : 0 ≤ C) (d : ℕ → ℝ) (hd : ∑ i ∈ range r, d i ≤ D)
    (h : ∀ i ∈ range r, H ≤ (1+1/q)*(C*d i) + 4*(q+1)*(w*D)) :
    H ≤ through q w C r * D := by
  have hsum := sum_le_sum h
  have hD := mul_le_mul_of_nonneg_left hd (show 0 ≤ (1+1/q)*C by positivity)
  simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) by positivity)
  rw [through]
  have heq : (r:ℝ) * (((1+1/q)*C/r+4*(q+1)*w)*D) =
      (1+1/q)*C*D + (r:ℝ)*(4*(q+1)*(w*D)) := by
    have hnr : (r:ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hnr]
    ring
  rw [heq]
  linarith only [hsum, hD]

theorem via_intervals [Nonempty A] {p : Layers A} {s : ℕ} {C : ℝ}
    (hc : Controls p s C) (hX : Quadrilateral X) (e : B × A ≃ I)
    (P : Layers I) (f : ℕ → I → X) (start : ℕ → ℕ)
    {q : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    {r w : ℕ} (hr : 0 < r) (hw : ∀ i ∈ range r, start i ≤ w)
    (hd : ∑ i ∈ range r, energy (liftLayers e p) s (offset f (start i)) ≤ energy P w f) :
    fibre e (f 0) ≤ through q w C r * energy P w f := by
  refine average_cost hr hq hC _ hd ?_
  intro i hi
  have hchild := fibre_layer hc hX e (offset f (start i))
  have ha := fibre_move e (f 0) (f (start i)) hq
  exact ha.trans (add_le_add (mul_le_mul_of_nonneg_left hchild (by positivity))
    (mul_le_mul_of_nonneg_left (path_bound (hw i hi) P f) (by positivity)))

end TruthMines.Results.HadamardCeiling
