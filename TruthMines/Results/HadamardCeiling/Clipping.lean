module

public import TruthMines.Results.HadamardCeiling.RowMixing
public import TruthMines.Results.HadamardCeiling.Comparison
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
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
Clipping at four times the mean distance. A square-root test on the
excess radius controls the cost of the projection without integrating
level sets or assuming an L¹ spectral theorem.
-/

variable {I U A X : Type} [Fintype I] [Fintype U] [Fintype A] [AddCommGroup A]
    [MetricSpace X]

def spread (f : I → X) : ℝ := 𝔼 x, 𝔼 y, dist (f x) (f y)

def motion (f g : I → X) : ℝ := 𝔼 x, dist (f x) (g x)

def toll (G : U → A) (f : A → X) : ℝ := 𝔼 u, 𝔼 x, dist (f x) (f (x+G u))

theorem motion_nn (f g : I → X) : 0 ≤ motion f g := expect_nonneg fun _ _ => dist_nonneg

theorem spread_nn (f : I → X) : 0 ≤ spread f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => dist_nonneg

theorem toll_nn (G : U → A) (f : A → X) : 0 ≤ toll G f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => dist_nonneg

theorem motion_triangle (f g h : I → X) : motion f h ≤ motion f g + motion g h := by
  unfold motion
  rw [← expect_add_distrib]
  exact mean_le fun x => dist_triangle (f x) (g x) (h x)

theorem first_triangle (a b c d : X) : dist a d ≤ dist b c + (dist a b + dist d c) := by
  linarith [dist_triangle a b d, dist_triangle b c d, dist_comm d c]

theorem spread_move [Nonempty I] (f g : I → X) :
    spread f ≤ spread g + 2 * motion f g := by
  have h := mean_le fun x => mean_le fun y => first_triangle (f x) (g x) (g y) (f y)
  simp only [expect_add_distrib, Fintype.expect_const] at h
  unfold spread motion
  linarith

theorem avg_witness [Nonempty I] (h : I → ℝ) : ∃ i : I, h i ≤ 𝔼 j, h j := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ h univ_nonempty
  exact ⟨i, le_expect univ_nonempty hi⟩


private def ramp (t z : ℝ) := Real.sqrt (z-2*t)

private theorem sq_ramp (t z : ℝ) : ramp t z ^ 2 = max (z-2*t) 0 := by
  unfold ramp
  rcases le_total 0 (z-2*t) with h|h
  · rw [Real.sq_sqrt h, max_eq_left h]
  · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h, zero_pow (by decide : 2 ≠ 0)]

private theorem ramp_edge (t : ℝ) (o x y : X) :
    (ramp t (dist x o) - ramp t (dist y o))^2 ≤ dist x y := by
  have hx : 0 ≤ ramp t (dist x o) := Real.sqrt_nonneg _
  have hy : 0 ≤ ramp t (dist y o) := Real.sqrt_nonneg _
  have hs : ramp t (dist x o) ^ 2 ≤ ramp t (dist y o)^2 + dist x y := by
    rw [sq_ramp, sq_ramp, max_le_iff]
    constructor
    · linarith [le_max_left (dist y o - 2*t) 0, dist_triangle x y o]
    · exact add_nonneg (le_max_right _ _) dist_nonneg
  have ht : ramp t (dist y o)^2 ≤ ramp t (dist x o)^2 + dist x y := by
    rw [sq_ramp, sq_ramp, max_le_iff]
    constructor
    · linarith [le_max_left (dist x o - 2*t) 0, dist_triangle y x o, dist_comm x y]
    · exact add_nonneg (le_max_right _ _) dist_nonneg
  rcases le_total (ramp t (dist x o)) (ramp t (dist y o)) with p|p
  · nlinarith [mul_le_mul_of_nonneg_left p hx]
  · nlinarith [mul_le_mul_of_nonneg_left p hy]

private theorem ramp_mean [Nonempty I] (t : ℝ) (ht : 0 < t) (g : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hav : (𝔼 i, g i) ≤ t) :
    (𝔼 i, ramp t (g i)) ^ 2 ≤ (𝔼 i, ramp t (g i)^2)/2 := by
  let a := fun i => if 2*t < g i then (1:ℝ) else 0
  have h (i) : 2*t * a i^2 ≤ g i := by
    dsimp only [a]
    split <;> simp_all only [one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero]
    all_goals linarith [hg i]
  have hh := mean_le h
  rw [← mul_expect] at hh
  have hhalf : (𝔼 i, a i ^ 2) ≤ 1/2 :=
    le_of_mul_le_mul_left (by linarith : 2*t * (𝔼 i, a i ^ 2) ≤ 2*t * (1/2)) (by positivity)
  have hmul (i) : a i * ramp t (g i) = ramp t (g i) := by
    dsimp only [a, ramp]
    split
    · exact one_mul _
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]
  have hc := expect_mul_sq_le_sq_mul_sq univ a (fun i => ramp t (g i))
  simp only [hmul] at hc
  linarith [mul_le_mul_of_nonneg_right hhalf (show 0 ≤ 𝔼 i, ramp t (g i)^2 from
    expect_nonneg fun _ _ => sq_nonneg _)]

private theorem active_tail [Nonempty U] (G : U → A) (hg : Mixes G)
    (f : A → X) (o : X) (t : ℝ) (ht : 0 < t) (hav : (𝔼 x, dist (f x) o) ≤ t) :
    (𝔼 x, ramp t (dist (f x) o)^2) ≤ 56 * toll G f := by
  let g := fun x => ramp t (dist (f x) o)
  have hh : (𝔼 x, g x)^2 ≤ (𝔼 x, g x ^ 2) / 2 :=
    ramp_mean t ht (fun x => dist (f x) o) (fun _ => dist_nonneg) hav
  have h1 : (𝔼 x, walk G g x ^ 2) ≤ 3/4 * (𝔼 x, g x ^ 2) := by
    linarith [hg g]
  have hp (x : A) : (1/8) * g x ^ 2 - (1/7) * walk G g x ^ 2 ≤
      𝔼 u, dist (f x) (f (x + G u)) := by
    have he : g x - walk G g x = 𝔼 u, (g x - g (x+G u)) := by
      rw [expect_sub_distrib, Fintype.expect_const]; rfl
    calc
      _ ≤ (g x - walk G g x) ^ 2 := by
        linarith [sq_nonneg (7*g x - 8*walk G g x)]
      _ ≤ _ := by
        rw [he]
        exact (sq_mean _).trans (mean_le fun u => ramp_edge t o (f x) (f (x+G u)))
  have h := mean_le hp
  rw [expect_sub_distrib, ← mul_expect, ← mul_expect, expect_comm] at h
  change (𝔼 x, g x^2) ≤ 56 * toll G f
  unfold toll
  linarith

/-- A diameter-eight clipping with bounded displacement. -/
theorem clip [CompleteSpace X] [Nonempty U] (hX : CN X) (G : U → A) (hg : Mixes G)
    (f : A → X) (hf : 0 < spread f) :
    ∃ g : A → X, (∀ x y, dist (g x) (g y) ≤ dist (f x) (f y)) ∧
      (∀ x y, dist (g x) (g y) ≤ 8 * spread f) ∧ motion f g ≤ 112 * toll G f := by
  obtain ⟨z, hz⟩ := avg_witness fun z => 𝔼 x, dist (f z) (f x)
  have hz' : (𝔼 x, dist (f x) (f z)) ≤ spread f :=
    le_trans (le_of_eq (mean_eq _ _ fun x => dist_comm (f x) (f z))) hz
  have hc := active_tail G hg f (f z) (spread f) hf hz'
  obtain ⟨P, hb, ha, hi, hP⟩ :=
    hX.projection (show 0 ≤ 4*spread f by positivity) (f z)
  refine ⟨P ∘ f, fun x y => hP _ _, ?_, ?_⟩
  · intro x y
    simp only [Function.comp_apply]
    linarith [hb (f x), hb (f y), dist_triangle (P (f x)) (f z) (P (f y)),
      dist_comm (f z) (P (f y))]
  · have e (x) : dist (f x) (P (f x)) ≤ 2*ramp (spread f) (dist (f x) (f z)) ^ 2 := by
      by_cases h : dist (f x) (f z) ≤ 4*spread f
      · rw [hi _ h]; positivity
      rw [sq_ramp]
      linarith [ha (f x), le_max_left (dist (f x) (f z) - 2*spread f) 0]
    have he := mean_le e
    rw [← mul_expect] at he
    exact he.trans (by linarith)

end TruthMines.Results.HadamardCeiling
