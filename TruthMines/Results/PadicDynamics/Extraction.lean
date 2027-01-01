module

public import TruthMines.Results.PadicDynamics.Projection
import TruthMines.Core.LinearAlgebra.GreedyBasis.Threshold
import TruthMines.Core.NumberTheory.Transcendence.Shared.PrecisionBounds
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Uniform accuracy of coefficient extraction

In a free family, sufficiently good approximation at a given place
forces good approximation of every coefficient there. The bound does
not depend on the shifts, their number, their marked places, or their
height constants.
-/

public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open Core.LinearAlgebra.ThresholdBasis (rows row_selection)
open Core.NumberTheory.Transcendence.PrecisionBounds (cancel_dimension)
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Fintype A] [Sampling]
  {x c : A → ℕ → K}

private theorem upper (v : Place K) (hm : ∀ a, Moderate (x a)) (T : ProductTable x c) :
    ∀ᶠ n in along, ∀ f : T.J → T.J ⊕ T.I, LinearIndependent K (rows (T.C ()) ∘ f) →
      (∀ j, (∑ k, rows (T.C ()) (f j) k * T.v k n) ≠ 0) ∧
      (∑ j, localSize v (T.v j n)) -
        (∑ j, localSize v (∑ k, rows (T.C ()) (f j) k * T.v k n)) ≤
          2 * Fintype.card T.J * (∑ i, height (x i n)) + n := by
  refine eventually_all.mpr fun f => ?_
  by_cases h : LinearIndependent K (rows (T.C ()) ∘ f)
  · exact (basis_upper_at v T.right hm T.a T.factor T.decomp _ h).mono fun _ hn _ => hn
  · exact Eventually.of_forall fun _ h' => (h h').elim

variable {S : Submonoid (ℕ → K)}

private theorem precision_cost (v : Place K) (hm : ∀ a, Moderate (x a))
    (hx : FreeOn S x) (hc : ∀ a, c a ∈ coeffOn S) (T : ProductTable x c)
    (hu : ∀ i, T.u i ∈ S) (ht : ∀ j, T.t j ∈ S)
    {H : ℝ} (hH : 0 ≤ H) (hh : ∀ᶠ n in along, (∑ i, height (x i n)) ≤ H * n)
    (a : A) {R W : ℝ} (hl : ¬ Tiny v R (c a)) (hs : Tiny v W (∑ b, x b * c b)) :
    v.weight * W ≤ v.weight * R + 2 + H + (4 * Fintype.card A * H + 1) := by
  let C := v.weight * R + 2 + H
  let w := v.weight * W
  let M := T.C ()
  suffices ∀ᶠ _ : ℕ in along, w ≤ C + (4 * Fintype.card A * H + 1) from
    this.exists.choose_spec
  filter_upwards [projected_restrictions_on v hx hc T hu ht a hl hh,upper v hm T,hs.upper,hh,
    (eventually_gt_atTop 0).filter_mono along_le,T.eval] with n hr hm' hs' hh' hn he
  let e (j : T.J) := localSize v (T.v j n)
  let s (i : T.I) := localSize v (T.u i n)
  obtain ⟨g,hg,hgain⟩ := row_selection (⊤ : Submodule K K) M (fun _ _ => trivial)
    e s (w * n) (C * n) (fun r =>
      hr {i | s i - w * n ≤ r ∧ r < s i - C * n} {j | r < e j} r
        (fun _ h => h.2) (fun _ h => le_of_not_gt h))
  obtain ⟨hne,hb⟩ := hm' g hg
  have hle : (∑ j, localSize v (∑ k, rows M (g j) k * T.v k n)) ≤
      ∑ j, Sum.elim e (fun i => s i - w * n) (g j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := hne j
    cases h : g j with
    | inl k => simp [rows, Pi.single_apply, e]
    | inr i =>
      rw [h] at hj
      simp only [M, rows, Sum.elim_inr, he] at hj ⊢
      rw [localSize_mul v (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj)]
      exact (add_le_add_left (hs' (left_ne_zero_of_mul hj)) _).trans_eq (by
        dsimp [w,s]; ring)
  rw [finrank_top, Module.finrank_self, Nat.cast_one, one_mul] at hgain
  have h := cancel_dimension (D := 1) Fintype.card_pos hn T.dim zero_le_one hH hh'
    (hgain.trans (by rw [one_mul]; exact (sub_le_sub_left hle _).trans hb))
  simpa only [one_mul] using h

/-- The precision loss depends only on the height budget and the number
of blocks, even when the shifts vary with the table. -/
theorem FreeOn.accuracy_bound (hx : FreeOn S x) (hS : S ≤ shifts K)
    (hm : ∀ a, Moderate (x a)) (hx' : ∃ a, atScale (x a) ≠ 0) (v : Place K)
    {H R W : ℝ} (hH : 0 ≤ H) (hh : ∀ᶠ n in along, (∑ i, height (x i n)) ≤ H * n)
    (hW : v.weight * R + 2 + H + (4 * Fintype.card A * H + 1) < v.weight * W)
    (hc : ∀ a, c a ∈ coeffOn S) (hs : Tiny v W (∑ a, x a * c a)) (a : A) :
    Tiny v R (c a) := by
  by_contra hl
  have hp : (∑ b, x b * c b) ∈ shiftedBy S x :=
    Submodule.sum_mem _ fun b _ => mul_mem_shiftedBy x b (hc b)
  obtain ⟨T,hu,ht⟩ := make_table_nonzero hS x hx' (fun _ : Unit => ∑ b, x b * c b)
    (fun _ => hp)
  exact hW.not_ge (precision_cost v hm hx hc T hu ht hH hh a hl hs)

/-- Extract any coefficient with a prescribed exponential accuracy. -/
theorem FreeOn.accuracy (hx : FreeOn S x) (hS : S ≤ shifts K) (hm : ∀ a, Moderate (x a))
    (hx' : ∃ a, atScale (x a) ≠ 0) (v : Place K) (R : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ c : A → ℕ → K, (∀ a, c a ∈ coeffOn S) →
      Tiny v W (∑ a, x a * c a) → ∀ a, Tiny v R (c a) := by
  obtain ⟨H,hH,hh⟩ := height_sum hm
  let B := v.weight * R + 2 + H + (4 * Fintype.card A * H + 1)
  let W := (max 0 B + 1) / v.weight
  have hW : B < v.weight * W := by
    dsimp only [W]
    rw [mul_div_cancel₀ _ v.weight_pos.ne']
    exact (le_max_right ..).trans_lt (lt_add_one _)
  exact ⟨W, div_nonneg (by positivity) v.weight_pos.le,
    fun _ => FreeOn.accuracy_bound hx hS hm hx' v hH.le hh hW⟩

/-- Extract any coefficient with a prescribed exponential accuracy. -/
theorem Free.accuracy (hx : Free x) (hm : ∀ a, Moderate (x a))
    (hx' : ∃ a, atScale (x a) ≠ 0) (v : Place K) (R : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ c : A → ℕ → K, (∀ a, c a ∈ coeff K) →
      Tiny v W (∑ a, x a * c a) → ∀ a, Tiny v R (c a) :=
  FreeOn.accuracy (S := shifts K) hx le_rfl hm hx' v R

end TruthMines.PadicDynamics
