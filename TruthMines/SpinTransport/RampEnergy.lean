import TruthMines.SpinTransport.SignedVariance

/-!
# An energy iteration on the dyadic space-time diagonal

The iteration adapts the squared-distance comparison at half scale and
the averaging step with an additive energy budget in Alpöge–Anonymous–Claude,
[verified release](https://math.mit.edu/~drew/alpoge-anon-claude/).
See also the Lean reading edition by GPT Astra, [Cinna Davis](https://itsdavis.com/)
and contributors, specifically
[the half-scale identity](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/Arithmetic/H/HalfScaleDistanceEstimate.lean#L17)
and [the energy step](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/Arithmetic/B/BoxEnergyStepByFiberAveraging.lean#L257).

Here the vectors are normalized time increments. Doubling time averages
a vector with a unitary translate, so its squared norm loses the squared
half-distance. Between two such averaging steps we can widen the spatial
ramps. The signed moment pays for this change by `variance_difference`.
Keeping coefficient one on the old normalized energy is essential. The
total cost is linear in the number of scales, even for narrow ramps.
-/

open Filter Matrix
noncomputable section
namespace TruthMines.SpinTransport

variable {t G : ℝ} {k l j : ℕ}

private lemma half_energy {n : ℕ} (X : Chain n) (t : ℝ) :
    size (step (generator n) (2*t) X)^2 +
      size (step (generator n) t X - flow (generator n) t (step (generator n) t X))^2 =
      4 * size (step (generator n) t X)^2 := by
  rw [step_twice]
  generalize step (generator n) t X = A
  simp only [size_sq, pair_sub_l, pair_sub_r, pair_add_l, pair_add_r, pair_flow (generator_adj n)]
  ring

private lemma variance_double (ht : 0 < t) (k l : ℕ) :
    variance (2*t) k l ≤ 4 * variance t k l := by
  refine le_of_tendsto_of_tendsto (variance_limit (by positivity) 0 k l Axis.z)
    ((variance_limit ht.le 0 k l Axis.z).const_mul 4) (.of_forall fun N => ?_)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (half_energy _ _)

private lemma extend_ramp (ht : 1 ≤ t) (hG : 1 ≤ G) (hC : tailCost ≤ G)
    (hs : signedMoment t ≤ G*t) (hk : 2*l ≤ k) {w : ℕ} (hw : (w:ℝ) = 64*t) :
    variance t k l ≤ variance t k (min l w) + 3*G*t*l := by
  have ht' : 0 < t := by linarith
  have hg : 0 < G := by linarith
  rcases le_total l w with hl | hl
  · rw [min_eq_left hl]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right hl]
  have hv := (abs_le.mp (variance_difference ht' hw.ge hl (by omega : 2*w ≤ k) hk)).2
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*((l:ℝ)-w) by
    have := (Nat.cast_le (α := ℝ)).mpr hl
    linarith)
  have h₂ := mul_le_mul_of_nonneg_left (hC.trans (le_mul_of_one_le_right hg.le ht))
    (Nat.cast_nonneg (α := ℝ) l)
  linarith only [hv, h₁, h₂, show 0 ≤ (w:ℝ)*G*t by positivity]

/-- At time 2^j, charge the width excess only at the last scale.
All earlier costs were paid at widths at most 64 times the elapsed time. -/
private lemma iterate_ramp (hG : 1 ≤ G) (hC : tailCost ≤ G)
    (hs : ∀ i ≤ j, signedMoment (2^i) ≤ G*2^i) (hk : 2*l ≤ k) :
    variance (2^j) k l ≤ 1024*j*G*((2:ℝ)^j)^2 + 16*G*2^j*l := by
  have hg : 0 < G := by linarith
  induction j generalizing l with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add, mul_one]
    refine (variance_ballistic one_pos _ _).2.trans ?_
    rw [one_pow]
    gcongr
  | succ j ih =>
    let w : ℕ := 64*2^j
    have hw : (w:ℝ) = 64*2^j := by unfold w; push_cast; rfl
    have hd := extend_ramp (one_le_pow₀ (by norm_num)) hG hC (hs j (by omega)) hk hw
    have hw' : ((min l w:ℕ):ℝ) ≤ 64*2^j :=
      (Nat.cast_le.mpr (min_le_right l w)).trans_eq hw
    have hi := ih (fun i h => hs i (by omega)) (l := min l w) (by omega)
    rw [pow_succ', Nat.cast_succ]
    refine (variance_double (by positivity) _ _).trans ?_
    linarith only [hd, hi, mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ G*2^j),
      show 0 ≤ G*2^j*l by positivity]

private lemma separate_ramps (ht : 0 < t) (k l : ℕ) :
    variance t k l ≤ 2 * (variance t (k+2*l) l + variance t (2*l) l) := by
  refine le_of_tendsto_of_tendsto (variance_limit ht.le 0 k l Axis.z)
    (((variance_limit ht.le 0 (k+2*l) l Axis.z).add
      (variance_limit ht.le k (2*l) l Axis.z)).const_mul 2) (.of_forall fun N => ?_)
  simp only [Nat.add_zero]
  have he : box (3*N) Axis.z N k l =
      box (3*N) Axis.z N (k+2*l) l - box (3*N) Axis.z (N+k) (2*l) l := by
    rw [box_join, add_sub_cancel_right]
  rw [he, step_sub]
  refine (pow_le_pow_left₀ (size_nn _) (size_sub ..) 2).trans ?_
  exact add_sq_le ..

/-- Uniform in *both* dimensions of the trapezoid. A bound on the signed
moment at dyadic times controls all these localized spin fluctuations. -/
theorem signed_to_ramps (hG : 1 ≤ G) (hC : tailCost ≤ G)
    (hs : ∀ i ≤ j, signedMoment (2^i) ≤ G*2^i) (k l : ℕ) :
    variance (2^j) k l ≤ 4096*j*G*((2:ℝ)^j)^2 + 64*G*2^j*l := by
  refine (separate_ramps (by positivity) k l).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (iterate_ramp hG hC hs (by omega : 2*l ≤ k+2*l))
    (iterate_ramp hG hC hs le_rfl)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end TruthMines.SpinTransport
