module

public import TruthMines.Results.Quantization.Scores

/-!
# Normal integration by parts and the derivatives of cell probabilities
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

theorem ibp {f g : ℝ → ℝ} (hf : UnitWeight f) (hg : Continuous g)
    {M : ℝ} (hb : ∀ t, ‖g t‖ ≤ M) (hd : ∀ t, HasDerivAt f (g t) t) :
    (∫ t, g t ∂normal) = ∫ t, t*f t ∂normal := by
  have hi := bell_int.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb)
  have hj := bell_moment.neg.mul_bdd hf.cont.aestronglyMeasurable (ae_of_all _ hf.norm_le)
  have hk := bell_int.mul_bdd hf.cont.aestronglyMeasurable (ae_of_all _ hf.norm_le)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := bell) (v := f)
    (u' := fun t => -t*bell t) (v' := g) (fun t _ => bell_deriv t) (fun t _ => hd t) hi
    (by change Integrable (fun t => -t*bell t*f t); simpa only [neg_mul, Pi.neg_apply] using! hj) hk
  rw [normal_integral, normal_integral, h, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; ring)

theorem bounded_deriv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : ℝ → X → ℝ} {M t : ℝ}
    (hi : ∀ r, Integrable (f r) μ) (hm : ∀ r, Measurable (g r))
    (hb : ∀ r x, ‖g r x‖ ≤ M) (hd : ∀ r x, HasDerivAt (fun s => f s x) (g r x) r) :
    HasDerivAt (fun s => ∫ x, f s x ∂μ) (∫ x, g t x ∂μ) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g) univ_mem
    (Eventually.of_forall fun r => (hi r).aestronglyMeasurable) (hi t)
    (hm t).aestronglyMeasurable (ae_of_all _ fun x r _ => hb r x)
    (integrable_const M) (ae_of_all _ fun x r _ => hd r x)).2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def partialWall (S : Finset ι) (y : ι → ℝ) (t : ℝ) (k : ι) :=
  bell (t-y k) * wall (S.erase k) y t

def rim (S : Finset ι) (y : ι → ℝ) (t : ℝ) :=
  ∑ k ∈ S, partialWall S y t k

theorem partialWeight {X : Type*} [TopologicalSpace X] (S : Finset ι)
    {y : X → ι → ℝ} {t : X → ℝ} (hy : Continuous y) (ht : Continuous t) (k : ι) :
    UnitWeight (fun x => partialWall S (y x) (t x) k) :=
  (bell_weight.comp (show Continuous (fun x => t x - y x k) by fun_prop)).mul
    (wall_weight _ hy ht)

@[fun_prop] theorem continuous_partialWall {X : Type*} [TopologicalSpace X] (S : Finset ι)
    {y : X → ι → ℝ} {t : X → ℝ} (hy : Continuous y) (ht : Continuous t) (k : ι) :
    Continuous (fun x => partialWall S (y x) (t x) k) := (partialWeight S hy ht k).cont

omit [Fintype ι] in
theorem wall_deriv (S : Finset ι) {y : ℝ → ι → ℝ} {t : ℝ → ℝ}
    {y' : ι → ℝ} {t' r : ℝ} (hy : ∀ k, HasDerivAt (fun s => y s k) (y' k) r)
    (ht : HasDerivAt t t' r) :
    HasDerivAt (fun s => wall S (y s) (t s))
      (∑ k ∈ S, (t' - y' k) * partialWall S (y r) (t r) k) r := by
  have hd (k : ι) (_ : k ∈ S) :
      HasDerivAt (fun s => Phi (t s - y s k))
        (bell (t r - y r k) * (t' - y' k)) r :=
    (Phi_deriv _).comp r (ht.fun_sub (hy k))
  refine (HasDerivAt.fun_finsetProd (u := S) (f := fun k s => Phi (t s - y s k)) hd).congr_deriv ?_
  apply sum_congr rfl
  intro k _
  rw [smul_eq_mul, partialWall, wall]
  ring

omit [Fintype ι] in
theorem rim_deriv (S : Finset ι) (y : ι → ℝ) (t : ℝ) :
    HasDerivAt (wall S y) (rim S y t) t := by
  simpa only [sub_zero, one_mul, rim] using!
    wall_deriv S (y := fun _ => y) (y' := fun _ => 0)
      (fun k => hasDerivAt_const _ _) (hasDerivAt_id' t)

theorem rim_bound (S : Finset ι) (y : ι → ℝ) (t : ℝ) : ‖rim S y t‖ ≤ S.card := by
  refine le_trans (norm_sum_le _ _) ?_
  simpa using sum_le_sum (s := S) (f := fun k => ‖partialWall S y t k‖)
    (g := fun _ => (1:ℝ)) (fun k _ =>
      (partialWeight S (continuous_const (y := y)) continuous_id k).norm_le t)

theorem win_integrand (y : ι → ℝ) (i : ι) :
    UnitWeight (fun u => wall (others i) y (u+y i)) :=
  wall_weight _ continuous_const (by fun_prop)

theorem tie_formula (y : ι → ℝ) (i j : ι) :
    tie y i j = ∫ u, partialWall (others i) y (u+y i) j ∂normal := by
  simp [tie, joint, factor, partialWall, rest]

theorem win_moment (y : ι → ℝ) (i : ι) :
    (∫ u, u * wall (others i) y (u+y i) ∂normal) = ∑ k ∈ others i, tie y i k := by
  have he := ibp (win_integrand y i) (g := fun u => rim (others i) y (u+y i))
    (by unfold rim; fun_prop) (fun _ => rim_bound ..)
    (fun u => by
      simpa using! (rim_deriv (others i) y (u+y i)).comp u ((hasDerivAt_id' u).add_const (y i)))
  rw [← he]
  unfold rim
  rw [integral_finsetSum]
  · exact sum_congr rfl fun k _ => (tie_formula y i k).symm
  · intro k _
    exact (partialWeight _ continuous_const (by fun_prop) _).integ

end TruthMines.Results.Quantization
