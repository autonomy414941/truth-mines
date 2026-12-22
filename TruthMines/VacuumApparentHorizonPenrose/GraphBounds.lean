module

public import TruthMines.VacuumApparentHorizonPenrose.GraphEquation

/-!
# Interval obligations for the graph equation

Only compact, pointwise numerical bounds enter this interface. In particular it does
not assume existence of a marginal surface, regularity of its graph or outermostness.
The polynomial is an approximate seed for a contraction, not the solution.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


def seedF (u : ℝ) : ℝ :=
  (-408252279 + u ^ 2 * (-1342443 + u ^ 2 * (20443 - 369 * u ^ 2))) / 1000000000

def seedV (u : ℝ) : ℝ :=
  u * (-2684886 + u ^ 2 * (81772 - 2214 * u ^ 2)) / 1000000000

def seedA (u : ℝ) : ℝ :=
  (-2684886 + u ^ 2 * (245316 - 11070 * u ^ 2)) / 1000000000

def seedL (u : ℝ) : ℝ := (1 - u ^ 2) * seedA u - 2 * u * seedV u

lemma seedF_deriv (u : ℝ) : HasDerivAt seedF (seedV u) u := by
  unfold seedF seedV
  convert HasDerivAt.div_const ((hasDerivAt_const u (-408252279 : ℝ)).add
    (((hasDerivAt_id' u).pow 2).mul ((hasDerivAt_const u (-1342443 : ℝ)).add
      (((hasDerivAt_id' u).pow 2).mul ((hasDerivAt_const u (20443 : ℝ)).sub
       (((hasDerivAt_id' u).pow 2).const_mul 369)))))) 1000000000 using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

lemma seedV_deriv (u : ℝ) : HasDerivAt seedV (seedA u) u := by
  unfold seedV seedA
  convert HasDerivAt.div_const ((hasDerivAt_id' u).mul
    ((hasDerivAt_const u (-2684886 : ℝ)).add (((hasDerivAt_id' u).pow 2).mul
      ((hasDerivAt_const u (81772 : ℝ)).sub (((hasDerivAt_id' u).pow 2).const_mul 2214))))) 1000000000 using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

def graphBand : Set ℝ := Icc (-411 / 1000) (-407 / 1000)
def graphCollar : Set ℝ := Icc (-411 / 1000) (-2 / 5)
def slopeBand : Set ℝ := Icc (-1 / 250) (1 / 250)

structure AxisymmetricGraphBounds : Prop where
  seed : ∀ u ∈ Icc (0 : ℝ) (9 / 8),
    seedF u ∈ Icc (-4102 / 10000) (-4078 / 10000) ∧ |seedV u| ≤ 35 / 10000 ∧
    |axGraphRhs (seedF u) u (seedV u) - seedL u| ≤ 1 / 1500000
  collar : ∀ u ∈ Icc (-9 / 8 : ℝ) (9 / 8), ∀ v ∈ slopeBand, ∀ ρ ∈ graphCollar,
    0 < axGraphTrace ρ u v ∧ ∃ D : ℝ, HasDerivAt (fun x => axGraphRhs x u v) D ρ ∧ 0 < D
  radial : ∀ u ∈ Icc (0 : ℝ) (9 / 8), ∀ v ∈ slopeBand, ∀ ρ ∈ graphBand,
    ∃ D : ℝ, HasDerivAt (fun x => axGraphRhs x u v) D ρ ∧ |D - 1| ≤ 3 / 20
  tilt : ∀ u ∈ Icc (0 : ℝ) (9 / 8), ∀ ρ ∈ graphBand, ∀ v ∈ slopeBand,
    ∃ D : ℝ, HasDerivAt (axGraphRhs ρ u) D v ∧ |D| ≤ 17 / 100

lemma AxisymmetricGraphBounds.increasing (h : AxisymmetricGraphBounds)
    {u v : ℝ} (hu : u ∈ Icc (-9 / 8 : ℝ) (9 / 8)) (hv : v ∈ slopeBand) :
    StrictMonoOn (fun x => axGraphRhs x u v) graphCollar := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro x hx
    obtain ⟨_, D, hd, _⟩ := h.collar u hu v hv x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, D, hd, hp⟩ := h.collar u hu v hv x (interior_subset hx)
    rw [hd.deriv]
    exact hp

private lemma lipschitz_of_slope_bounds {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ t ∈ s, ∃ D, HasDerivAt f D t ∧ |D| ≤ C) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ C * |x - y| := by
  have hdiff : ∀ t ∈ s, DifferentiableAt ℝ f t := by
    intro t ht
    obtain ⟨D, hd, _⟩ := h t ht
    exact hd.differentiableAt
  have hnorm : ∀ t ∈ s, ‖deriv f t‖ ≤ C := by
    intro t ht
    obtain ⟨D, hd, hD⟩ := h t ht
    rw [hd.deriv, Real.norm_eq_abs]
    exact hD
  simpa only [Real.norm_eq_abs] using hs.norm_image_sub_le_of_norm_deriv_le hdiff hnorm hy hx

lemma AxisymmetricGraphBounds.estimate (h : AxisymmetricGraphBounds)
    {u x y v w : ℝ} (hu : u ∈ Icc (0 : ℝ) (9 / 8))
    (hx : x ∈ graphBand) (hy : y ∈ graphBand) (hv : v ∈ slopeBand) (hw : w ∈ slopeBand) :
    |(axGraphRhs x u v - x) - (axGraphRhs y u w - y)| ≤
      3 / 20 * |x - y| + 17 / 100 * |v - w| := by
  have h1 : |(axGraphRhs x u v - x) - (axGraphRhs y u v - y)| ≤ 3 / 20 * |x - y| := by
    apply lipschitz_of_slope_bounds (f := fun t => axGraphRhs t u v - t)
      (s := graphBand) (convex_Icc _ _) _ hx hy
    intro t ht
    obtain ⟨D, hd, hb⟩ := h.radial u hu v hv t ht
    exact ⟨D - 1, hd.sub (hasDerivAt_id' t), hb⟩
  have h2 := lipschitz_of_slope_bounds (convex_Icc _ _) (h.tilt u hu y hy) hv hw
  calc
    _ = |((axGraphRhs x u v - x) - (axGraphRhs y u v - y)) +
          (axGraphRhs y u v - axGraphRhs y u w)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

end TruthMines.VacuumApparentHorizonPenrose
