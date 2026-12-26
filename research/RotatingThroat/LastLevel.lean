/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Mul


/-!
# Excluding a stationary translation at the last radial level

The angular field of the developed product has a common positive period. The comparison
orbit is a stationary translation. A quantitative separation estimate lets the periodic
orbits approach the boundary without assuming their flow extends across it.
-/

open Set
open scoped NNReal

namespace TruthMines.RotatingThroat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Starting points of closed integral curves of the prescribed period. -/
public def closedOrbitStarts (B : E → E) (D : Set E) (p : ℝ) : Set E :=
  {x | ∃ c : ℝ → E, c 0 = x ∧ c p = x ∧ MapsTo c (Icc 0 p) D ∧
    ∀ t ∈ Icc 0 p, HasDerivAt c (B (c t)) t}

variable {B : E → E} {D : Set E} {p : ℝ} {K : ℝ≥0} {z v : E}

/-- A translation at the comparison point forces a quantitative separation from every
closed orbit of period p. Only the vector field on the indicated domain is used. -/
public theorem translation_separation (hp : 0 < p) (hB : LipschitzOnWith K B D)
    (hd : ∀ t ∈ Icc 0 p, z + t • v ∈ D)
    (hv : ∀ t ∈ Icc 0 p, B (z + t • v) = v)
    {x : E} (hx : x ∈ closedOrbitStarts B D p) :
    dist (z + p • v) z ≤ dist x z * Real.exp (K * p) + dist x z := by
  obtain ⟨c, hc₀, hcp, hcD, hc⟩ := hx
  let g := fun t : ℝ => z + t • v
  have hg : ∀ t ∈ Icc 0 p, HasDerivAt g (B (g t)) t := by
    intro t ht
    rw [show B (g t) = v from hv t ht]
    simpa [g] using ((hasDerivAt_id' t).smul_const v).const_add z
  have hstart : dist (c 0) (g 0) ≤ dist x z := by simp [hc₀, g]
  have h := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ : ℝ => B) (s := fun _ => D) (f := c) (g := g) (a := 0) (b := p)
    (fun _ _ => hB)
    (fun t ht => (hc t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hc t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ ht => hcD (Ico_subset_Icc_self ht))
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hd t (Ico_subset_Icc_self ht)) hstart p ⟨hp.le, le_rfl⟩
  rw [hcp, sub_zero, dist_comm x] at h
  exact (dist_triangle (g p) x z).trans (add_le_add_left h _)

/-- A limit of periodic starts cannot carry a nonzero stationary translation. -/
public theorem no_translation_at_limit (hp : 0 < p) (hB : LipschitzOnWith K B D)
    (hd : ∀ t ∈ Icc 0 p, z + t • v ∈ D)
    (hv : ∀ t ∈ Icc 0 p, B (z + t • v) = v)
    (hz : z ∈ closure (closedOrbitStarts B D p)) : v = 0 := by
  have hs : closedOrbitStarts B D p ⊆
      {x | dist (z + p • v) z ≤ dist x z * Real.exp (K * p) + dist x z} :=
    fun _ hx => translation_separation hp hB hd hv hx
  have hclosed : IsClosed {x | dist (z + p • v) z ≤
      dist x z * Real.exp (K * p) + dist x z} :=
    isClosed_le continuous_const (((continuous_id.dist continuous_const).mul
      continuous_const).add (continuous_id.dist continuous_const))
  have he : dist (z + p • v) z ≤ dist z z * Real.exp (K * p) + dist z z :=
    closure_minimal hs hclosed hz
  simp only [dist_self, zero_mul, add_zero] at he
  have heq := dist_eq_zero.mp (le_antisymm he dist_nonneg)
  exact (smul_eq_zero.mp (add_left_cancel (heq.trans (add_zero z).symm))).resolve_left hp.ne'

/-- In stationary coordinates let A be the Maxwell two-form with one index raised.
The angular component of v on the product region is v − A²v. If its closed orbits
approach z then the electric contraction at z cannot vanish. No regularity assumption
on the limiting level set enters the proof. -/
public theorem electric_contraction_ne_zero
    (A : E → E →ₗ[ℝ] E) (hp : 0 < p) (hv : v ≠ 0)
    (hd : ∀ t ∈ Icc 0 p, z + t • v ∈ D)
    (hstat : ∀ t ∈ Icc 0 p, A (z + t • v) = A z)
    (hLip : LipschitzOnWith K (fun x => v - A x (A x v)) D)
    (hz : z ∈ closure (closedOrbitStarts (fun x => v - A x (A x v)) D p)) :
    A z v ≠ 0 := by
  intro hzero
  apply hv
  apply no_translation_at_limit hp hLip hd _ hz
  intro t ht
  simp only [hstat t ht, hzero, map_zero, sub_zero]

end TruthMines.RotatingThroat
