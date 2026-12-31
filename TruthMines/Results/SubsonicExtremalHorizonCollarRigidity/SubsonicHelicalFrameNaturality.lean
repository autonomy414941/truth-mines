/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameTransport
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Transport of the actual parallel frame by the helical isometry

The image of each affine radial curve is the corresponding affine
radial curve in the target chart. Its actual parallel columns satisfy
the same target linear ODE as the target parallel frame with the
angular Jacobian as initial matrix. Uniqueness gives the genuine
frame intertwiner.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c d : NormalChart4 S)

/-- The actual helical chart map commutes with affine radial
translation while both points remain in its normal strip. -/
lemma helicalChartMap_radial_add {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {z : E} (r : ℝ)
    (hz : c.helicalStripPoint z) (hzr : c.helicalStripPoint (z + r • e 1)) :
    c.helicalChartMap d Ω s (z + r • e 1) =
      c.helicalChartMap d Ω s z + r • e 1 := by
  rw [c.helicalChartMap_eq_block d hg s hzr, c.helicalChartMap_eq_block d hg s hz]
  have ha : angularProjectionCLM (e 1) = 0 := by
    funext a
    fin_cases a <;> simp [angularIndex, e]
  have hh : angularProjectionCLM (z + r • e 1) = angularProjectionCLM z := by
    simp [ha]
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · simp [helicalBlockMap, e, Pi.add_apply, Pi.smul_apply]
  · refine Fin.cases ?_ (fun a => ?_) b
    · change (z + r • e 1) 1 = z 1 + r • e 1 1
      rfl
    · change c.helicalAngularMap d Ω s (angularProjectionCLM (z + r • e 1)) a =
        c.helicalAngularMap d Ω s (angularProjectionCLM z) a + r • e 1 (angularIndex a)
      rw [hh]
      fin_cases a <;> simp [angularIndex, e]

/-- Columns of an actual radial frame, in the ambient coordinate
matrix convention. -/
def affineFrameMatrix (F : ℝ → E → I → E) (r : ℝ) (z : E) : Matrix I I ℝ :=
  fun a i => F r z i a

/-- Naturality of actual parallel transport under the genuine helical
isometry, with the real angular Jacobian on the initial basis.

Both local frames are given solutions of their actual Christoffel
equations, as in the verified local existence construction. The
hypotheses describe their common open normal strip, not any presumed
transport relation. -/
theorem helical_parallel_frame {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ)
    {ε : ℝ} (hε : 0 < ε) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ x ∈ U, c.helicalStripPoint x)
    {z : E} (hz : ∀ r ∈ Ioo (-ε) ε, z + r • e 1 ∈ U)
    {F G : ℝ → E → I → E}
    (hF0 : F 0 z = e) (hG0 : G 0 (c.helicalChartMap d Ω s z) = e)
    (hF : ∀ r ∈ Ioo (-ε) ε, ∀ i a : I, HasDerivAt (fun t => F t z i a)
      (c.radialParallelRhs g z (r, F r z i) a) r)
    (hG : ∀ r ∈ Ioo (-ε) ε, ∀ i a : I,
      HasDerivAt (fun t => G t (c.helicalChartMap d Ω s z) i a)
      (d.radialParallelRhs g (c.helicalChartMap d Ω s z)
        (r, G r (c.helicalChartMap d Ω s z) i) a) r)
    {r : ℝ} (hr : r ∈ Ioo (-ε) ε) :
    c.helicalJacobian d Ω s (z + r • e 1) * affineFrameMatrix F r z =
      affineFrameMatrix G r (c.helicalChartMap d Ω s z) * c.helicalJacobian d Ω s z := by
  let w := c.helicalChartMap d Ω s z
  let J := c.helicalJacobian d Ω s z
  have h0 : z ∈ U := by
    simpa using hz 0 ⟨by linarith, hε⟩
  have hproj : angularProjectionCLM (e 1) = 0 := by
    funext a
    fin_cases a <;> simp [angularIndex, e]
  have hJ (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      c.helicalJacobian d Ω s (z + t • e 1) = J := by
    apply c.helicalJacobian_angular_invariant d hg s hU hov hstrip (hz t ht) h0
    simp [hproj]
  have hmap (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      c.helicalChartMap d Ω s (z + t • e 1) = w + t • e 1 :=
    c.helicalChartMap_radial_add d hg s t (hstrip _ h0) (hstrip _ (hz t ht))
  have hwdom (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      w + t • e 1 ∈ d.spacetimeDomain := by
    rw [← hmap t ht]
    exact c.helicalChartMap_mapsTo d Ω s (hov (hz t ht))
  have hΓ (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (a b : I) :
      (∑ k : I, J a k * c.Γc g (z + t • e 1) k 1 b) =
      ∑ j : I, d.Γc g (w + t • e 1) a 1 j * J j b := by
    have h := c.helical_connection_radial d hg s hU hov hstrip (hz t ht) a b
    rw [hmap t ht, hJ t ht] at h
    exact h
  ext a i
  let L : ℝ → E := fun t b => ∑ j : I, J b j * F t z i j
  let R : ℝ → E := fun t b => ∑ j : I, G t w j b * J j i
  have hL (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (b : I) :
      HasDerivAt (fun u => L u b) (d.radialParallelRhs g w (t, L t) b) t := by
    have hd := HasDerivAt.sum (u := (univ : Finset I))
      (fun j _ => (hF t ht i j).const_mul (J b j))
    change HasDerivAt (fun u => L u b)
      (∑ j : I, J b j * c.radialParallelRhs g z (t, F t z i) j) t at hd
    have he :
        (∑ j : I, J b j * c.radialParallelRhs g z (t, F t z i) j) =
        d.radialParallelRhs g w (t, L t) b := by
      simp only [radialParallelRhs, L, mul_neg, Finset.sum_neg_distrib,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      calc
        (∑ k : I, ∑ j : I, J b j * (c.Γc g (z + t • e 1) j 1 k * F t z i k)) =
            ∑ k : I, (∑ j : I, J b j * c.Γc g (z + t • e 1) j 1 k) * F t z i k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k : I, (∑ j : I, d.Γc g (w + t • e 1) b 1 j * J j k) * F t z i k := by
          simp only [hΓ t ht]
        _ = ∑ j : I, ∑ k : I, d.Γc g (w + t • e 1) b 1 j * (J j k * F t z i k) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rwa [he] at hd
  have hR (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (b : I) :
      HasDerivAt (fun u => R u b) (d.radialParallelRhs g w (t, R t) b) t := by
    have hd := HasDerivAt.sum (u := (univ : Finset I))
      (fun j _ => (hG t ht j b).mul_const (J j i))
    change HasDerivAt (fun u => R u b)
      (∑ j : I, d.radialParallelRhs g w (t, G t w j) b * J j i) t at hd
    have he : (∑ j : I, d.radialParallelRhs g w (t, G t w j) b * J j i) =
        d.radialParallelRhs g w (t, R t) b := by
      simp only [radialParallelRhs, R, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [he] at hd
  have hLR0 : L 0 = R 0 := by
    funext b
    simp [L, R, hF0, hG0, w, e, Pi.single_apply, mul_ite, ite_mul,
      eq_comm]
  have hLR := d.radialParallel_unique hg hε hwdom hL hR hLR0 hr
  rw [hJ r hr]
  exact congrFun hLR a

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
