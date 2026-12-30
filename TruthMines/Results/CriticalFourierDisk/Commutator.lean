module

public import TruthMines.Results.CriticalFourierDisk.Average
public import TruthMines.Results.CriticalFourierDisk.Steps

/-!
# Square bounds for centered terms in the dual interpolation
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

variable {d m N i : ℕ} {p s : ℝ} {P : Gauge} (E : Envelope d m P)

def offsetAt (s : ℝ) (z : Disk d × Disk d) :=
  (0 : Space d) - (s/2) • z.1.val - (s/2) • z.2.val

lemma offset_le (hs : 0 < s) (z : Disk d × Disk d) : ‖offsetAt s z‖ ≤ s := by
  have he (v : Disk d) : ‖(s/2) • v.val‖ ≤ s/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (disk_bound v)
  rw [offsetAt,sub_sub,zero_sub,norm_neg]
  exact (norm_add_le ..).trans (by linarith [he z.1,he z.2])

lemma comm_value (N i : ℕ) (hs : 0 < s) (x : Space d) :
    (averaging d).commutator E N i s x =
      ∫ z, increment E N i x (offsetAt s z) ∂(noise d).prod (noise d) := by
  rw [Convolver.commutator_apply _ _ _ _ hs,integral_prod (f := fun z =>
    increment E N i x (offsetAt s z)) (compact_int (by unfold increment offsetAt; fun_prop))]
  rfl

lemma inc_support (N i : ℕ) {z : Space d} (hz : ‖z‖ ≤ 1) :
    vanishes (fun x => increment E N i x z) 4 := by
  intro x hx
  have he : 3 < ‖x+z‖ := by
    have hb := norm_sub_le (x+z) z
    rw [add_sub_cancel_right] at hb
    linarith
  simp [increment,E.mid_vanishes _ he,E.mid_vanishes x (by linarith)]

lemma comm_support (N i : ℕ) (hs : 0 < s) (hu : s ≤ 1) :
    vanishes ((averaging d).commutator E N i s) 4 := by
  intro x hx
  rw [comm_value E N i hs]
  simp [show ∀ z, increment E N i x (offsetAt s z) = 0 from
    fun z => inc_support E N i ((offset_le hs z).trans hu) x hx]

theorem comm_norm (G : Growth P p) (hi : i ≤ N+1) (hs : 0 < s) (hu : s ≤ 1)
    (hw : s ≤ width i) :
    (∫ x, (averaging d).commutator E N i s x ^ 2) ≤
      coefficient P i ^ 2 * amount E p N i := by
  simp_rw [comm_value E N i hs]
  refine average_square (R := 4) (by unfold Function.uncurry increment offsetAt; fun_prop)
    (fun z => inc_support E N i ((offset_le hs z).trans hu)) ?_
  exact fun z => increment_integral E G hi ((offset_le hs z).trans hw)

end TruthMines.CriticalFourierDisk
