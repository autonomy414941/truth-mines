module

public import TruthMines.Results.WilsonSlabOverlap.Statement
public import TruthMines.Results.WilsonWeakCoupling.Chord

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace
open Matrix

abbrev G := ↥(SUN 2)

export TruthMines.WilsonWeakCoupling
  (quat quat_one quat_mul quat_inv quat_norm quat_unquat unquat chord chord_mul
    chord_left chord_right chord_inverse chord_nonneg chord_tri chord_self chord_sq)

theorem halfTrace_eq (g : G) : g.1.trace.re / 2 = (quat g).re :=
  TruthMines.WilsonWeakCoupling.halfTrace_eq g

theorem continuous_quat : Continuous quat := by
  let q := Quaternion.linearIsometryEquivTuple
  have hc : Continuous (fun g : G => q (quat g)) := by
    change Continuous (fun g : G => WithLp.toLp 2 ![(g.1 0 0).re, (g.1 0 0).im,
      (g.1 0 1).re, (g.1 0 1).im])
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h (j : Fin 2) : Continuous (fun g : G => g.1 0 j) :=
      (continuous_apply j).comp ((continuous_apply 0).comp continuous_subtype_val)
    fin_cases i
    · exact Complex.continuous_re.comp (h 0)
    · exact Complex.continuous_im.comp (h 0)
    · exact Complex.continuous_re.comp (h 1)
    · exact Complex.continuous_im.comp (h 1)
  exact (q.symm.continuous.comp hc).congr fun g => q.symm_apply_apply (quat g)

theorem overlap_eq {n : ℕ} [NeZero n] (U V : Field n) (x : Site4D (box n)) :
    overlap U V x = ⟪quat (U (x,0)), quat (V (x,0))⟫ := by
  rw [overlap, halfTrace_eq, quat_mul, quat_inv, Quaternion.inner_def]

end TruthMines.Results.WilsonSlabOverlap
