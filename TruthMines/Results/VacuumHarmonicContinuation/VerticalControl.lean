module

public import TruthMines.Results.VacuumHarmonicContinuation.VerticalLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realization of the past interpolation hypotheses by the vacuum jets -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

variable {R Λ t C h : ℝ} {x : Vec3} {w : V → ℝ}

theorem track_big (h : 0 < Λ) : 1 ≤ trackK Λ ∧ Λ ≤ trackK Λ := by
  constructor <;> apply sub_nonneg.mp <;> unfold trackK <;> ring_nf <;> positivity

theorem Patch.sample_control (b : Patch g U R Λ) (ht : t ∈ times R) (hx : x ∈ ball t)
    (hc : trackK Λ ≤ C) (hh : 0 < h)
    (hw : ContinuousOn (line x w) (Icc (-R) t)) (hp : ∀ s ∈ Icc (-R) t, 0 < w (point s x))
    (hy : ∀ s ∈ Icc (-R) t, mag g 2 (point s x) ≤ C * w (point s x))
    (hr : ∀ l ∈ Icc 0 (t-(-R)), Past.avg (line x (w-normalTrace g)) t l ≤
        h - normalTrace g (point t x)) :
    Past.Control (samples g Λ x w) (-R) t C h := by
  have hc' := (track_big b.pos).2.trans hc
  have hb := (track_big b.pos).1.trans hc
  have hn (s : ℝ) (hs : s ∈ Ioo (-R) t) :=
    back_line ht hx (Ioo_subset_Icc_self hs)
  have hv : unitCoord 0 0 = 1 := by simp [unitCoord]
  refine ⟨ht.1,hb,hh,line_cont b.inside (mag_cont b.geo 2) ht hx,
    line_cont b.inside (normal_cont b.geo) ht hx,line_cont b.inside (trace_cont b.geo) ht hx,
    line_cont b.inside (pair_cont b.geo Λ) ht hx,line_cont b.inside (access_cont b.geo) ht hx,
    line_cont b.inside (sourceJ_cont b.geo) ht hx,hw,fun _ _ => mag_nn _ _ _,
    fun _ _ => size_nn _,fun _ _ => access_nn _ _,fun _ _ => sourceJ_nn _ _,hp,hy,
    ?_,hr,?_,?_,?_,?_⟩
  · intro s _
    let p := point s x
    have he := bound_mul ((abs_of_pos b.pos).le.trans hc')
      (ip_size (T g 2 p) (row (T g 3 p) 0))
    exact he.trans_eq (mul_assoc _ _ _).symm
  · intro s hs
    have hq := hn s hs
    refine ⟨_,along_vertical (trace_rate b.geo (b.mem hq) 0).diff,?_⟩
    exact (b.trace_speed hq hv (b.vertical hq)).trans
      (mul_le_mul_of_nonneg_right hc (access_nn _ _))
  · intro s hs
    have hq := hn s hs
    refine ⟨_,along_vertical (mag_sq_rate b.geo (b.mem hq) 2 0).diff,?_⟩
    exact (b.speed_Y hq hv (b.vertical hq)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
        (add_nonneg (size_nn _) (access_nn _ _))) (mag_nn _ _ _))
  · intro s hs
    have hq := hn s hs
    refine ⟨_,along_vertical (normal_sq_rate b.geo (b.mem hq) 0).diff,?_⟩
    exact (b.speed_K hq hv (b.vertical hq)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (sourceJ_nn _ _)) (size_nn _))
  intro s hs
  have hq := hn s hs
  refine ⟨_,along_vertical (pair_rate b.geo (b.mem hq) Λ 0).diff,
    le_trans ?_ (b.pair_speed hq hv (b.vertical hq))⟩
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (size_nn _)) (access_nn _ _)) _)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (mag_nn _ _ _)) (sourceJ_nn _ _))

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
