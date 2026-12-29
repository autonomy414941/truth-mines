module

public import TruthMines.Results.SubWeyl.Units
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Normally convergent centered series

On each compact set we can take arbitrarily large losses in the conductor
because the external frequencies in the lattice estimate are both zero.
The resulting geometric decay gives the entire continuation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory Ray
open scoped ContDiff

variable (c : Ray.Coeff) {u : ℝ} (hu : 1 < u)

theorem character_zero (f : ℝ → ℂ) : character f 0 = f := by
  ext1 x
  simp [character,wave]

theorem Shape.parameter {b : ℝ → ℝ} (h : Shape b) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    Joint (fun z => mellinWindow b (f z)) :=
  ContDiff.comp h.joint ((hf.comp contDiff_fst).prodMk contDiff_snd)

theorem normal_bound (j : ℤ) {K : Set ℂ} (hk : IsCompact K) :
    ∃ U : ℕ → ℝ, Summable U ∧ ∀ s ∈ K, ∀ n : ℕ, ‖shellSum c hu j s n‖ ≤ U n := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn Complex.continuous_re.continuousOn
  let ε := 4+2*|R|
  have hε : 0 < ε := by unfold ε; positivity
  have hb := band_shape hu
  have hρ : ContDiff ℝ ∞ (first u j) := contDiff_const.sub contDiff_id
  have hσ : ContDiff ℝ ∞ (second u j) := contDiff_const.sub contDiff_id
  obtain ⟨C,hC,h⟩ := Ray.uniform Word.start hb.cpt hb.away hk
    (hb.parameter hρ) (fun z _ => mellin_support _ _)
    (hb.parameter hσ) (fun z _ => mellin_support _ _) hε
  let D := allowanceFactor Word.start ε c.modl (conductor 0 0)
  have hD : 0 < D := factor_pos _ _ _ (conductor_pos _ _)
  refine ⟨_,(geom_summable hu (show (-1:ℝ) < 0 by norm_num)).mul_left (C*D),?_⟩
  intro s hs n
  have hm := h s hs c (unitFrame u n) 0 0 (frame_ge hu n)
  rw [character_zero,character_zero,frame_volume hu] at hm
  have hp := pow_pos (zero_lt_one.trans hu) n
  rw [shellSum,norm_mul,scalar_norm hu]
  refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hp.le _)).trans ?_
  have he : -s.re + (1/2-ε/2) ≤ -1 := by
    have ha := hR s hs
    rw [Real.norm_eq_abs] at ha
    unfold ε
    linarith [abs_le.mp ha,le_abs_self R]
  calc
    _ = C*D*((u^n)^(-s.re+(1/2-ε/2))) := by rw [Real.rpow_add hp]; unfold D; ring
    _ ≤ C*D*((u^n)^(-1:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hu.le) he)
        (by positivity)
    _ = _ := by rw [geom_power hu]

theorem shell_summable (j : ℤ) (s : ℂ) : Summable (shellSum c hu j s) := by
  obtain ⟨U,hU,h⟩ := normal_bound c hu j (isCompact_singleton (x := s))
  exact hU.of_norm_bounded (h s (by simp))

theorem shells_entire (j : ℤ) : Differentiable ℂ (fun s => ∑' n, shellSum c hu j s n) := by
  intro s
  obtain ⟨K,hk,hs⟩ := exists_compact_mem_nhds s
  obtain ⟨U,hU,h⟩ := normal_bound c hu j hk
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n z => shellSum c hu j z n) hU
    (fun n => (diff_shell hu c j n).differentiableOn) isOpen_interior
    (fun n z hz => h z (interior_subset hz) n)).differentiableAt (interior_mem_nhds.mpr hs)

theorem continuation_entire (j : ℤ) : Differentiable ℂ (continuation c hu j) :=
  ((shells_entire c hu j).add (((diff_correction hu j).div_const _).const_mul _)).div_const _


end TruthMines.Results.SubWeyl
