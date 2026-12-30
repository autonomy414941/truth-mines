module

public import TruthMines.Results.DigitIndependence.ReadTo
public import TruthMines.Results.IndependentBases.Rescale

/-!
# Digit expansions in the two table models

One linear bound at the sampled lengths suffices for approximation.
To get repetitions at all precisions we also use the linear bound
at longer word lengths.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open Core.Combinatorics.Words BetaExpansions

variable {a L n : ℕ} {x : ℝ} {j : ℕ → ℕ}

private theorem scaled_cast (ha : 1 < a) (x : ℝ) (j : ℕ → ℕ) (n : ℕ) :
    (scaled a x j j n : ℝ) = (a:ℝ)^(j n)*x - tail a x (j n) := by
  simp only [scaled,steps,Rat.cast_mul,Rat.cast_add,Rat.cast_intCast,
    Rat.cast_pow,Rat.cast_natCast,partial_sum ha]
  field_simp

private theorem target (ha : 1 < a) (r : ℝ) :
    ∃ L : ℕ, -(L*log a) < r := by
  obtain ⟨L,hL⟩ := exists_nat_gt (-r/log a)
  exact ⟨L,by linarith only [(div_lt_iff₀ (log_base ha)).mp hL]⟩

private theorem scale_inverse (ha : 1 < a) (L n : ℕ) :
    ((a:ℝ)^(L*n))⁻¹ = scale (-(L*log a)) n := by
  rw [scale,neg_mul,exp_neg,mul_right_comm,← Nat.cast_mul,exp_nat_mul,exp_log (by positivity)]

variable [Sampling] {T : Type} [Fintype T] {B K p : ℕ} [Fact p.Prime]
  {z : T → ℕ → ℚ} {P : ℕ → ℕ → Prop} {r : ℝ} {i : ℕ → ℕ}

private theorem prefix_error (ha : 1 < a) (hr : -(L*log a) < r)
    (hj : ∀ᶠ n in along, L*n ≤ j n) (ht : Moderate (steps a j))
    (hm : Moderate (scaled a x j j)) :
    Small r (real x - value (scaled a x j j) * value (steps a j)⁻¹) := by
  rw [value_def hm,value_def (Moderate.inv ht),real,RingHom.comp_apply,← map_mul,← map_sub]
  refine ⟨_,-(L*log a),rfl,hr,?_⟩
  filter_upwards [hj] with n hn
  change ‖x - (scaled a x j j n:ℝ) * (((steps a j)⁻¹ n : ℚ):ℝ)‖ ≤ _
  rw [Pi.inv_apply,Rat.cast_inv,steps,Rat.cast_pow,Rat.cast_natCast,scaled_cast ha,
    sub_mul,mul_right_comm _ x,mul_inv_cancel₀ (by positivity),one_mul,
    sub_sub_cancel,← scale_inverse ha]
  rw [Real.norm_of_nonneg (mul_nonneg (tail_bounds _ _ _).1 (by positivity))]
  exact (mul_le_of_le_one_left (by positivity) (tail_bounds _ _ _).2.le).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast ha.le) hn))

theorem Reading.model (h : Reading a x B z P) :
    Model (primePlace p) (direction p a) (entries z) (real x) := by
  refine ⟨?_,fun r => ?_⟩
  · rintro (_|k)
    · exact mem_blocks.mpr ⟨1,Moderate.const 1,rfl⟩
    exact mem_blocks.mpr ⟨_,h.moderate k,rfl⟩
  obtain ⟨L,hL⟩ := target h.base r
  obtain ⟨j,hj⟩ := h.reach L
  have ht := steps_mem (p := p) h.base (hj.mono fun _ h => h.2.2)
  have hy := h.read (p := p) (hj.mono fun _ h => h.2.2) (hj.mono fun _ h => h.1)
  have hu : InBand (primePlace p) (line (direction p a)) (value (steps a j)⁻¹) := by
    refine ⟨_,Submodule.subset_span ⟨inv_shift ht.1,?_⟩,rfl⟩
    change rate (primePlace p) (steps a j)⁻¹ = direction p a * rate realPlace (steps a j)⁻¹
    rw [inv_rate _ ht.1,inv_rate _ ht.1,mul_neg,ht.2]
  exact ⟨_,hy.2.mul hu (fun a b u v p q => line_add _ _ _ _ _ p.1 q),
    prefix_error h.base hL (hj.mono fun _ h => h.2.1) ht.1.1 hy.1⟩

private theorem pair_error (ha : 1 < a) (hr : -(L*log a) < r)
    (h : ∀ᶠ n in along, block (digit a x) (L*n) (i n) = block (digit a x) (L*n) (j n))
    (ht : Moderate (steps a j)) (hs : Moderate (steps a i))
    (hy : Moderate (scaled a x j j - scaled a x i i)) :
    Small r ((value (steps a j) - value (steps a i))*real x -
      value (scaled a x j j - scaled a x i i)) := by
  rw [value_def ht,value_def hs,value_def hy,real,RingHom.comp_apply,← map_sub,← map_mul,← map_sub]
  refine ⟨_,-(L*log a),rfl,hr,?_⟩
  filter_upwards [h] with n hn
  change ‖((steps a j n : ℝ)-(steps a i n : ℝ))*x -
    (((scaled a x j j - scaled a x i i) n : ℚ):ℝ)‖ ≤ _
  simp only [Pi.sub_apply,Rat.cast_sub,scaled_cast ha,steps,Rat.cast_pow,Rat.cast_natCast]
  rw [show ((a:ℝ)^j n-a^i n)*x-((a^j n*x-tail a x (j n))-(a^i n*x-tail a x (i n))) =
    tail a x (j n)-tail a x (i n) by ring,Real.norm_eq_abs,← scale_inverse ha]
  exact tail_close ha hn

theorem Reading.repeats (h : Reading a x B z P) (hw : LinearBound a x K) :
    Repeats (primePlace p) (direction p a) (entries z) (real x) := by
  intro r
  obtain ⟨L,hL⟩ := target h.base r
  obtain ⟨i,j,M,hh⟩ := h.pair hw L
  have hij := hh.mono fun _ h => h.2.2.1
  have hj := hh.mono fun _ h => h.2.2.2.1
  have hi := hh.mono fun _ h => h.2.2.1.le.trans h.2.2.2.1
  have ht := steps_mem (p := p) h.base hj
  have hs := steps_mem (p := p) h.base hi
  have hy := (h.read (p := p) hj (hh.mono fun _ h => h.2.1)).sub
    (h.read hi (hh.mono fun _ h => h.1))
  exact ⟨_,_,_,ht,hs,steps_nonneg h.base hi,
    steps_mono h.base hj (hij.mono fun _ h => h.le),steps_ne h.base hj hij,hy.2,
    pair_error h.base hL (hh.mono fun _ h => h.2.2.2.2) ht.1.1 hs.1.1 hy.1⟩

end TruthMines.DigitIndependence
