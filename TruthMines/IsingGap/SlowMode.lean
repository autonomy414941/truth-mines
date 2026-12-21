module

public import TruthMines.IsingGap.Cone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full gap is witnessed by an increasing odd function, also in
the presence of ties or disconnected components. Compare Nacu (2003). -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Slow (J : Bonds V) (f : Obs V) : Prop where
  nonzero : f ≠ 0
  odd : Antisymmetric f
  increasing : Increasing f
  eigen : generator J f = gap J • f

variable {J : Bonds V} {f g : Obs V}

theorem Slow.energy (hf : Slow J f) : pairing J f (generator J f) = gap J * pairing J f f := by
  rw [hf.eigen, pair_scale]

private theorem dominates_step [Nonempty V] (hJ : Ferromagnetic J)
    (he : generator J f = gap J • f) (hg : Dominates f g)
    {t : ℝ} (ht : 0 < t) (ht' : t * Fintype.card V ≤ 1) : Dominates f (step J t g) := by
  refine ⟨?_, ?_⟩
  · intro x
    simp only [step, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg.1 x,
      generator_odd J hg.1 x]
    ring
  have hh (a : ℝ) (ha : |a| ≤ 1) : Increasing (step J t g + a • f) := by
    have hu : Increasing (g + a • f) := by
      intro i x
      rw [diff_add, diff_scale, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hv : |a * diff i f x| ≤ diff i g x := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hg.2 i x)
      linarith [(abs_le.mp hv).1]
    have hv := step_increasing hJ ht ht' hu
    have hs : step J t (g + a • f) = step J t g + a • f := by
      rw [step, step, generator_add, generator_scale, he, smul_add, smul_comm a (gap J) f,
        add_sub_add_right_eq_sub]
      abel
    rwa [hs] at hv
  intro i x
  have hl := hh 1 (by norm_num) i x
  have hr := hh (-1) (by norm_num) i x
  simp only [diff_add, diff_scale, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem slow_exists [Nonempty V] (hJ : Ferromagnetic J) : ∃ f, Slow J f := by
  obtain ⟨f, hc, hn, hq⟩ := (poincare J).1
  have he := gap_eigenvector hJ hc hq
  obtain ⟨g, hg, hmin⟩ := least_dominant J f
  have hg' := hg.1.centered J
  have hne : g ≠ 0 := by
    intro hz
    have hd (i : V) : diff i f = 0 := by
      ext x
      have hh := hg.2 i x
      rw [hz, show diff i (0 : Obs V) x = 0 by simp [diff_apply]] at hh
      exact abs_nonpos_iff.mp hh
    have hf : generator J f = 0 := by
      rw [generator]
      apply sum_eq_zero
      intro i _
      ext x
      simp [residual_apply, hd]
    exact (dirichlet_pos hJ hc hn).ne' (by simp [hf, pairing])
  refine ⟨g, hne, hg.1, fun i x => (abs_nonneg _).trans (hg.2 i x), ?_⟩
  let k := gap J • g - generator J g
  have hv : 0 ≤ pairing J g k := by
    have hn' : 0 < (Fintype.card V : ℝ) := by positivity
    apply right_variation (d := (Fintype.card V : ℝ)⁻¹) (b := pairing J k k) (by positivity)
    intro t ht ht'
    have h := hmin _ (dominates_step hJ he hg ht
      ((mul_le_mul_of_nonneg_right ht' hn'.le).trans_eq (inv_mul_cancel₀ hn'.ne')))
    unfold step at h
    rw [norm_variation] at h
    unfold k
    linarith
  apply gap_eigenvector hJ hg'
  unfold k at hv
  rw [pair_sub, pair_scale] at hv
  exact le_antisymm (by linarith) ((poincare J).2 _ hg')

theorem Slow.positive_pair [Nonempty V] (hJ : Ferromagnetic J) (hf : Slow J f)
    (hg : Increasing g) : 0 ≤ pairing J f g := by
  have hh := increasing_pair hJ hg hf.increasing
  rw [hf.eigen, pair_scale, pairing_comm] at hh
  exact nonneg_of_mul_nonneg_right hh (gap_pos hJ)

end TruthMines.IsingGap
