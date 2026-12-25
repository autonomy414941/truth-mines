module

public import TruthMines.Results.IsingGap.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coupling monotonicity of the Ising heat-bath spectral gap

Peres's conjecture (Nacu, “Glauber dynamics on the cycle is monotone”,
Conjecture 2) asks for arbitrary nonnegative background interactions.
We obtain a uniform high-temperature regime for every finite graph,
with no size or minimum-weight constraint, and no smallness condition
on the additional interaction at the edge under study.

We require the maximum row sum of tanh J to be at most 1/1024.
The threshold is uniform in the degree and the profile. Compare
Y. Soga, “Single-bond monotonicity of the Ising heat-bath gap on
weak backgrounds and on four spins”, Theorem 1, for a sufficient
scale depending on the fixed finite profile. The key point is the
relative estimate in Slow.response_lower. Scaling by local moments
allows arbitrarily small overlaps with the slow mode, where an additive
perturbation bound would give no sign. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {J : Bonds V} {i j : V} {s t : ℝ} {f : Obs V}

private theorem from_background (hJ : Ferromagnetic J) (h : Weak J)
    (hne : i ≠ j) (ht : 0 ≤ t) (hf : Slow J f) :
    Real.tanh t * (signal J f i * signal J f j) ≤
      2 * pairing J 1 1 * pairing J f f * (gap J - gap (strengthen J i j t)) := by
  let _ : Nonempty V := ⟨i⟩
  let K := strengthen J i j t
  have hK : Ferromagnetic K := hJ.strengthen hne ht
  have hr : signal J f i * signal J f j ≤
      pairing J 1 1 * (response J f i j + response J f j i) := by
    linarith [hf.response_lower hJ h i j, hf.response_lower hJ h j i]
  have hb := excess_nonneg hK hJ le_rfl hf.odd
  change 0 ≤ excess (strengthen J i j t) J (gap K) f at hb
  have he : excess K J (gap J) f =
      -Real.cosh t * (Real.tanh t * (response J f i j + response J f j i)) := by
    unfold K
    rw [excess_change, excess_gap hJ hf, tilt, bond_identity hJ hf hne]
    ring
  have hl : Real.cosh t * (Real.tanh t * (signal J f i * signal J f j)) ≤
      pairing J 1 1 * (pairing K f f * (gap J - gap K)) := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
      (tanh_nonneg ht)) (Real.cosh_pos t).le) ?_
    rw [mul_left_comm (Real.tanh t), mul_left_comm (Real.cosh t)]
    apply mul_le_mul_of_nonneg_left _ (partition_pos J).le
    change 0 ≤ excess K J (gap K) f at hb
    unfold excess at he hb
    linarith
  have hp := mul_nonneg (hf.signal_nonneg hJ i) (hf.signal_nonneg hJ j)
  have hg := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.cosh_pos t).le (mul_nonneg (tanh_nonneg ht) hp)).trans hl)
    (partition_pos J)) (pairing_pos K hf.nonzero)
  have hu : pairing K f f ≤ _ := pairing_growth J i j f ht
  apply (mul_le_mul_iff_right₀ (Real.cosh_pos t)).mp
  change _ ≤ _ * (_ * (gap J - gap K))
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hg) (partition_pos J).le]

/-- Quantitative comparison. With f scaled to unit second moment under the
background Gibbs probability the lower bound on the gap drop is one
quarter of the change in tanh times the product of the two spin correlations
with f. The pairings and signals in the formula are unnormalized. -/
theorem gap_drop_aux (hJ : Ferromagnetic J) (h : Weak J)
    (hne : i ≠ j) (hs : 0 ≤ s) (hst : s ≤ t) (hf : Slow J f) :
    (Real.tanh t - Real.tanh s) * (signal J f i * signal J f j) ≤
      4 * pairing J 1 1 * pairing J f f * (gap (strengthen J i j s) - gap (strengthen J i j t)) := by
  let _ : Nonempty V := ⟨i⟩
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have ht := hs.trans_lt hst
  have hp := mul_pos (partition_pos J) (pairing_pos J hf.nonzero)
  have hb := from_background hJ h hne ht.le hf
  have h0 : gap (strengthen J i j t) ≤ gap J := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (tanh_pos ht).le
      (mul_nonneg (hf.signal_nonneg hJ i) (hf.signal_nonneg hJ j))).trans hb)
      (by rw [mul_assoc]; exact mul_pos (by norm_num) hp)
  have hi := bond_drop hJ hne hs hst.le h0 le_rfl
  apply (mul_le_mul_iff_right₀ (tanh_pos ht)).mp
  linarith [mul_le_mul_of_nonneg_left hi hp.le,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (tanh_le hst.le))]

/-- Strengthening a single ferromagnetic interaction never accelerates
relaxation in an arbitrary weak background. The tested strengths s and t
are unbounded. The background may have cycles or multiple components. -/
theorem gap_antitone_aux (hJ : Ferromagnetic J) (h : Weak J)
    (hne : i ≠ j) (hs : 0 ≤ s) (hst : s ≤ t) :
    gap (strengthen J i j t) ≤ gap (strengthen J i j s) := by
  let _ : Nonempty V := ⟨i⟩
  obtain ⟨f, hf⟩ := slow_exists hJ
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.mpr (tanh_le hst))
    (mul_nonneg (hf.signal_nonneg hJ i) (hf.signal_nonneg hJ j))).trans (gap_drop_aux hJ h hne hs hst hf))
    (mul_pos (mul_pos (by norm_num) (partition_pos J)) (pairing_pos J hf.nonzero))


/-- In a connected background the comparison is strict. Connectivity
uses only the nonzero interactions, regardless of how small they are. -/
theorem gap_strictAnti_aux (hJ : Ferromagnetic J) (h : Weak J)
    (connected : ∀ a b, Relation.ReflTransGen (fun k l => J k l ≠ 0) a b)
    (hne : i ≠ j) (hs : 0 ≤ s) (hst : s < t) :
    gap (strengthen J i j t) < gap (strengthen J i j s) := by
  let _ : Nonempty V := ⟨i⟩
  obtain ⟨f, hf⟩ := slow_exists hJ
  obtain ⟨a, ha⟩ := hf.some_positive hJ
  have hp (k : V) : 0 < signal J f k := by
    induction connected a k with
    | refl => exact ha
    | @tail b c _ hbc ih =>
      have hc : 0 < strength J c b := by
        rw [strength, hJ.symm]
        exact tanh_pos (lt_of_le_of_ne (hJ.nonneg b c) (Ne.symm hbc))
      have hu := single_le_sum (f := fun z => strength J c z * signal J f z)
        (fun z _ => mul_nonneg (hJ.strength_nonneg c z) (hf.signal_nonneg hJ z)) (mem_univ b)
      by_contra! hh
      have hh' := (hf.signal_bounds hJ h c).1
      rw [le_antisymm hh (hf.signal_nonneg hJ c), mul_zero] at hh'
      linarith [mul_pos hc ih]
  apply sub_pos.mp
  exact pos_of_mul_pos_right ((mul_pos (sub_pos.mpr (tanh_lt hst))
    (mul_pos (hp i) (hp j))).trans_le (gap_drop_aux hJ h hne hs hst.le hf))
    (mul_nonneg (mul_nonneg (by norm_num) (partition_pos J).le) (pairing_nonneg J f))

end TruthMines.Results.IsingGap
