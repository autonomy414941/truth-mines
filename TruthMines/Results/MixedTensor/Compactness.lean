module

public import TruthMines.Results.MixedTensor.MomentGap
public import TruthMines.Results.MixedTensor.Caratheodory
import Mathlib.Tactic

/-! # Uniform gaps for arbitrary finite mixed-tensor moment samples

Carathéodory reduction preserves every listed column, including the target.
Writing the new positive weights as eighth powers places the bounded-length
list in the homogeneous model. The choice of gap is uniform over support
sizes as well as patterns of fourth-power coincidence.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor.CompactTrace

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset

private theorem scale_admissible {k : MixedKind} {e : Flags k.arity} {x : Fin k.arity → ℝ}
    {t : ℝ} (hp : Admissible k e (1,x,t)) {s : ℝ} (hs : 0 ≤ s) :
    Admissible k e (s, fun i => s^2*x i, s^weight k*t) := by
  refine ⟨hs, fun i => mul_nonneg (sq_nonneg _) (hp.hy i), ?_, ?_⟩
  · change (s^weight k*t)^2 ≤ squareBound k s _
    rw [squareBound_scale, mul_pow]
    exact mul_le_mul_of_nonneg_left hp.ht (sq_nonneg _)
  intro i j hij he
  obtain ⟨h₁,h₂⟩ := hp.heq i j hij he
  have hB (v : ℝ) : b s (s^2*v) = s^4*b 1 v := by unfold b; ring
  have hBd (v : ℝ) : b (s^2) (d s (s^2*v)) = s^8 * b 1 (d 1 v) := by unfold b d; ring
  constructor
  · change b s (s^2*x i) = b s (s^2*x j)
    rw [hB, hB, show b 1 (x i) = b 1 (x j) from h₁]
  · change b (s^2) (d s (s^2*x i)) = b (s^2) (d s (s^2*x j))
    rw [hBd, hBd, show b 1 (d 1 (x i)) = b 1 (d 1 (x j)) by simpa using h₂]

/-- A positive tolerance invalidates each simultaneous set of finite-sample
companion and bad-target inequalities. No analytic function for the target
is required. -/
theorem uniform_finite (k : MixedKind) (hk : k ≠ .twoQuarticCoincident) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (e : Flags k.arity) {ι : Type} (S : Finset ι) (w : ι → ℝ)
      (x : Fin k.arity → ι → ℝ) (t : ι → ℝ),
      (∀ j ∈ S, 0 ≤ w j) →
      (∀ j ∈ S, Admissible k e (1,fun i => x i j,t j)) →
      ¬ ∀ c, active e c →
        (∑ j ∈ S, w j * values k 1 (fun i => x i j) (t j) c) ≤ ceiling c + δ := by
  classical
  let D := Fintype.card (Column k.arity)
  let I := Flags k.arity × Fin (D+1)
  have H (z : I) := uniform_fixed k hk z.1 z.2.val
  choose η hη hh using H
  have hI : (univ : Finset I).Nonempty :=
    ⟨(fun _ _ => false, ⟨0, Nat.zero_lt_succ _⟩), mem_univ _⟩
  let δ := univ.inf' hI η
  refine ⟨δ, (lt_inf'_iff _).mpr (fun z _ => hη z), ?_⟩
  intro e ι S w x t hw hp hbad
  let enum := Fintype.equivFin (Column k.arity)
  let V (j : ι) (c : Column k.arity) := values k 1 (fun i => x i j) (t j) c
  obtain ⟨T,v,hTS,hcard,hv,hm⟩ := caratheodory_cone D S w hw
    (fun j d => V j (enum.symm d))
  let A := ↥T
  let N := Fintype.card A
  have hND : N ≤ D := by simpa [N, A] using hcard
  let z : I := (e, ⟨N, Nat.lt_succ_of_le hND⟩)
  let idx := Fintype.equivFin A
  let rad (j : A) : ℝ := (v j) ^ ((1:ℝ)/8)
  have hrad (j : A) : 0 ≤ rad j := Real.rpow_nonneg (hv j j.property).le _
  have hpow (j : A) : rad j ^ 8 = v j := by
    dsimp [rad]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hv j j.property).le]
    norm_num
  let P (j : A) : Point k.arity :=
    (rad j, fun i => (rad j)^2*x i j, (rad j)^weight k*t j)
  apply hh z
  refine ⟨fun a => P (idx.symm a), fun a =>
    scale_admissible (hp _ (hTS (idx.symm a).property)) (hrad _), ?_⟩
  intro c hc
  have hrow : ∑ j ∈ T, v j * V j c = ∑ j ∈ S, w j * V j c := by
    simpa only [Equiv.symm_apply_apply] using hm (enum c)
  calc (∑ a : Fin N, moment k c (P (idx.symm a))) =
        ∑ j : A, moment k c (P j) := idx.symm.sum_comp (fun j : A => moment k c (P j))
       _ = ∑ j : A, v j * V j c := by
            apply sum_congr rfl
            intro j _
            change values k (rad j) (fun i => (rad j)^2*x i j) ((rad j)^weight k*t j) c = _
            rw [values_scale, hpow]
       _ = ∑ j ∈ T, v j * V j c := by
            simpa only [A, univ_eq_attach] using T.sum_attach (fun j : ι => v j * V j c)
       _ = ∑ j ∈ S, w j * V j c := hrow
       _ ≤ ceiling c + δ := hbad c hc
       _ ≤ ceiling c + η z := add_le_add_right (inf'_le _ (mem_univ z)) _

end TruthMines.Results.MixedTensor.CompactTrace
