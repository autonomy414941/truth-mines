module

public import TruthMines.Results.VacuumHarmonicContinuation.VectorStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Causality and first variation of the tensor wave current -/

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

def pulse (A : Arr (r+1)) : Direction :=
  joinTime (size A ^ 2) (-2) (probe (row A 0) A)

def pulseD (A B : Arr (r+1)) : Direction :=
  joinTime (2 * ip A B) (-2) (probe (row B 0) A + probe (row A 0) B)

theorem pulse_time (A : Arr (r+1)) : pulse A 0 = size A ^ 2 := rfl

theorem pulse_space (A : Arr (r+1)) (i : J) :
    pulse A i.succ = -2 * ip (row A 0) (row A i.succ) := by
  simp [pulse,joinTime,probe]

theorem pulse_norm (A : Arr (r+1)) : -(pulse A 0)^2 + (∑ i : J, (pulse A i.succ)^2) ≤ 0 := by
  rw [neg_add_le_iff_le_add,add_zero,pulse_time,size_split]
  calc
    _ ≤ ∑ i : J, 4 * size (row A 0)^2 * size (row A i.succ)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pulse_space,mul_pow,show (-2:ℝ)^2 = 4 by norm_num,mul_assoc,← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ip_size _ _) _
    _ ≤ _ := by
      rw [← Finset.mul_sum,← side_sq]
      nlinarith only [sq_nonneg (size (row A 0)^2 - side A^2)]

theorem pulse_bound (A : Arr (r+1)) (a : Idx) : |pulse A a| ≤ size A ^ 2 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact (abs_of_nonneg (sq_nonneg _)).le
  apply (sq_le_sq₀ (abs_nonneg _) (sq_nonneg _)).mp
  rw [sq_abs]
  have hx := pulse_norm A
  rw [pulse_time] at hx
  exact (Finset.single_le_sum (f := fun j : J => pulse A j.succ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (by linarith only [hx])

theorem pulse_causal (h : Region g U) (hp : p ∈ U)
    (hn : 0 < admLapse4 g p) (A : Arr (r+1)) : causal (g p) (inChart g p (pulse A)) := by
  constructor
  · rw [inChart_time,pulse_time]
    exact mul_nonneg (inv_pos.mpr hn).le (sq_nonneg _)
  rw [h.inChart_norm hp]
  exact pulse_norm _

theorem pulse_step (h : Region g U) (hp : p ∈ U) (r : ℕ) (d : Idx) :
    VecStep g p d (fun q => pulse (T g (r+1) q))
      (pulseD (T g (r+1) p) (delta g (r+1) p d)) := by
  have ha := spinT h hp (r+1) d
  exact (ha.time.probeRate ha h hp).joinRate (ha.sq h hp) (-2)

theorem pulseD_add (A B C : Arr (r+1)) (a : Idx) :
    pulseD A (B+C) a = pulseD A B a + pulseD A C a := by
  have he (i : Idx) : row (B+C) i = row B i + row C i := rfl
  simp only [pulseD,joinTime,probe,Pi.add_apply,he,ip_add_right,ip_add]
  split <;> ring

theorem pulseD_bound (A B : Arr (r+1)) (a : Idx) :
    |pulseD A B a| ≤ 4 * (size A * size B) := by
  have he (A B : Arr (r+1)) (i j : Idx) :
      |ip (row A i) (row B j)| ≤ size A * size B :=
    (ip_size _ _).trans <| mul_le_mul (cut_size _ _) (cut_size _ _) (size_nn _) (size_nn _)
  have h₂ : |(-2:ℝ)| ≤ 2 := by norm_num
  simp only [pulseD,joinTime,probe,Pi.add_apply]
  split
  · refine (bound_mul (le_refl |(2:ℝ)|) (ip_size A B)).trans ?_
    norm_num
    linarith only [mul_nonneg (size_nn A) (size_nn B)]
  exact (bound_mul h₂ (bound_add (he B A 0 a) (he A B 0 a))).trans_eq (by ring)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
