module

public import TruthMines.Results.NikodymNeighborhoods.Bands
public import TruthMines.Results.NikodymNeighborhoods.Pace

/-!
# One block of the construction

At a height y the horizontal increment after dividing by the amplitude
and dyadic weight is 1−d b, with d the signed distance from the origin
and b running down from v to zero. At each base point this quantity
increases. The losses between blocks are bounded by the charges.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

namespace Schedule

variable (s : Schedule)

def root (k : ℕ) := √((s.v k)⁻¹)

lemma root_pos (k : ℕ) : 0 < s.root k :=
  Real.sqrt_pos_of_pos (inv_pos.mpr (s.v_pos k))

def coeff (k j : ℕ) := rate (s.root k) (j / size k)

lemma coeff_anti (k : ℕ) : Antitone (s.coeff k) :=
  fun i j h => rate_le (s.root_pos k) (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

lemma coeff_zero (k : ℕ) : s.coeff k 0 = s.v k := by
  simp only [coeff,Nat.cast_zero,zero_div,root,rate_zero (s.v_pos k)]

lemma coeff_le (k j : ℕ) : s.coeff k j ≤ s.v k :=
  (s.coeff_anti k (Nat.zero_le j)).trans_eq (s.coeff_zero k)

def step (k i j : ℕ) : Plane :=
  let c := s.amplitude k * dyad (j+1)
  let m := side k * s.coeff k j
  (c * (1 + s.origin k i * m), -c * m)

lemma eval_step (k i j : ℕ) (y : ℝ) :
    eval (s.step k i j) y =
      s.amplitude k * dyad (j+1) * (1 - s.height k i y * s.coeff k j) := by
  simp only [eval,step,height]
  ring

lemma step_slope (k i j : ℕ) :
    |(s.step k i j).2| ≤ s.amplitude k * s.v k * dyad (j+1) := by
  simp only [step,abs_mul,abs_neg,abs_side,one_mul,abs_of_pos (s.amplitude_pos k),
    abs_of_pos (dyad_pos (j+1)),abs_of_nonneg (show 0 ≤ s.coeff k j from rate_nonneg ..)]
  rw [mul_right_comm _ (s.v k)]
  exact mul_le_mul_of_nonneg_left (s.coeff_le k j) (mul_pos (s.amplitude_pos _) (dyad_pos _)).le

def update (k : ℕ) (p l : Plane) :=
  Greedy.sweep (s.step k (s.band k p)) p l (3*size k)

lemma update_measurable (k : ℕ) {l : Plane → Plane} (hl : Measurable l) :
    Measurable (fun p => s.update k p (l p)) := by
  apply Greedy.measurable (step := fun p => s.step k (s.band k p)) _ hl
  intro j
  have hh : Measurable (fun p => s.origin k (s.band k p)) := s.H_measurable k
  unfold step
  fun_prop

def Fits (k : ℕ) (p l : Plane) : Prop :=
  0 ≤ p.1 - eval l p.2 ∧ p.1 - eval l p.2 ≤ s.reserve k * radius k

theorem update_fits {k : ℕ} {p l : Plane} (hp : p ∈ square) (hl : s.Fits k p l) :
    s.Fits (k+1) p (s.update k p l) := by
  let d := s.height k (s.band k p) p.2
  let f := fun j => s.amplitude k * (1 - d * s.coeff k j)
  have hd : 0 ≤ d := (s.width_pos k).le.trans (s.offset k hp).1
  have ha := s.amplitude_pos k
  have hm : Monotone f := fun _ _ h => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (s.coeff_anti k h) hd) _) ha.le
  have hs (j : ℕ) : eval (s.step k (s.band k p) j) p.2 = dyad (j+1) * f j := by
    rw [s.eval_step]
    unfold f d
    ring
  have h0 : p.1 - eval l p.2 ≤ f 0 := by
    unfold f
    rw [s.coeff_zero]
    apply hl.2.trans (s.start_allowance ?_)
    exact (mul_le_mul_of_nonneg_right (s.offset k hp).2 (s.v_pos k).le).trans_eq
      (by unfold charge; ring)
  obtain ⟨hl',hu⟩ := Greedy.approx hm hs ⟨hl.1,h0⟩ (3*size k)
  refine ⟨hl',hu.trans ?_⟩
  have hh : f (3*size k) ≤ s.amplitude k := mul_le_of_le_one_right ha.le
    (sub_le_self _ (mul_nonneg hd (rate_nonneg ..)))
  apply (mul_le_mul_of_nonneg_left hh (dyad_pos _).le).trans
  rw [amplitude,radius_succ]
  exact le_of_eq (by ring)

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
