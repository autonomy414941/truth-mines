module

public import TruthMines.Results.WeakRelay.Balance

@[expose] public noncomputable section

namespace TruthMines.Results.WeakRelay
open Filter Topology
variable {s u : ℝ}

namespace Profile
variable (F : Profile)

def Q (s u : ℝ) := 1+s + u^3 * (2*F.a*F.c + F.c^2*u)

def jointTerm (s u : ℝ) :=
  ((F.Q s u + (1+s)) * (2*F.a*F.c + F.c^2*u) +
    F.b^2*u * (F.Q s u * (1+F.freshPower s u) - (F.freshPower s u)^2 - (1+s)^2)) /
    (1+ (F.b*u^2)^2)

def privateTerm (s u : ℝ) :=
  -(2 + F.freshPower s u + s)*F.a^2 +
    (1 + F.freshPower s u)*F.freshPower s u*F.b / (1 + (F.b*u^2)^2)

theorem q_eq (h : 0 ≤ F.freshPower s u) :
    (F.design s u).q = F.Q s u := by
  rw [Code.q,F.fresh_ok h]
  simp only [design,freshPower,Q]; ring

theorem joint_expansion (h : 0 ≤ F.freshPower s u) :
    (F.design s u).joint = (1+s)^2 + u^3 * F.jointTerm s u := by
  rw [Code.joint_formula,F.q_eq h,F.fresh_ok h]
  simp only [design,jointTerm]
  have hn : 0 < 1+(F.b*u^2)^2 := by positivity
  field_simp
  unfold Q
  ring

theorem private_expansion (h : 0 ≤ F.freshPower s u) :
    (F.design s u).splitRateRatio = (1+s)^2 + u^2 * F.privateTerm s u := by
  rw [Code.split_formula,F.fresh_ok h]
  simp only [design,privateTerm]
  have hn : 0 < 1+(F.b*u^2)^2 := by positivity
  field_simp
  unfold freshPower
  ring

theorem joint_zero (s : ℝ) : F.jointTerm s 0 = 4*(1+s)*F.a*F.c := by
  simp [jointTerm,Q]; ring

theorem private_zero (s : ℝ) : F.privateTerm s 0 = (1+s)*(s*F.b-2*F.a^2) := by
  simp [privateTerm,freshPower]; ring

theorem joint_cont (s : ℝ) : Continuous (F.jointTerm s) := by
  unfold jointTerm Q freshPower
  fun_prop (disch := intros; positivity)

theorem private_cont (s : ℝ) : Continuous (F.privateTerm s) := by
  unfold privateTerm freshPower
  fun_prop (disch := intros; positivity)

theorem dominates (hs : 0 < s) (h : F.Admissible s) :
    ∀ᶠ u in 𝓝 (0 : ℝ), 0 < F.jointTerm s u ∧ u * F.jointTerm s u < F.privateTerm s u := by
  have hj : 0 < F.jointTerm s 0 := by
    rw [joint_zero]
    have := h.a_pos; have := h.c_pos; positivity
  have hp : 0 * F.jointTerm s 0 < F.privateTerm s 0 := by
    rw [private_zero, zero_mul]
    exact mul_pos (by linarith) (by linarith [h.split])
  exact ((F.joint_cont s).continuousAt.eventually (lt_mem_nhds hj)).and
    (Filter.Tendsto.eventually_lt (continuous_id.mul (F.joint_cont s)).continuousAt
       (F.private_cont s).continuousAt hp)

end Profile

end TruthMines.Results.WeakRelay
