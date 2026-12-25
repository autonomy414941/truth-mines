module

public import TruthMines.Results.WeakRelay.Determinants
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FunProp

@[expose] public noncomputable section

namespace TruthMines.Results.WeakRelay
open Filter Topology
variable {s u : ℝ}

structure Profile where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Profile
variable (F : Profile)

/-- At relay power u⁴ the old source amplitude is proportional to u,
while the relay amplitudes are proportional to u². -/
def freshPower (s u : ℝ) := s - F.a^2*u^2
def design (s u : ℝ) : Code :=
  ⟨F.a*u,Real.sqrt (F.freshPower s u / 2),F.c*u^2,F.b*u^2⟩

structure Admissible (s : ℝ) : Prop where
  a_pos : 0 < F.a
  b_pos : 0 < F.b
  c_pos : 0 < F.c
  split : 2*F.a^2 < F.b*s
  power : F.c^2 + F.b^2*(1+s) ≤ 1

theorem fresh_ok (h : 0 ≤ F.freshPower s u) :
    (F.design s u).p = F.freshPower s u := by
  unfold Code.p design
  simp only [Real.sq_sqrt (show 0 ≤ F.freshPower s u / 2 from by positivity)]
  ring

theorem powers (hs : 0 < s) (h : F.Admissible s) (hu : 0 ≤ F.freshPower s u) :
    (F.design s u).feasible s (u^4) := by
  have hp := F.fresh_ok hu
  constructor
  · intro i
    rw [Code.source_power,hp]
    simp only [design,freshPower]
    exact le_of_eq (by ring)
  intro i
  have hq := mul_le_mul_of_nonneg_right h.power (show 0 ≤ u^4 from by positivity)
  have hc : F.c ^ 2 ≤ 1 := by linarith [h.power,show 0 ≤ F.b^2*(1+s) from by positivity]
  fin_cases i
  · change varG ((F.design s u).relay 0) ≤ _
    rw [Code.relay_first]
    change (F.c*u^2)^2 ≤ u^4
    nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ u^4 from by positivity)]
  change varG ((F.design s u).relay 1) ≤ _
  rw [Code.relay_second,hp]
  simp only [design,freshPower]
  nlinarith only [hq,show 0 ≤ F.a^2*F.b^2*u^6 from by positivity]

theorem fresh_near (hs : 0 < s) : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < F.freshPower s u := by
  have h : Continuous (F.freshPower s) := by unfold freshPower; fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simpa [freshPower] using hs))

theorem exists_profile (hs : 0 < s) : ∃ F, Admissible F s := by
  let b := 1/(2*(1+s))
  have hb : 0 < b := by unfold b; positivity
  let a := Real.sqrt (b*s/4)
  refine ⟨⟨a,b,1/2⟩,by unfold a; dsimp; positivity,hb,by norm_num,?_,?_⟩
  · change 2*a^2 < b*s
    unfold a
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  change (1/2:ℝ)^2 + b^2 * (1+s) ≤ 1
  have he : b*(1+s) = 1/2 := by unfold b; field_simp
  have hl : b ≤ 1/2 := by nlinarith
  nlinarith only [congrArg (fun x => b*x) he,hl]

end Profile

end TruthMines.Results.WeakRelay
