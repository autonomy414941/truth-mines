module

public import TruthMines.Results.FiveBody.EntryDirection
public import TruthMines.Results.FiveBody.TraceScale

/-!
# Choosing the fixed cutoffs for the backward trace

d is a lower separation and C a lower binding magnitude maintained
throughout the trace. R controls the initial exterior diameter in units
of the instantaneous speed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

structure EntryConstants (m : Masses) (E R d C F : ℝ) : Prop where
  positive : 0 < d
  short : d ≤ 1
  separation : (4*m.pair.μ+m.triple.μ)*(4*d)^2 ≤ 1
  binding : 0 < C
  bound : m.pair.a*m.pair.b/C ≤ d/2
  growth : E*energyRate m d < C
  radius : 0 ≤ R
  inverse : 1/d ≤ F
  kinetic : 2*m.triple.μ*(E+otherPotential m d+2*C) ≤ F
  velocity : m.triple.μ * (E * (8*m.total/d^2)) ≤ F
  spin : m.outer.μ * spinCoeff m E R 2 ((2*E)^2) ≤ F
  error : 2 * errorCoeff m E m.extent d ≤ F
  tube : ∀ b, 4 * errorCoeff m E m.extent d / |slope m b| ≤ F

lemma entry_length_exists (m : Masses) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ (4*m.pair.μ+m.triple.μ)*(4*d)^2 ≤ 1 := by
  let a := 4*m.pair.μ+m.triple.μ
  have ha := m.pair.μ_pos
  have hb := m.triple.μ_pos
  have hp : 0 < a := by unfold a; positivity
  refine ⟨min 1 (√(1/a)/4),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  have hu := min_le_right (1:ℝ) (√(1/a)/4)
  have he : 4*min 1 (√(1/a)/4) ≤ √(1/a) := by linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hp.le).trans
  rw [Real.sq_sqrt (by positivity),mul_one_div_cancel hp.ne']

lemma entry_constants_eventually (m : Masses) (E : ℝ) (hr : 0 ≤ R) :
    ∀ᶠ F in atTop, ∃ d C, EntryConstants m E R d C F := by
  obtain ⟨d,hd,hs,hsep⟩ := entry_length_exists m
  obtain ⟨C,hc,hb,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (m.pair.a*m.pair.b/(d/2))).and
      (eventually_gt_atTop (E*energyRate m d)))).exists
  have he : m.pair.a*m.pair.b/C ≤ d/2 := by
    rw [div_le_iff₀ hc,mul_comm (d/2)]
    exact (div_le_iff₀ (by positivity)).mp hb
  have ht : ∀ᶠ F : ℝ in atTop, ∀ b, 4 * errorCoeff m E m.extent d / |slope m b| ≤ F :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1/d),
    eventually_ge_atTop (2*m.triple.μ*(E+otherPotential m d+2*C)),
    eventually_ge_atTop (m.triple.μ*(E*(8*m.total/d^2))),
    eventually_ge_atTop (m.outer.μ * spinCoeff m E R 2 ((2*E)^2)),
    eventually_ge_atTop (2 * errorCoeff m E m.extent d),ht] with F h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨d,C,hd,hs,hsep,hc,he,hg,hr,h₁,h₂,h₃,h₄,h₅,h₆⟩

end TruthMines.FiveBody
