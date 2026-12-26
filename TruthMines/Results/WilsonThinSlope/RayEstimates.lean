module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.TrigRegular


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Metric

abbrev RayData := ℝ × ℝ × X

/-- The ratios and directions in the symbols stay in this compact set
even at the moving cutoff. -/
def rayBox : Set RayData :=
  {a | a.1 ∈ Icc 0 2 ∧ a.2.1 ∈ Icc 0 (3*π) ∧ ‖a.2.2‖ = 1 ∧
    extended (a.2.1 • a.2.2)}

lemma ray_compact : IsCompact rayBox := by
  have h : rayBox = (Icc (0 : ℝ) 2 ×ˢ (Icc (0 : ℝ) (3*π) ×ˢ sphere (0 : X) 1)) ∩
      ⋂ i, {a : RayData | |(a.2.1 • a.2.2) i| ≤ 3*π/2} := by
    ext a
    simp [rayBox, extended, and_assoc]
  rw [h]
  exact (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _))).inter_right
    (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)

lemma ray_reg {a : RayData} (ha : a ∈ rayBox) : Regular (rayA a.1 a.2.1 a.2.2) := by
  intro i
  rw [rayLead]
  exact_mod_cast (radial_pos ha.2.2.1 ha.2.2.2).ne'

def bulkRay (t : ℝ) (u : X) := 2 * trace (rayA 1 t u) - 4 * scalar (rayLap 1 t u)

def rayOut (a : RayData) : Block × (Axis → Jet) × ℝ :=
  (inv (rayA a.1 a.2.1 a.2.2), rayG a.2.1 a.2.2, bulkRay a.2.1 a.2.2)

lemma ray_smooth (a : RayData) (ha : a ∈ rayBox) : ContDiffAt ℝ 1 rayOut a := by
  have hi : Regular (rayA 1 a.2.1 a.2.2) :=
    ray_reg (a := (1,a.2.1,a.2.2)) ⟨by norm_num, ha.2⟩
  have hl : rayLap 1 a.2.1 a.2.2 0 ≠ 0 := by
    simpa [rayLap, jet] using (radial_pos ha.2.2.1 ha.2.2.2).ne'
  unfold rayOut bulkRay
  fun_prop (disch := first | exact ray_reg ha | exact hi | exact hl)

lemma ray_out_zero {u : X} (hu : ‖u‖ = 1) :
    rayOut (1,0,u) = (flatCov u,flatG u,lead u) := by
  simp only [rayOut, bulkRay, rayA_limit hu, rayLap_limit hu, rayG_limit,
    flatA_inv, flatCov, flat_bulk]

lemma ray_inv_zero {t : ℝ} {u : X} (hu : ‖u‖ = 1) (he : extended (t • u)) :
    inv (rayA 0 t u) = (radial t u : ℂ)⁻¹ • eye := by
  have h : (radial t u : ℂ) ≠ 0 := by exact_mod_cast (radial_pos hu he).ne'
  rw [ray_zero, inv_scale h, eye_inv]

lemma ray_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, ∀ u : X, (s,t,u) ∈ rayBox →
      ‖inv (rayA s t u)‖ ≤ C ∧ ‖rayG t u‖ ≤ C ∧
      ‖inv (rayA s t u) - (radial t u : ℂ)⁻¹ • eye‖ ≤ C*s ∧
      ‖inv (rayA 1 t u) - flatCov u‖ ≤ C*t ∧
      ‖rayG t u - flatG u‖ ≤ C*t ∧ |bulkRay t u - lead u| ≤ C*t := by
  obtain ⟨C,hC,hb,hl⟩ := compact_bounds ray_compact ray_smooth
  refine ⟨C,hC,fun s t u h => ?_⟩
  have hs : 0 ≤ s := h.1.1
  have ht : 0 ≤ t := h.2.1.1
  have hu : ‖u‖ = 1 := h.2.2.1
  have he : extended (t • u) := h.2.2.2
  have ha : (1,0,u) ∈ rayBox := by
    refine ⟨by norm_num,⟨le_rfl,by positivity⟩,hu,?_⟩
    intro i
    simp
    positivity
  have h1 := hb (s,t,u) h
  have h2 := hl (s,t,u) h (0,t,u) ⟨by norm_num,h.2⟩
  have h3 := hl (1,t,u) ⟨by norm_num,h.2⟩ (1,0,u) ha
  rw [ray_out_zero hu] at h3
  simp [rayOut, Prod.norm_def, Prod.mk_sub_mk, Real.norm_eq_abs,
    abs_of_nonneg hs, abs_of_nonneg ht, hs, ht, ray_inv_zero hu he] at h1 h2 h3
  exact ⟨h1.1,h1.2.1,h2,h3.1,h3.2.1,h3.2.2⟩

end

end TruthMines.Results.WilsonThinSlope
