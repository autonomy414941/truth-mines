module

public import TruthMines.Results.WeylBlackLens.Statement.Exterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Emparan–Reall corner-slope control

The two adjacent axis restrictions of the singly rotating ring metric,
Emparan–Reall, *Black Rings*, arXiv:hep-th/0608012, (14)–(17), (23),
in doubled Weyl coordinates with radius parameter one. This check tests
the non-unit opening and its reciprocal at the two faces of the nut.
It does not assert that the whole metric satisfies VacuumExterior.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.WeylBlackLens.ERCorner

open Set Filter Topology
open scoped Topology

def scaleSq (lam nu : ℝ) : ℝ := (1-lam)/(1-nu)^2
def boostSq (lam nu : ℝ) : ℝ := lam*(lam-nu)*(1+lam)/(1-lam)

def height (lam nu u v : ℝ) : ℝ :=
  scaleSq lam nu * (1-u*v)*(2+nu*(u+v))/(u-v)^2

def angular22 (lam nu u v : ℝ) : ℝ :=
  (1-u^2)*(1+nu*u)*scaleSq lam nu/(u-v)^2

def angular11 (lam nu u v : ℝ) : ℝ :=
  -(boostSq lam nu * scaleSq lam nu * (1+v)^2/((1+lam*u)*(1+lam*v))) -
    ((1+lam*u)/(u-v)^2)*((1-v^2)*(1+nu*v))*scaleSq lam nu/(1+lam*v)

def lapseSq (lam : ℝ) : ℝ := (1-lam)/(1+lam)
def opening (lam nu : ℝ) : ℝ :=
  ((1+nu)/(1-nu)) * Real.sqrt (lapseSq lam)

private theorem outward_gap (lam nu u : ℝ) (hu : u+1 ≠ 0) :
    height lam nu u (-1) - height lam nu 1 (-1) =
      scaleSq lam nu*(1-nu)*(1-u)/(u+1) := by
  unfold height
  field_simp [hu] <;> ring

private theorem inward_gap (lam nu v : ℝ) (hv : 1-v ≠ 0) :
    height lam nu 1 (-1) - height lam nu 1 v =
      -(scaleSq lam nu*(1+nu)*(1+v))/(1-v) := by
  unfold height
  field_simp [hv] <;> ring

private theorem scaleSq_ne {lam nu : ℝ} (hlam : lam<1) (hnu : nu<1) :
    scaleSq lam nu ≠ 0 := by
  unfold scaleSq
  exact div_ne_zero (by linarith) (pow_ne_zero _ (by linarith))

/-- Exact outgoing face ratio of the angular metric to signed doubled height. -/
theorem outward_ratio (lam nu u : ℝ) (hlam : lam<1) (hnu : nu<1)
    (hu : u<1) (hu' : 0<u) :
    angular22 lam nu u (-1) / (height lam nu u (-1)-height lam nu 1 (-1)) =
      (1+nu*u)/(1-nu) := by
  have h1 : u+1 ≠ 0 := by linarith
  have h2 : 1-u ≠ 0 := by linarith
  have h3 : 1-nu ≠ 0 := by linarith
  rw [outward_gap lam nu u h1]
  unfold angular22
  field_simp [h1,h2,h3,scaleSq_ne hlam hnu] <;> ring

private def inwardRatio (lam nu v : ℝ) : ℝ :=
  boostSq lam nu * (1+v)*(1-v)/((1+lam)*(1+nu)*(1+lam*v)) +
    (1+lam)*(1+nu*v)/((1+nu)*(1+lam*v))

/-- Exact inward face ratio, keeping the stationary cross-term contribution. -/
private theorem inward_ratio (lam nu v : ℝ) (hnu : 0<nu) (hnulam : nu≤lam) (hlam : lam<1)
    (hv : v< -1) (hf : 1+lam*v ≠ 0) :
    angular11 lam nu 1 v / (height lam nu 1 (-1)-height lam nu 1 v) =
      inwardRatio lam nu v := by
  have h1 : 1-v ≠ 0 := by linarith
  have h2 : 1+v ≠ 0 := by linarith
  have h3 : 1+nu ≠ 0 := by linarith
  have h4 : 1+lam ≠ 0 := by linarith
  rw [inward_gap lam nu v h1]
  unfold angular11 inwardRatio
  field_simp [h1,h2,h3,h4,hf,scaleSq_ne hlam (lt_of_le_of_lt hnulam hlam)] <;> ring

/-- Both actual one-sided ring-face limits in the metric period convention.
The two limits are unequal in general, so this tests that the opening has
not been inverted on either face. -/
theorem face_limits (lam nu : ℝ) (hnu : 0<nu) (hnulam : nu≤lam) (hlam : lam<1) :
    Tendsto (fun u => angular22 lam nu u (-1) /
      (height lam nu u (-1)-height lam nu 1 (-1))) (𝓝[<] (1:ℝ))
      (𝓝 ((1+nu)/(1-nu))) ∧
    Tendsto (fun v => angular11 lam nu 1 v /
      (height lam nu 1 (-1)-height lam nu 1 v)) (𝓝[<] (-1:ℝ))
      (𝓝 ((1+lam)*(1-nu)/((1+nu)*(1-lam)))) := by
  constructor
  · have hc : ContinuousAt (fun u : ℝ => (1+nu*u)/(1-nu)) (1:ℝ) := by fun_prop
    have hlim : Tendsto (fun u : ℝ => (1+nu*u)/(1-nu)) (𝓝[<] (1:ℝ))
        (𝓝 ((1+nu)/(1-nu))) := by
      have hh : Tendsto (fun u : ℝ => (1+nu*u)/(1-nu)) (𝓝[<] (1:ℝ))
          (𝓝 ((1+nu*1)/(1-nu))) := hc.continuousWithinAt
      simpa only [mul_one] using hh
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with u hu hpos
    exact (outward_ratio lam nu u hlam (lt_of_le_of_lt hnulam hlam) hu hpos).symm
  · have hf : Tendsto (fun v : ℝ => 1+lam*v) (𝓝[<] (-1:ℝ)) (𝓝 (1-lam)) := by
      have hc : ContinuousAt (fun v : ℝ => 1+lam*v) (-1:ℝ) := by fun_prop
      have hh : Tendsto (fun v : ℝ => 1+lam*v) (𝓝[<] (-1:ℝ))
          (𝓝 (1+lam*(-1))) := hc.continuousWithinAt
      simpa only [mul_neg, mul_one, sub_eq_add_neg] using hh
    have hp : 1+nu ≠ 0 := by linarith
    have hl : 1+lam ≠ 0 := by linarith
    have hm : 1-lam ≠ 0 := by linarith
    have hc : ContinuousAt (inwardRatio lam nu) (-1:ℝ) := by
      unfold inwardRatio
      fun_prop (disch := simp [hp,hl,hm,sub_eq_add_neg] <;> linarith)
    have he : inwardRatio lam nu (-1) = (1+lam)*(1-nu)/((1+nu)*(1-lam)) := by
      simp [inwardRatio,sub_eq_add_neg]
    have hlim : Tendsto (inwardRatio lam nu) (𝓝[<] (-1:ℝ))
        (𝓝 ((1+lam)*(1-nu)/((1+nu)*(1-lam)))) := by
      rw [← he]
      exact hc.continuousWithinAt
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,hf.eventually_ne hm] with v hv hn
    exact (inward_ratio lam nu v hnu hnulam hlam hv hn).symm

/-- The two limits are opening/lapse and its reciprocal-opening/lapse,
as in the native period test. -/
theorem normalized_faces (lam nu : ℝ) (hnu : 0<nu) (hnulam : nu≤lam) (hlam : lam<1) :
    (1+nu)/(1-nu) = opening lam nu / Real.sqrt (lapseSq lam) ∧
    (1+lam)*(1-nu)/((1+nu)*(1-lam)) =
      1/(opening lam nu * Real.sqrt (lapseSq lam)) := by
  have hp : 1+lam > 0 := by linarith
  have hm : 1-lam > 0 := by linarith
  have hr : 0 < Real.sqrt (lapseSq lam) :=
    Real.sqrt_pos.2 (div_pos hm hp)
  have hs : Real.sqrt (lapseSq lam)^2 = lapseSq lam :=
    Real.sq_sqrt (div_nonneg hm.le hp.le)
  have hnup : 1+nu ≠ 0 := by linarith
  have hnum : 1-nu ≠ 0 := by linarith
  constructor
  · unfold opening
    field_simp [hr.ne',hnum]
  · unfold opening
    rw [mul_assoc, ← pow_two, hs, lapseSq]
    field_simp [hnup,hnum,hm.ne',hp.ne'] <;> ring

/-- An exact deficit example: lambda = 1/2, nu = 1/4. The two metric
face slopes are 5/3 and 9/5, not the same number. -/
theorem nonunit_deficit_control :
    0 < opening (1/2) (1/4) ∧ opening (1/2) (1/4) < 1 ∧
    Tendsto (fun u => angular22 (1/2) (1/4) u (-1) /
      (height (1/2) (1/4) u (-1)-height (1/2) (1/4) 1 (-1)))
      (𝓝[<] (1:ℝ)) (𝓝 (5/3)) ∧
    Tendsto (fun v => angular11 (1/2) (1/4) 1 v /
      (height (1/2) (1/4) 1 (-1)-height (1/2) (1/4) 1 v))
      (𝓝[<] (-1:ℝ)) (𝓝 (9/5)) := by
  have hs : Real.sqrt (lapseSq (1/2))^2 = (1:ℝ)/3 := by
    rw [Real.sq_sqrt (by norm_num [lapseSq])]
    norm_num [lapseSq]
  have hp : 0 < opening (1/2) (1/4) := by unfold opening lapseSq; positivity
  refine ⟨hp, ?_, ?_⟩
  · have he : opening (1/2) (1/4)^2 = (25:ℝ)/27 := by
      unfold opening
      rw [mul_pow,hs]
      norm_num
    nlinarith
  · have hh := face_limits (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hh ⊢
    exact hh

end TruthMines.Results.WeylBlackLens.ERCorner
