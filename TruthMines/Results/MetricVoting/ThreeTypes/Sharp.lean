module

public import TruthMines.Results.MetricVoting.ThreeTypes.Upper
public import TruthMines.Results.MetricVoting.ThreeTypes.Lower
import TruthMines.Results.MetricVoting.TwoLevel.Boundary
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The sharp uniform threshold with at most three rankings -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

theorem strict {D : ℝ} (h : WeaklyAttainable D) : Attainable D := by
  intro C V _ _ _ _ P hP hn
  obtain ⟨p,hp⟩ := h C V P hP hn
  exact ⟨p,fun d hd => hp d.toPseudoMetricSpace fun v i j hij => (hd v i j hij).le⟩

theorem equidistant {D : ℝ} (h : Attainable D) : Equidistant D := by
  intro C V _ _ _ _ P hP hn
  obtain ⟨p,hp⟩ := h C V P hP hn.le
  exact ⟨p,fun d hd _ => hp d hd⟩

/-- All strict metric realizations of profiles with at most three orders. -/
theorem sharp (hc : Certificate) (D : ℝ) : Attainable D ↔ TwoLevel.Family 0 D :=
  ⟨fun h => necessary (equidistant h),fun h => strict (sufficient hc h)⟩

/-- Arbitrary pseudometrics with weak consistency give the same answer. -/
theorem sharp_weak (hc : Certificate) (D : ℝ) : WeaklyAttainable D ↔ TwoLevel.Family 0 D :=
  ⟨fun h => necessary (equidistant (strict h)),sufficient hc⟩

/-- Exactly three rankings suffice for sharpness, even restricting to
strict metrics in which the candidates are equidistant. -/
theorem sharp_three (hc : Certificate) (D : ℝ) : Equidistant D ↔ TwoLevel.Family 0 D :=
  ⟨necessary,fun h => equidistant (strict (sufficient hc h))⟩

private theorem closed : IsClosed {D | TwoLevel.Family 0 D} := by
  apply isClosed_of_closure_subset
  intro D hD x y z v a b c hv hz hvz hzy hyx ht ha hb hab hc hc' habc ea eb ec
  let S := {d : ℝ | 1-x^2-y^2-z^2-0*v^2 ≤
    (d-1)*(1-x*a-y*b-z*(1-a-b))}
  have hs : IsClosed S := isClosed_le continuous_const
    ((continuous_id'.sub continuous_const).mul continuous_const)
  have he : {d | TwoLevel.Family 0 d} ⊆ S := fun _ h =>
    h x y z v a b c hv hz hvz hzy hyx ht ha hb hab hc hc' habc ea eb ec
  exact closure_minimal he hs hD

/-- The three domains have the same least achievable distortion. Together
with two_rankings this gives the minimum ranking count for the lower bound. -/
theorem enclosure (hc : Certificate) :
    ∃ D : ℝ, 2.11263537 < D ∧ D ≤ 2.11263538 ∧
      IsLeast {d | Attainable d} D ∧ IsLeast {d | WeaklyAttainable d} D ∧
      IsLeast {d | Equidistant d} D ∧ IsLeast {d | TwoLevel.Family 0 d} D := by
  have hm := closed.isLeast_csInf ⟨_,TwoLevel.upper_decimal⟩
    ⟨_,fun _ h => (TwoLevel.lower_decimal h).le⟩
  simp only [sharp hc,sharp_weak hc,sharp_three hc]
  exact ⟨_,TwoLevel.lower_decimal hm.1,hm.2 TwoLevel.upper_decimal,hm,hm,hm,hm⟩

end TruthMines.MetricVoting.ThreeTypes
