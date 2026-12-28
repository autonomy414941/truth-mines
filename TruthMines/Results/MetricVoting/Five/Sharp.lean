module

public import TruthMines.Results.MetricVoting.Five.Certificate
import TruthMines.Results.MetricVoting.Five.Bridge
import TruthMines.Results.MetricVoting.Five.Enclosure
import TruthMines.Results.MetricVoting.Five.Small
import TruthMines.Results.MetricVoting.TwoLevel.Sharp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact five-candidate distortion from the small-support certificate -/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

theorem WeaklyAttainable.strict {D : ℝ} (h : WeaklyAttainable D) : Attainable D := by
  intro V _ _ P hP
  obtain ⟨p,hp⟩ := h V P hP
  exact ⟨p,fun d hd => hp d.toPseudoMetricSpace fun v i j hij => (hd v i j hij).le⟩

theorem necessary {D : ℝ} (h : Attainable D) : TwoLevel.Family (1/2) D := by
  have he : TwoLevel.Strict 2 D := by
    intro V _ _ P hP
    obtain ⟨p,hp⟩ := h V P hP
    exact ⟨p,fun d hd _ => hp d hd⟩
  simpa using (TwoLevel.sharp (k := 2) (by decide) D).mp he

private theorem sufficient (cert : Certificate) {D : ℝ} (hD : TwoLevel.Family (1/2) D) :
    WeaklyAttainable D := by
  have hd := lower_decimal hD
  have hl : 0.5316 ≤ (D-1)/2 := by linarith
  have hn : 0 ≤ (D-1)/2 := by linarith
  intro V _ _ P hP
  obtain ⟨p,hp⟩ := feasible (mixed_of_certificate cert) hD hl hP
  refine ⟨p,?_⟩
  intro m hm a
  let : PseudoMetricSpace (V ⊕ C) := m
  let b (i : C) : V ⊕ C := .inr i
  let v' (v : V) : V ⊕ C := .inl v
  let x (i : C) := dist (b a) (b i)
  let y (v : V) (i : C) := dist (v' v) (b i)
  change ∑ j, p.prob j * (∑ v, y v j) ≤ D * ∑ v, y v a
  change ∀ v i j, P v i < P v j → y v i ≤ y v j at hm
  have hy (v i j) (h : P v i ≤ P v j) : y v i ≤ y v j := by
    rcases h.eq_or_lt with he | hlt
    · rw [(hP v).1 he]
    exact hm v i j hlt
  have hb (v j) : y v j ≤ y v a + x j := dist_triangle _ _ _
  have hh (v j) : y v j - D * y v a ≤ entry ((D-1)/2) (P v) x j := by
    have hh₁ : y v j - y v a ≤ suffix (P v) x j :=
      le_suffix fun i hi => by linarith only [hy v _ _ hi,hb v i]
    have hh₂ : drop (P v) x ≤ 2*y v a := by
      apply drop_le
      intro i k hik
      have hh₃ : x i ≤ y v a + y v i := by
        simpa only [x,y,dist_comm (b a) (v' v)] using dist_triangle (b a) (v' v) (b i)
      linarith only [hh₃,hy v _ _ hik,hb v k]
    unfold entry
    linarith only [hh₁,mul_le_mul_of_nonneg_left hh₂ hn]
  have h := (sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun v _ => hh v j) (p.nonneg j))).trans
      (hp x (fun _ => dist_nonneg) ⟨a,dist_self _⟩)
  simpa only [sum_sub_distrib,mul_sub,← mul_sum,← sum_mul,p.total,one_mul,sub_nonpos] using h

/-- Equation (3) is sharp with five candidates, even against all strict metrics. -/
theorem sharp (cert : Certificate) (D : ℝ) :
    Attainable D ↔ TwoLevel.Family (1/2) D :=
  ⟨necessary,fun h => (sufficient cert h).strict⟩

/-- The threshold is unchanged for the weak comparison and pseudometric model. -/
theorem sharp_weak (cert : Certificate) (D : ℝ) :
    WeaklyAttainable D ↔ TwoLevel.Family (1/2) D :=
  ⟨fun h => necessary h.strict,sufficient cert⟩

private theorem family_closed : IsClosed {D | TwoLevel.Family (1/2) D} := by
  apply isClosed_of_closure_subset
  intro D hD x y z v a b c hv hz hvz hzy hyx ht ha hb hab hc hc' habc ea eb ec
  let S := {d : ℝ | 1-x^2-y^2-z^2-1/2*v^2 ≤
    (d-1)*(1-x*a-y*b-z*(1-a-b))}
  have hs : IsClosed S := isClosed_le continuous_const
    ((continuous_id'.sub continuous_const).mul continuous_const)
  have he : {d | TwoLevel.Family (1/2) d} ⊆ S := fun _ h =>
    h x y z v a b c hv hz hvz hzy hyx ht ha hb hab hc hc' habc ea eb ec
  exact closure_minimal he hs hD

/-- Both models have the same least achievable factor, in an interval of
width 10⁻¹⁰ strictly above the rounded 2.06323 in Conjecture 1. -/
theorem enclosure (cert : Certificate) :
    ∃ D : ℝ, 2.0632328304 < D ∧ D ≤ 2.0632328305 ∧
      IsLeast {d | Attainable d} D ∧ IsLeast {d | WeaklyAttainable d} D := by
  have hm := family_closed.isLeast_csInf ⟨_,upper_decimal⟩
    ⟨_,fun _ h => (lower_decimal h).le⟩
  simp only [sharp cert,sharp_weak cert]
  exact ⟨_,lower_decimal hm.1,hm.2 upper_decimal,hm,hm⟩

end TruthMines.MetricVoting.Five
