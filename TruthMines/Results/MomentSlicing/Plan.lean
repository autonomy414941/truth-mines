module

public import TruthMines.Results.MomentSlicing.Funding

/-!
# One compact plan with all the funded costs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

open Finset

def charges (d k : ℕ) (s D : ℝ) : MomentCone (Disk d) where
  admits F a := ∃ (P : Profile k) (B : ℝ), 0 ≤ B ∧ Funded s B P.cost ∧ F = P.test d ∧
    a = 3 * (coefficient (k+2) D * B)
  zero := ⟨Profile.free k,0,le_rfl,by simp [Funded,Profile.free],rfl,by ring⟩
  add := by
    rintro _ _ _ _ ⟨P,B,hB,h,rfl,rfl⟩ ⟨Q,C,hC,h',rfl,rfl⟩
    refine ⟨P.combine Q,B+C,add_nonneg hB hC,?_,rfl,by ring⟩
    intro N
    simp only [Profile.combine,add_div,sum_add_distrib]
    exact add_le_add (h N) (h' N)
  smul := by
    rintro _ _ c hc ⟨P,B,hB,h,rfl,rfl⟩
    refine ⟨P.times c hc,c*B,mul_nonneg hc hB,?_,rfl,by ring⟩
    intro N
    simp only [Profile.times,mul_div_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h N) hc

variable {d : ℕ} {A : Convolver d} {μ ν : Measure (Disk d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s D : ℝ}

theorem compact_dual (hprice : AtScales A μ ν s D) (k : ℕ) :
    (charges d k s D).Dual μ ν := by
  rintro _ _ ⟨P,B,hb,h,rfl,rfl⟩ u v huv
  change ∀ x y, u x + v y ≤ P.cost (dist x y) at huv
  rcases P.nonneg.eq_or_lt with he|he
  · have hh (x y : Disk d) : u x + v y ≤ 0 := by
      refine (huv x y).trans ?_
      have hc := P.ceiling (dist_nonneg (x := x) (y := y))
      rwa [← he,zero_mul] at hc
    refine (trivial_dual _ _ u v hh).trans ?_
    have hm := hprice.nn
    have := inflation_ge
    have := rate_ge
    unfold coefficient
    positivity
  obtain ⟨E,hE⟩ := normalize_cost μ ν k (P.gauge he) u v huv
  rw [hE]
  exact price_envelope hprice E h

theorem compact_plan [NeZero d] (hprice : AtScales A μ ν s D) (k : ℕ) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = μ ∧ γ.snd = ν ∧
      ∀ (P : Profile k) (B : ℝ), 0 ≤ B → Funded s B P.cost →
      (∫ z, P.cost (dist z.1 z.2) ∂γ) ≤ 3 * (coefficient (k+2) D * B) := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := (charges d k s D).plan
    μ ν (mark d) (compact_dual hprice k)
  exact ⟨γ,hγ,hl,hr,fun P B hb h => he _ _ ⟨P,B,hb,h,rfl,rfl⟩⟩

end TruthMines.MomentSlicing
