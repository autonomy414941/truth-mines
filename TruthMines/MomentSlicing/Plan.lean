module

public import TruthMines.MomentSlicing.Funding

/-!
# One compact plan with all the funded costs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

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

variable {d n m : ℕ} [NeZero d] {A : Slab d n} {V : Submodule ℝ (Space d)}
  {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L q M : ℝ}

theorem compact_dual (hinv : LocalInverse A m V) (hq : 1 < q) (hμ : Tails μ q M)
    (hν : Tails ν q M) (hL : 0 < L) (hB : Balanced m q M (average μ ν V) L) (k : ℕ) :
    (charges d k (critical m q) (M/L^q)).Dual (trunc μ L) (trunc ν L) := by
  rintro _ _ ⟨P,B,hb,h,rfl,rfl⟩ u v huv
  change ∀ x y, u x + v y ≤ P.cost (dist x y) at huv
  rcases P.nonneg.eq_or_lt with he|he
  · have hh (x y : Disk d) : u x + v y ≤ 0 := by
      refine (huv x y).trans ?_
      have hc := P.ceiling (dist_nonneg (x := x) (y := y))
      rwa [← he,zero_mul] at hc
    refine (trivial_dual _ _ u v hh).trans ?_
    have hm := Weak.nonneg hμ
    have := inflation_ge
    have := rate_ge
    unfold coefficient
    positivity
  obtain ⟨E,hE⟩ := normalize_cost (trunc μ L) (trunc ν L) k (P.gauge he) u v huv
  rw [hE]
  exact price_envelope hinv hq hμ hν hL hB E h

theorem compact_plan (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m)
    (hq : 1 < q) (hμ : Tails μ q M) (hν : Tails ν q M) (hL : 0 < L)
    (hB : Balanced m q M (average μ ν V) L) (k : ℕ) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = trunc μ L ∧ γ.snd = trunc ν L ∧
      ∀ (P : Profile k) (B : ℝ), 0 ≤ B → Funded (critical m q) B P.cost →
      (∫ z, P.cost (dist z.1 z.2) ∂γ) ≤ 3 * (coefficient (k+2) (M/L^q) * B) := by
  obtain ⟨_,A,hinv⟩ := local_inverse hm hd V hv
  obtain ⟨γ,hγ,hl,hr,he⟩ := (charges d k (critical m q) (M/L^q)).plan
    (trunc μ L) (trunc ν L) (mark d) (compact_dual hinv hq hμ hν hL hB k)
  exact ⟨γ,hγ,hl,hr,fun P B hb h => he _ _ ⟨P,B,hb,h,rfl,rfl⟩⟩

end TruthMines.MomentSlicing
