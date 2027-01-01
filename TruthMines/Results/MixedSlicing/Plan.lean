module

public import TruthMines.Results.MixedSlicing.Dual

/-!
# One probability coupling for the full cone of eligible costs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable [NeZero d] {μ ν : Measure (Disk d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {u v : Orth d → ℝ} {M N H b K : ℝ} {f : Test d}

def market (μ ν : Measure (Disk d)) (K : ℝ) : MomentCone (Disk d) where
  admits F a := ∃ (U : Tariff (d:ℝ)) (B : ℝ), Eligible (realize μ) (realize ν) K U.cost B ∧
    F = U.test d ∧ a = 3 * CriticalFourierDisk.surcharge d * B
  zero := ⟨Tariff.free d,0,⟨le_rfl,by simp [Tariff.free]⟩,rfl,by ring⟩
  add := by
    rintro _ _ _ _ ⟨U,B,h,rfl,rfl⟩ ⟨V,C,k,rfl,rfl⟩
    exact ⟨U.add V,B+C,h.add k,rfl,by ring⟩
  smul := by
    rintro _ _ c hc ⟨U,B,h,rfl,rfl⟩
    exact ⟨U.times hc,c*B,h.times hc,rfl,by ring⟩

lemma feasible (hd : 1 < (d : ℝ)) (Q : OneScale d K) :
    (market μ ν K).Dual μ ν := by
  rintro _ _ ⟨U,B,hb,rfl,rfl⟩ u v huv
  change ∀ x y, u x + v y ≤ U.cost (dist x y) at huv
  rcases (U.nn zero_le_one).eq_or_lt with he|he
  · exact (trivial_dual μ ν u v (fun x y => (huv x y).trans
      (U.empty he.symm dist_nonneg))).trans (mul_nonneg
        (mul_nonneg (by norm_num) (surcharge_pos _).le) hb.nn)
  obtain ⟨E,hE⟩ := normalize_cost μ ν 1 (U.gauge hd he) u v huv
  rw [hE]
  exact dual Q (U.growth hd he) E hb

theorem plan (hd : 1 < (d : ℝ)) (Q : OneScale d K) (μ ν : Measure (Disk d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = μ ∧ γ.snd = ν ∧
      ∀ (U : Tariff (d : ℝ)) (B : ℝ), Eligible (realize μ) (realize ν) K U.cost B →
        (∫ z, U.cost (dist z.1 z.2) ∂γ) ≤ 3 * CriticalFourierDisk.surcharge d * B := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := (market μ ν K).plan μ ν (mark d) (feasible hd Q)
  exact ⟨γ,hγ,hl,hr,fun U B hb => he _ _ ⟨U,B,hb,rfl,rfl⟩⟩

end TruthMines.MixedSlicing
