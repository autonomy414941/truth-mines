module

public import TruthMines.Results.CriticalFourierDisk.Tariff

/-!
# One coupling for all costs with square-summable normalized values
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

variable {d : ℕ} {p B C K c : ℝ} {μ ν : Measure (Disk d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {U V : Tariff p}

lemma Bounded.add (h : Bounded U.cost p B) (k : Bounded V.cost p C) :
    Bounded (U.add V).cost p (B+C) := by
  refine ⟨add_nonneg h.nn k.nn,fun N => ?_⟩
  have he (i : ℕ) : ratio (U.add V).cost p i ^ 2 = ratio U.cost p i ^ 2 +
      2 * (ratio U.cost p i * ratio V.cost p i) + ratio V.cost p i ^ 2 := by
    simp only [ratio,Tariff.add,add_div]
    ring
  have hv := (Real.sum_mul_le_sqrt_mul_sqrt (range (N+1)) (ratio U.cost p)
    (ratio V.cost p)).trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨h.nn,h.sq N⟩)
    (Real.sqrt_le_iff.mpr ⟨k.nn,k.sq N⟩) (Real.sqrt_nonneg _) h.nn)
  simp_rw [he,sum_add_distrib,← Finset.mul_sum]
  linarith [h.sq N,k.sq N]

lemma Bounded.times (h : Bounded U.cost p B) (hc : 0 ≤ c) :
    Bounded (U.times hc).cost p (c*B) := by
  refine ⟨mul_nonneg hc h.nn,fun N => ?_⟩
  simp only [Tariff.times,ratio,mul_div_assoc,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sq N) (sq_nonneg _)

def Tariff.test (U : Tariff p) (d : ℕ) : C(Disk d × Disk d, ℝ) :=
  ⟨fun z => U.cost (dist z.1 z.2),U.continuous.comp (by fun_prop)⟩

def menu (d : ℕ) (p K : ℝ) : MomentCone (Disk d) where
  admits F a := ∃ (U : Tariff p) (B : ℝ), Bounded U.cost p B ∧ F = U.test d ∧ a = K * B
  zero := ⟨Tariff.free p,0,⟨le_rfl,by simp [ratio,Tariff.free]⟩,rfl,by ring⟩
  add := by
    rintro _ _ _ _ ⟨U,B,h,rfl,rfl⟩ ⟨V,C,k,rfl,rfl⟩
    exact ⟨U.add V,B+C,h.add k,rfl,by ring⟩
  smul := by
    rintro _ _ c hc ⟨U,B,h,rfl,rfl⟩
    exact ⟨U.times hc,c*B,h.times hc,rfl,by ring⟩

lemma feasible (hp : 1 < p) (h : Estimate μ ν p K) :
    (menu d p (K * multiplier d p)).Dual μ ν := by
  rintro _ _ ⟨U,B,hb,rfl,rfl⟩ u v huv
  change ∀ x y, u x + v y ≤ U.cost (dist x y) at huv
  rcases (U.nn zero_le_one).eq_or_lt with he|he
  · exact (trivial_dual μ ν u v (fun x y => (huv x y).trans
      (U.empty he.symm dist_nonneg))).trans (mul_nonneg
        (mul_nonneg h.nn (multiplier_pos d p).le) hb.nn)
  obtain ⟨E,hE⟩ := normalize_cost μ ν 1 (U.gauge hp he) u v huv
  rw [hE]
  exact envelope_bound h (U.growth hp he) E hb

def Pays (γ : Measure (Disk d × Disk d)) (p K : ℝ) : Prop :=
  ∀ (U : Tariff p) (B : ℝ), Bounded U.cost p B → (∫ z, U.cost (dist z.1 z.2) ∂γ) ≤ K * B

theorem plan [NeZero d] (hp : 1 < p) (h : Estimate μ ν p K) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = μ ∧ γ.snd = ν ∧ Pays γ p (K * multiplier d p) := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := (menu d p (K * multiplier d p)).plan
    μ ν (mark d) (feasible hp h)
  exact ⟨γ,hγ,hl,hr,fun U B hb => he _ _ ⟨U,B,hb,rfl,rfl⟩⟩

end TruthMines.CriticalFourierDisk
