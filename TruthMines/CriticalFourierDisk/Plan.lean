module

public import TruthMines.CriticalFourierDisk.Tariff

/-!
# One coupling for all costs with square-summable normalized values
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

variable {d : ℕ} {p q B C K c : ℝ} {W : ℝ → ℝ} {μ ν : Measure (Disk d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {U V : Tariff p q}

lemma Bounded.add (h : Bounded U.cost W B) (k : Bounded V.cost W C) :
    Bounded (U.add V).cost W (B+C) := by
  refine ⟨add_nonneg h.nn k.nn,fun N => ?_⟩
  have he (i : ℕ) : ratio (U.add V).cost W i ^ 2 = ratio U.cost W i ^ 2 +
      2 * (ratio U.cost W i * ratio V.cost W i) + ratio V.cost W i ^ 2 := by
    simp only [ratio,Tariff.add,add_div]
    ring
  have hv := (Real.sum_mul_le_sqrt_mul_sqrt (range (N+1)) (ratio U.cost W)
    (ratio V.cost W)).trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨h.nn,h.sq N⟩)
    (Real.sqrt_le_iff.mpr ⟨k.nn,k.sq N⟩) (Real.sqrt_nonneg _) h.nn)
  simp_rw [he,sum_add_distrib,← Finset.mul_sum]
  linarith [h.sq N,k.sq N]

lemma Bounded.times (h : Bounded U.cost W B) (hc : 0 ≤ c) :
    Bounded (U.times hc).cost W (c*B) := by
  refine ⟨mul_nonneg hc h.nn,fun N => ?_⟩
  simp only [Tariff.times,ratio,mul_div_assoc,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sq N) (sq_nonneg _)

def Tariff.test (U : Tariff p q) (d : ℕ) : C(Disk d × Disk d, ℝ) :=
  ⟨fun z => U.cost (dist z.1 z.2),U.continuous.comp (by fun_prop)⟩

def menu (d : ℕ) (p q : ℝ) (W : ℝ → ℝ) (K : ℝ) : MomentCone (Disk d) where
  admits F a := ∃ (U : Tariff p q) (B : ℝ), Bounded U.cost W B ∧ F = U.test d ∧ a = K * B
  zero := ⟨Tariff.free p q,0,⟨le_rfl,by simp [ratio,Tariff.free]⟩,rfl,by ring⟩
  add := by
    rintro _ _ _ _ ⟨U,B,h,rfl,rfl⟩ ⟨V,C,k,rfl,rfl⟩
    exact ⟨U.add V,B+C,h.add k,rfl,by ring⟩
  smul := by
    rintro _ _ c hc ⟨U,B,h,rfl,rfl⟩
    exact ⟨U.times hc,c*B,h.times hc,rfl,by ring⟩

lemma feasible (hp : 1 < p) (hq : 1 < q) (h : Estimate μ ν W K) :
    (menu d p q W (K * multiplier d p q)).Dual μ ν := by
  rintro _ _ ⟨U,B,hb,rfl,rfl⟩ u v huv
  change ∀ x y, u x + v y ≤ U.cost (dist x y) at huv
  rcases (U.nn zero_le_one).eq_or_lt with he|he
  · exact (trivial_dual μ ν u v (fun x y => (huv x y).trans
      (U.empty he.symm dist_nonneg))).trans (mul_nonneg
        (mul_nonneg h.nn (multiplier_pos d p q).le) hb.nn)
  obtain ⟨E,hE⟩ := normalize_cost μ ν 1 (U.gauge hp hq he) u v huv
  rw [hE]
  exact envelope_bound h (U.growth hp hq he) E hb

def Pays (γ : Measure (Disk d × Disk d)) (p q : ℝ) (W : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ (U : Tariff p q) (B : ℝ), Bounded U.cost W B → (∫ z, U.cost (dist z.1 z.2) ∂γ) ≤ K * B

theorem plan [NeZero d] (hp : 1 < p) (hq : 1 < q) (h : Estimate μ ν W K) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = μ ∧ γ.snd = ν ∧ Pays γ p q W (K * multiplier d p q) := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := (menu d p q W (K * multiplier d p q)).plan
    μ ν (mark d) (feasible hp hq h)
  exact ⟨γ,hγ,hl,hr,fun U B hb => he _ _ ⟨U,B,hb,rfl,rfl⟩⟩

end TruthMines.CriticalFourierDisk
