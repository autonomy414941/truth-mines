module

public import TruthMines.Results.MomentSlicing.Funding

/-!
# Transport moments from nonuniform bounds at geometric scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d : ℕ} {s : ℝ}

lemma powers_order {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 < a) (hab : a ≤ b) :
    x^b * y^a ≤ y^b * x^a := by
  rcases hx.eq_or_lt with rfl|hx
  · rw [Real.zero_rpow (ha.trans_le hab).ne',Real.zero_rpow ha.ne',zero_mul,mul_zero]
  have hy := hx.trans_le hxy
  have he := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hab))
    (by positivity : 0 ≤ x^a * y^a)
  rwa [← mul_assoc,← Real.rpow_add hx,sub_add_cancel,mul_comm (x^a) (y^a),
    ← mul_assoc,← Real.rpow_add hy,sub_add_cancel] at he

def powerGauge (hs : 1 ≤ s) : Gauge where
  cost r := r^s
  continuous := by have : 0 ≤ s := by linarith
                   fun_prop
  zero := Real.zero_rpow (by linarith)
  pos h := Real.rpow_pos_of_pos h _
  p := ⌈s⌉₊
  hp := Nat.ceil_pos.mpr (by linarith)
  lower := by
    intro x y hx hy
    simpa only [Real.rpow_one] using powers_order hx hy zero_lt_one hs
  upper := by
    intro x y hx hy
    simpa only [Real.rpow_natCast,mul_comm] using
      powers_order hx hy (zero_lt_one.trans_le hs) (Nat.le_ceil s)
  slope r := 272^⌈s⌉₊ * (r^s) / r
  normalize hr := div_mul_cancel₀ _ hr.ne'

def powerCone (d : ℕ) (s B : ℝ) : MomentCone (Disk d) where
  admits F a := ∃ c : ℝ, 0 ≤ c ∧ (∀ z, F z = c * dist z.1 z.2 ^ s) ∧ a = c*B
  zero := ⟨0,le_rfl,by simp,by simp⟩
  add := by
    rintro F G _ _ ⟨c,hc,h,rfl⟩ ⟨b,hb,k,rfl⟩
    exact ⟨c+b,add_nonneg hc hb,by simp [h,k,add_mul],by ring⟩
  smul := by
    rintro F _ c hc ⟨b,hb,h,rfl⟩
    exact ⟨c*b,mul_nonneg hc hb,by simp [h,mul_assoc],by ring⟩

def powerFactor (s : ℝ) := 3 * (inflation * rateConstant^⌈s⌉₊)

lemma powerFactor_pos (s : ℝ) : 0 < powerFactor s := by
  have := inflation_ge
  have := rate_ge
  unfold powerFactor
  positivity

open Finset

variable {A : Convolver d} {μ ν : Measure (Disk d)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {w : ℕ → ℝ} {B : ℝ}

theorem ScaleBounds.dual (h : ScaleBounds A μ ν w) (hs : 1 ≤ s)
    (hb : ∀ N : ℕ, (∑ i ∈ range (N+1), w i * scale (i+1)^s) ≤ B) :
    (powerCone d s (powerFactor s * B)).Dual μ ν := by
  rintro F _ ⟨c,hc,hcF,rfl⟩ u v huv
  simp only [hcF] at huv
  rcases hc.eq_or_lt with rfl|hc
  · simp only [zero_mul] at huv ⊢
    exact trivial_dual μ ν u v huv
  obtain ⟨E,hE⟩ := normalize_cost μ ν 1 (powerGauge hs)
    ⟨fun x => u x/c,by fun_prop⟩ ⟨fun y => v y/c,by fun_prop⟩
    (fun x y => by
      change u x/c + v y/c ≤ dist x y ^ s
      rw [← add_div,div_le_iff₀' hc]
      exact huv x y)
  simp only [ContinuousMap.coe_mk,integral_div,← add_div] at hE
  rw [← div_le_iff₀' hc,hE,powerFactor,mul_assoc]
  apply h.envelope E
  intro N
  have h0 := zero_le_one.trans inflation_ge
  have h1 := zero_le_one.trans rate_ge
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb N) (by positivity))
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by simp only [cap,powerGauge]; ring

theorem ScaleBounds.plan [NeZero d] (h : ScaleBounds A μ ν w) (hs : 1 ≤ s)
    (hb : ∀ N : ℕ, (∑ i ∈ range (N+1), w i * scale (i+1)^s) ≤ B) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = μ ∧ γ.snd = ν ∧
      (∫ z, dist z.1 z.2 ^ s ∂γ) ≤ powerFactor s * B := by
  have h₀ : 0 ≤ s := by linarith
  obtain ⟨γ,hγ,hl,hr,he⟩ := (powerCone d s (powerFactor s * B)).plan
    μ ν (mark d) (h.dual hs hb)
  exact ⟨γ,hγ,hl,hr,he ⟨fun z => dist z.1 z.2 ^ s,by fun_prop⟩ _
    ⟨1,zero_le_one,fun _ => (one_mul _).symm,(one_mul _).symm⟩⟩

end TruthMines.MomentSlicing
