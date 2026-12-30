module

public import TruthMines.Core.Analysis.TransportPlans
public import TruthMines.Results.EvenSlicing.Comparison

/-!
# A probability law for the local radial differences
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar

open Finset TruthMines.Core.Analysis.TransportDual

abbrev Band (r : ℝ) := ↥(Icc (0:ℝ) (r^2))

namespace Band

variable {r : ℝ}

def extend (r : ℝ) (f : C(Band r, ℝ)) (t : ℝ) :=
  min 1 (max 0 (r^2 + 1 - t)) *
    f ⟨max 0 (min (r^2) t), le_max_left _ _, max_le (sq_nonneg _) (min_le_left ..)⟩

lemma cont (f : C(Band r, ℝ)) : Continuous (extend r f) := by
  unfold extend
  fun_prop

lemma high (f : C(Band r, ℝ)) (s : ℝ) (hs : r^2+1 < s) : extend r f s = 0 := by
  unfold extend
  rw [max_eq_left (by linarith : r^2+1-s ≤ 0), min_eq_right (by norm_num), zero_mul]

lemma agrees (f : C(Band r, ℝ)) (s : Band r) : extend r f s.val = f s := by
  unfold extend
  rw [min_eq_left (le_max_of_le_right (by linarith [s.property.2])), one_mul]
  congr 1
  apply Subtype.ext
  change max 0 (min (r^2) s.val) = s.val
  rw [min_eq_right s.property.2, max_eq_right s.property.1]

end Band

section

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {j : ℕ} {r : ℝ}

def radialFactor (j : ℕ) (r : ℝ) :=
  unitVolume W * (j.factorial : ℝ) * step j r ^ j

lemma radialFactor_pos (hj : 0 < j) (hr : 0 < r) : 0 < radialFactor W j r := by
  have he := unitVolume_pos W
  unfold radialFactor step
  positivity

def radialSum (j : ℕ) (r : ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ range (j+1), signBin j i * ∫ z : W, f (i * step j r + ‖z‖^2)

lemma radial_int {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ s, B < s → f s = 0) (t : ℝ) :
    Integrable (fun z : W => f (t + ‖z‖^2)) volume := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  refine HasCompactSupport.intro (isCompact_closedBall (0:W) (√(B-t))) ?_
  intro z hz
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  exact hB _ (by linarith [Real.lt_sq_of_sqrt_lt hz])

lemma radial_value (hj : 0 < j) (hv : Module.finrank ℝ W = 2*j) (r : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ s, B < s → f s = 0) :
    ∃ c : Band r, radialSum W j r f = radialFactor W j r * f c.val := by
  obtain ⟨c,hc,e⟩ := radial_mean W hj hv hf (step_nn j r)
    (show (j:ℝ) * step j r ≤ max (r^2) B from (step_eq hj _).trans_le (le_max_left ..))
    (fun s h => hB s ((le_max_right ..).trans_lt h))
  rw [step_eq hj] at hc
  exact ⟨⟨c,hc⟩,e⟩

lemma radial_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {B C : ℝ} (hB : ∀ s, B < s → f s = 0) (hC : ∀ s, C < s → g s = 0) (j : ℕ) (r : ℝ) :
    radialSum W j r (fun s => f s - g s) = radialSum W j r f - radialSum W j r g := by
  rw [radialSum, radialSum, radialSum, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [integral_sub (radial_int W hf hB _)
    (radial_int W hg hC _), mul_sub]

def bandForm (j : ℕ) (r : ℝ) : C(Band r, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (radialFactor W j r)⁻¹ * radialSum W j r (Band.extend r f)
  map_add' f g := by
    have e (x : ℝ) : Band.extend r (f+g) x = Band.extend r f x + Band.extend r g x :=
      mul_add ..
    simp only [radialSum, e]
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [integral_add (radial_int W (Band.cont f) (Band.high f) _)
      (radial_int W (Band.cont g) (Band.high g) _), mul_add]
  map_smul' c f := by
    have e (x : ℝ) : Band.extend r (c • f) x = c * Band.extend r f x := mul_left_comm ..
    simp only [radialSum, e, integral_const_mul, RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm c, Finset.mul_sum (a := c)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    ring

lemma bandForm_value (hj : 0 < j) (hv : Module.finrank ℝ W = 2*j) (hr : 0 < r)
    (f : C(Band r, ℝ)) : ∃ c : Band r, bandForm W j r f = f c := by
  obtain ⟨c,e⟩ := radial_value W hj hv r (Band.cont f) (Band.high f)
  exact ⟨c, by
    change (radialFactor W j r)⁻¹ * radialSum W j r (Band.extend r f) = _
    rw [e,Band.agrees,inv_mul_cancel_left₀ (radialFactor_pos W hj hr).ne']⟩

theorem radial_law (hj : 0 < j) (hv : Module.finrank ℝ W = 2*j) (hr : 0 < r) :
    ∃ ρ : Measure (Band r), IsProbabilityMeasure ρ ∧
      ∀ f : ℝ → ℝ, Continuous f → ∀ B, (∀ s, B < s → f s = 0) →
        radialSum W j r f = radialFactor W j r * ∫ s, f s.val ∂ρ := by
  obtain ⟨ρ,hρ,h⟩ := represent (bandForm W j r) (by
    intro f hf
    obtain ⟨c,hc⟩ := bandForm_value W hj hv hr f
    exact hc.trans_ge (hf c)) (by
    obtain ⟨c,hc⟩ := bandForm_value W hj hv hr 1
    exact hc)
  refine ⟨ρ,hρ,fun f hf B hB => ?_⟩
  let g : C(Band r, ℝ) := ⟨fun s => f s.val,by fun_prop⟩
  have he : radialSum W j r f = radialSum W j r (Band.extend r g) := by
    obtain ⟨c,e⟩ := radial_value W hj hv r (hf.sub (Band.cont g))
      (B := max B (r^2+1)) (fun s hs => by
        simp only [Pi.sub_apply,hB _ ((le_max_left ..).trans_lt hs),
          Band.high _ _ ((le_max_right ..).trans_lt hs),sub_self])
    change radialSum W j r (fun x => f x - Band.extend r g x) = _ at e
    rw [radial_sub W hf (Band.cont g) hB (Band.high g), Pi.sub_apply, Band.agrees,
      show g c = f c.val from rfl, sub_self,mul_zero,sub_eq_zero] at e
    exact e
  rw [he, show (∫ s, f s.val ∂ρ) = _ from h g]
  exact (mul_inv_cancel_left₀ (radialFactor_pos W hj hr).ne' _).symm

end

end TruthMines.WeakSlicing
