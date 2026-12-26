module

public import TruthMines.Results.TwistDensity.Rows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Loading the sample with the full multiplicities of the completions -/

public section

namespace TruthMines.Results.TwistDensity

open HybridDensity Finset Filter
open scoped Classical Topology

variable {d : ℕ} {F : Family d} {σ δ : ℝ}

private theorem log_small {A : ℝ} (hA : 1 ≤ A) (m : ℕ) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop,
      Real.log (A * (4 * T) ^ m * A) / Real.log (30 / 29) ≤ T ^ δ := by
  let c := Real.log (30 / 29)
  have hc : 0 < c := Real.log_pos (by norm_num)
  let b := Real.log (A * 4 ^ m * A)
  have he : Tendsto (fun T : ℝ => b * T ^ (-δ) + (m : ℝ) * (Real.log T / T ^ δ))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).const_mul b).add
      ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.const_mul (m : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), he.eventually (gt_mem_nhds hc)] with T ht hh
  have ht0 : 0 < T := by linarith
  change b * T ^ (-δ) + (m : ℝ) * (Real.log T / T ^ δ) < c at hh
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, ← mul_div_assoc, ← add_div,
    div_lt_iff₀ (by positivity)] at hh
  rw [show A * (4 * T) ^ m * A = A * 4 ^ m * A * T ^ m by rw [mul_pow]; ring,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,div_le_iff₀ hc,mul_comm (T ^ δ)]
  exact hh.le

theorem eventually_load (hf : F.Admissible) (hσ : 1 / 2 < σ) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ B : Box, ∀ Z : Finset (Twist × ℂ),
      Set.InjOn B.variablePart (Prod.fst '' (Z : Set (Twist × ℂ))) →
      (∀ z ∈ Z, z.1 ∈ F.twists ∧ B.Contains z.1 ∧
          (z.1.q : ℝ) * (1 + |z.2.im|) ≤ T ∧ |z.2.im - B.center| ≤ B.H ∧
          σ ≤ z.2.re ∧ z.2.re ≤ 1) →
      Sample F (Z.biUnion (copies F)) T σ ∧ Population B (Z.biUnion (copies F)) (T ^ δ) := by
  obtain ⟨A,hA,hg,hl⟩ := hf.strip_bound
  filter_upwards [eventually_ge_atTop (2 : ℝ), log_small hA (2*d) hδ] with T ht hh
  intro B Z hi hz
  let S := Z.biUnion (copies F)
  have mem (i : Mark) (h : i ∈ S) : (i.1,i.2.1) ∈ Z ∧
      i.2.2 < analyticOrderNatAt (F.L i.1) i.2.1 := by
    obtain ⟨z,hz',hc⟩ := mem_biUnion.mp h
    obtain ⟨rfl,hm⟩ := (mem_copies _ _ _).mp hc
    obtain ⟨hm',_,_,_,hb,_⟩ := hz _ hz'
    exact ⟨hz', by rw [hf.multiplicity hm' (hσ.trans_le hb)]; exact hm⟩
  have h (i : Mark) (hi : i ∈ S) := hz _ (mem i hi).1
  have hs : Sample F S T σ := ⟨ht,fun i hi => (h i hi).1,fun i hi => (h i hi).2.2.1,
    fun i hi => (h i hi).2.2.2.2,fun i hi => (mem i hi).2⟩
  refine ⟨hs,fun i hi => (h i hi).2.1,fun i hi => (h i hi).2.2.2.1,?_,?_,by positivity⟩
  · intro i hi' j hj he
    exact hi ⟨_,(mem i hi').1,rfl⟩ ⟨_,(mem j hj).1,rfl⟩ he
  · intro x v
    exact (windowMass_bound (F := F.L) ht hA hs.budget
      (fun i hi => ⟨hσ.le.trans (hs.strip i hi).1,(hs.strip i hi).2⟩)
      hs.index (fun i hi => hf.differentiable_L (hs.member i hi))
      (fun i hi => hl _ (hs.member i hi)) (fun i hi => hg _ (hs.member i hi)) x v).trans hh

end TruthMines.Results.TwistDensity
