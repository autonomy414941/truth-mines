/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Plane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

open Complex (I)

/-- Decay beats an arbitrary geometric factor for every fixed derivative. -/
theorem summable_decay {A b : ℝ} (ha : 1 ≤ A) (hb : 0 < b) :
    Summable (fun j : ℕ => A^(j+1)*exp (-b*2^j)) := by
  have ha0 : 0 < A := by linarith
  apply Summable.of_norm_bounded_eventually Real.summable_exp_neg_nat
  rw [Nat.cofinite_eq_atTop]
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ)<2 by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)< b/(2*A+1) by positivity)),
    eventually_ge_atTop 1] with j hj hj1
  change (j:ℝ)^1 / 2^j < b/(2*A+1) at hj
  rw [pow_one,div_lt_div_iff₀ (by positivity) (by positivity)] at hj
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hA : A^(j+1) ≤ exp (((j:ℝ)+1)*A) := by
    rw [← Nat.cast_succ,exp_nat_mul]
    exact pow_le_pow_left₀ ha0.le (by linarith [add_one_le_exp A]) _
  apply (mul_le_mul_of_nonneg_right hA (exp_pos _).le).trans
  rw [← exp_add]
  apply exp_le_exp.mpr
  nlinarith [show (1:ℝ) ≤ j by exact_mod_cast hj1]

private def radialProjection : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def spatial (p n : ℝ) : Point →L[ℝ] ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ + n • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private theorem projected {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Point →L[ℝ] ℝ) {u : ℝ → E} (hu : ContDiff ℝ ∞ u) (z : Point) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (u ∘ L) z‖ ≤ ‖iteratedDeriv k u (L z)‖ * ‖L‖^k := by
  rw [L.iteratedFDeriv_comp_right hu _ (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]

private theorem mode_estimate (p n : ℝ) (z : Point) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (oscillation ∘ spatial p n) z‖ ≤ ‖spatial p n‖^k := by
  have h : ‖iteratedDeriv k oscillation (spatial p n z)‖ = 1 := by
    have hh := congrFun (osc_deriv 1 0 1 k) (spatial p n z)
    simpa [osc_norm,norm_pow] using congrArg norm hh
  simpa only [h,one_mul] using projected (spatial p n) osc_smooth z k

private theorem lift_estimate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : Point) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ (f ∘ radialProjection)) z‖ ≤
      ‖Complex.ofRealCLM‖ * (|iteratedDeriv k f z.1| * ‖radialProjection‖^k) := by
  have hs := hf.comp radialProjection.contDiff
  exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
    (hs.contDiffAt (x := z)) (n := k) (by simp)).trans
    (mul_le_mul_of_nonneg_left (projected radialProjection hf z k) (norm_nonneg _))

private theorem spatial_size {p n : ℕ → ℝ} (hp : Size p) (hn : Size n) :
    Size (fun j => ‖spatial (p j) (n j)‖) := by
  have ht := ((show Size (fun j => |p j|) from by simpa only [Size,abs_abs] using hp).bound whole).add
    ((show Size (fun j => |n j|) from by simpa only [Size,abs_abs] using hn).bound whole)
  obtain ⟨C,hC,hb⟩ := ht.bound
  refine ⟨C,hC,fun j => ?_⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  apply le_trans (b := |p j|+|n j|)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    change ‖p j*z.2.1+n j*z.2.2‖ ≤ _
    rw [Real.norm_eq_abs,add_mul (|p j|)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 : |z.2.1| ≤ ‖z‖ := by
      rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs]
      exact le_max_of_le_right (le_max_left _ _)
    have h2 : |z.2.2| ≤ ‖z‖ := by
      simp only [Prod.norm_def,Real.norm_eq_abs]
      exact le_max_of_le_right (le_max_right _ _)
    gcongr
  · simpa [abs_of_nonneg (by positivity : 0 ≤ |p j|+|n j|)] using hb j 0 (mem_univ _)


variable {f : Family} {p n : ℕ → ℝ}

def series (f : Family) (p n : ℕ → ℝ) : Field :=
  fun z => ∑' j, packet (f j) (p j) (n j) z

private theorem packet_bound (hf : Rapid f) (hp : Size p) (hn : Size n) (k : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ j z,
      ‖iteratedFDeriv ℝ k (packet (f j) (p j) (n j)) z‖ ≤ v j := by
  let b (i : ℕ) (j : ℕ) (r : ℝ) :=
    (k.choose i:ℝ) * (‖Complex.ofRealCLM‖ * (|jet i f j r| * ‖radialProjection‖^i)) *
      ‖spatial (p j) (n j)‖^(k-i)
  have hh (i : ℕ) : Bound whole decay (b i) := by
    have hs := ((spatial_size hp hn).pow (k-i)).bound whole
    have hg : Bound whole decay (fun j r => |jet i f j r|) := by
      obtain ⟨A,hA,h⟩ := (hf.jets i).bound
      exact ⟨(hf.jets i).pos,A,hA,fun j r hr => by rw [abs_abs];exact h j r hr⟩
    have h := ((Bound.constant whole (k.choose i:ℝ)).mul
      ((Bound.constant whole ‖Complex.ofRealCLM‖).mul
        (hg.mul (Bound.constant whole (‖radialProjection‖^i))))).mul hs
    rw [mul_one, mul_one, one_mul, one_mul] at h
    exact h
  obtain ⟨A,hA,hf'⟩ := (Bound.sum (a := Finset.range (k+1))
    (fun j => (exp_pos _).le) (fun i _ => hh i)).bound
  refine ⟨fun j => A^(j+1)*decay j,?_,fun j z => ?_⟩
  · simpa only [decay,neg_one_mul] using summable_decay hA zero_lt_one
  let L := Complex.ofRealCLM ∘ (f j ∘ radialProjection)
  let G := oscillation ∘ spatial (p j) (n j)
  have hL : ContDiff ℝ ∞ L := Complex.ofRealCLM.contDiff.comp
    ((hf.smooth j).comp radialProjection.contDiff)
  have hG : ContDiff ℝ ∞ G := osc_smooth.comp (spatial _ _).contDiff
  apply (norm_iteratedFDeriv_mul_le hL hG z (n := k) (by simp)).trans
  refine le_trans ?_ ((le_abs_self _).trans (hf' j z.1 (mem_univ _)))
  simp only [Finset.sum_apply]
  apply Finset.sum_le_sum
  intro i _
  unfold b
  exact mul_le_mul (mul_le_mul_of_nonneg_left (lift_estimate (hf.smooth j) z i)
    (by positivity)) (mode_estimate (p j) (n j) z (k-i)) (norm_nonneg _) (by positivity)

theorem series_smooth (hf : Rapid f) (hp : Size p) (hn : Size n) :
    ContDiff ℝ ∞ (series f p n) := by
  choose v hv h using packet_bound hf hp hn
  exact contDiff_tsum (fun j => packet_smooth (hf.smooth j) (p j) (n j))
    (v := v) (fun k _ => hv k) (fun k j z _ => h k j z)

end TruthMines.Results.SharpWaveThreshold
