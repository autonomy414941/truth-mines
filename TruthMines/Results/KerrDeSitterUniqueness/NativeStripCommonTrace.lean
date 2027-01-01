/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripWindowBound

/-! # A single constant trace along an entire edge

Strong (L¹) convergence to constants on nested bounded intervals
identifies one common spatial constant by their positive-length
overlap. Restriction then gives the same strong convergence on every
bounded interval, in particular every translated unit window.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- The fixed-trace conclusion is independent of the bounded window.
No uniform rate of convergence on the chosen exhaustion is assumed. -/
theorem trace_common_constant_of_exhaustion (f : ℕ→ℝ→ℝ) (hf : ∀n,Continuous (f n))
    (h : ∀ k:ℕ,∃ C:ℝ,Tendsto (fun n=>∫x in Icc (-(k:ℝ)-1) ((k:ℝ)+1),|f n x-C|)
      atTop (𝓝 0)) :
    ∃ C:ℝ,∀ a b:ℝ,Tendsto (fun n=>∫x in Icc a b,|f n x-C|) atTop (𝓝 0) := by
  let I (k : ℕ) := Icc (-(k:ℝ)-1) ((k:ℝ)+1)
  choose C hC using h
  have hI (n k : ℕ) (c : ℝ) : IntegrableOn (fun x=>|f n x-c|) (I k) :=
    ((hf n).sub continuous_const).abs.continuousOn.integrableOn_compact isCompact_Icc
  have hsub (k : ℕ) : Icc (-1:ℝ) 1⊆I k := by
    intro x hx
    change x∈Icc (-(k:ℝ)-1) ((k:ℝ)+1)
    exact ⟨by linarith [hx.1,Nat.cast_nonneg (α:=ℝ) k],by linarith [hx.2,Nat.cast_nonneg (α:=ℝ) k]⟩
  have hoverlap (k : ℕ) : Tendsto (fun n=>∫x in Icc (-1:ℝ) 1,|f n x-C k|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n=>integral_nonneg (fun _=>abs_nonneg _))
      (fun n=>setIntegral_mono_set (hI n k (C k)) (Eventually.of_forall fun _=>abs_nonneg _)
        (Eventually.of_forall (hsub k))) (hC k)
  have hconst (k : ℕ) : C k=C 0 := by
    have H (n : ℕ) : 2*|C k-C 0|≤
        (∫x in Icc (-1:ℝ) 1,|f n x-C k|)+(∫x in Icc (-1:ℝ) 1,|f n x-C 0|) := by
      have hIk := (hI n k (C k)).mono_set (hsub k)
      have hI0 := (hI n 0 (C 0)).mono_set (hsub 0)
      have hi : IntegrableOn (fun _:ℝ=>|C k-C 0|) (Icc (-1:ℝ) 1) volume :=
        continuous_const.continuousOn.integrableOn_compact isCompact_Icc
      have H := setIntegral_mono_on hi (hIk.add hI0) measurableSet_Icc (fun x _=>by
        change |C k-C 0|≤|f n x-C k|+|f n x-C 0|
        have H := abs_sub (f n x-C 0) (f n x-C k)
        rw [show f n x-C 0-(f n x-C k)=C k-C 0 by ring,add_comm] at H
        exact H)
      change (∫_x in Icc (-1:ℝ) 1,|C k-C 0|)≤
        ∫x in Icc (-1:ℝ) 1,|f n x-C k|+|f n x-C 0| at H
      rw [integral_add hIk hI0,setIntegral_const,smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ)≤1)] at H
      norm_num at H
      exact H
    have hlim : Tendsto
        (fun n=>(∫x in Icc (-1:ℝ) 1,|f n x-C k|)+(∫x in Icc (-1:ℝ) 1,|f n x-C 0|))
        atTop (𝓝 0) := by simpa only [zero_add] using (hoverlap k).add (hoverlap 0)
    have hle : 2*|C k-C 0|≤0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall H)
    have hz : |C k-C 0|=0 := le_antisymm (by linarith) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  refine ⟨C 0,?_⟩
  intro a b
  obtain ⟨k,hk⟩ := exists_nat_ge (max |a| |b|)
  have hsub' : Icc a b⊆I k := by
    intro x hx
    change x∈Icc (-(k:ℝ)-1) ((k:ℝ)+1)
    exact ⟨by linarith [hx.1,neg_abs_le a,(le_max_left |a| |b|).trans hk],
      by linarith [hx.2,le_abs_self b,(le_max_right |a| |b|).trans hk]⟩
  have hlim := hC k
  rw [hconst k] at hlim
  refine squeeze_zero (fun n=>integral_nonneg (fun _=>abs_nonneg _))
    (fun n=>setIntegral_mono_set (hI n k (C 0)) (Eventually.of_forall fun _=>abs_nonneg _)
      (Eventually.of_forall hsub')) hlim

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
