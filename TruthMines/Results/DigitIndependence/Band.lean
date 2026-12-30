module

public import TruthMines.Results.DigitIndependence.Convergence

/-!
# Spectral subspaces in the field of sequences

A band is specified by a region in the plane of the real rate and
one other rate. After passing to the sequence field, disjoint bands
can be separated even in an estimate with an error term.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable [Sampling] {w : Place ℚ} {P Q R : ℝ → ℝ → Prop} {x y : Limit} {r : ℝ}

theorem band_mul {u v : ℕ → ℚ} (hu : u ∈ band realPlace w P) (hv : v ∈ band realPlace w Q)
    (h : ∀ a b c d, P a b → Q c d → R (a+c) (b+d)) :
    u*v ∈ band realPlace w R := by
  unfold band at hu hv
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih
  | mem u hu =>
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
    | mem v hv =>
      refine Submodule.subset_span ⟨(shifts ℚ).mul_mem hu.1 hv.1, ?_⟩
      rw [shift_rate_mul _ hu.1 hv.1,shift_rate_mul _ hu.1 hv.1]
      exact h _ _ _ _ hu.2 hv.2

theorem band_const (w : Place ℚ) (h : P 0 0) (a : ℚ) :
    (fun _ : ℕ => a) ∈ band realPlace w P := by
  have ho : (1 : ℕ → ℚ) ∈ band realPlace w P := by
    refine Submodule.subset_span ⟨(shifts ℚ).one_mem, ?_⟩
    change P (rate realPlace (fun _ => 1)) (rate w (fun _ => 1))
    rwa [rate_const,rate_const]
  simpa only [Pi.smul_def,Pi.one_apply,smul_eq_mul,mul_one] using Submodule.smul_mem _ a ho

theorem value_smul {u : ℕ → ℚ} (hu : Moderate u) (a : ℚ) :
    value (a • u) = a • value u := by
  change value ((fun _ => a) * u) = _
  rw [value_mul (Moderate.const _) hu,value_const,Rat.smul_def]

def InBand (w : Place ℚ) (P : ℝ → ℝ → Prop) (x : Limit) :=
  ∃ u ∈ band realPlace w P, value u = x

namespace InBand

theorem mono (hx : InBand w P x) (h : ∀ a b, P a b → Q a b) : InBand w Q x := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨u,band_le h hu,rfl⟩

theorem zero : InBand w P 0 := ⟨0,Submodule.zero_mem _,value_zero⟩

theorem rat (h : P 0 0) (a : ℚ) : InBand w P (a:Limit) :=
  ⟨_,band_const w h a,value_const a⟩

theorem add (hx : InBand w P x) (hy : InBand w P y) : InBand w P (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨_,Submodule.add_mem _ hu hv,value_add (coeff_moderate (band_coeff hu))
    (coeff_moderate (band_coeff hv))⟩

theorem sub (hx : InBand w P x) (hy : InBand w P y) : InBand w P (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨_,Submodule.sub_mem _ hu hv,value_sub (coeff_moderate (band_coeff hu))
    (coeff_moderate (band_coeff hv))⟩

theorem mul (hx : InBand w P x) (hy : InBand w Q y)
    (h : ∀ a b c d, P a b → Q c d → R (a+c) (b+d)) : InBand w R (x*y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨_,band_mul hu hv h,value_mul (coeff_moderate (band_coeff hu))
    (coeff_moderate (band_coeff hv))⟩

theorem sum {I : Type} {s : Finset I} {f : I → Limit}
    (h : ∀ i ∈ s, InBand w P (f i)) : InBand w P (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem small (hx : InBand w P x) (h : ∀ a b, P a b → a < r) : Small r x := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact (value_small (coeff_moderate (band_coeff hu))).mpr (band_slow h hu)

theorem vanish (hx : InBand w P x) (hs : Small r x) (h : ∀ a b, P a b → r ≤ a) : x = 0 := by
  obtain ⟨u,hu,rfl⟩ := hx
  have hm := coeff_moderate (band_coeff hu)
  exact (value_eq_zero hm).mpr (eq_zero_of_slow hu ((value_small hm).mp hs) h)

theorem separate (hx : InBand w P x) (hy : InBand w Q y)
    (h : ∀ a b, P a b → Q a b → False) (hs : Small r (x-y)) : Small r x := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have hm := coeff_moderate (band_coeff hu)
  have hn := coeff_moderate (band_coeff hv)
  rw [← value_sub hm hn,value_small (moderate_sub hm hn)] at hs
  rw [value_small hm]
  by_contra hf
  obtain ⟨a,b,_,ha,hb⟩ := common_pair hu hv hs hf
  exact h a b ha hb

theorem split (hx : InBand w P x) (Q : ℝ → ℝ → Prop) :
    ∃ y, InBand w (fun a b => P a b ∧ Q a b) y ∧
      InBand w (fun a b => P a b ∧ ¬ Q a b) (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,z,hz,rfl⟩ := band_split hu Q
  refine ⟨_,⟨v,hv,rfl⟩,z,hz,?_⟩
  rw [value_add (coeff_moderate (band_coeff hv)) (coeff_moderate (band_coeff hz)),
    add_sub_cancel_left]

end InBand

end TruthMines.DigitIndependence
