module

public import TruthMines.Results.LowComplexityNumbers.TailTable

/-!
# Separating one expansion from a finite sum

At large D, the portions of two different rays seen within a fixed
distance of real rate −D grow arbitrarily far apart at the other
place. The other rays need only be distinct from the chosen one.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable {I : Type} [Fintype I] {c : I → ℝ} {i : I} {B : ℝ}

def others (c : I → ℝ) (i : I) (D u v : ℝ) :=
  ∃ j, j ≠ i ∧ ray (c j) D u v

private theorem disjoint_rays (hc : ∀ j, j ≠ i → c i ≠ c j) (B L : ℝ) :
    ∀ᶠ D in atTop, Apart (ray (c i) D) (others c i D) (-D-B) L := by
  have hh (j : I) : ∀ᶠ D : ℝ in atTop, j ≠ i →
      L + |c i| * B + |c j| * B < |c i-c j| * D := by
    by_cases hj : j = i
    · exact .of_forall fun _ h => (h hj).elim
    exact ((tendsto_id.const_mul_atTop (abs_pos.mpr (sub_ne_zero.mpr (hc j hj)))).eventually
      (eventually_gt_atTop _)).mono fun _ h _ => h
  filter_upwards [eventually_all.mpr hh,eventually_ge_atTop (0:ℝ)] with D h hD
  rintro a b u v ⟨ha,rfl⟩ ⟨j,hj,hu,rfl⟩ ha' hu'
  have he (k y : ℝ) (hy : y ≤ -D) (hy' : -D-B ≤ y) : |k*(D+y)| ≤ |k| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _)
  have he' : |c i-c j| * D ≤ |c i*a-c j*u| + |c i| * B + |c j| * B := by
    rw [← abs_of_nonneg hD]
    rw [← abs_mul,show (c i-c j)*D = -(c i*a-c j*u) + c i*(D+a) - c j*(D+u) by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) (he _ _ hu hu'))
    rw [abs_neg]
    exact add_le_add le_rfl (he _ _ ha ha')
  linarith only [h j hj,he']

variable [Sampling] {A : I → Type} [∀ j, Fintype (A j)]
  {t : (j : I) → A j → ℕ → ℚ} {w : Place ℚ} {P Q : ℝ → ℝ → Prop}

private theorem budget_all {H : I → ℝ} (ht : ∀ j, Budget (t j) (H j)) :
    Budget (fun a : Sigma A => t a.1 a.2) (1 + ∑ j, H j) := by
  filter_upwards [eventually_all.mpr ht] with n hn
  rw [Fintype.sum_sigma,add_mul,Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => hn j).trans (le_add_of_nonneg_left (by positivity))

private theorem sum_printed {J : Type} {z : J → ℕ → ℚ} [Fintype J]
    {K : Type} {s : Finset K} {y : K → Limit} (h : ∀ i ∈ s, Printed z w P (y i)) :
    Printed z w P (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => InBand.zero,by simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact Written.add (h j (by simp)) (ih fun k hk => h k (by simp [hk]))

private theorem lift_printed {y : Limit} (ht : Printed (t i) w P y)
    (h : ∀ a b, P a b → Q a b) :
    Printed (fun a : Sigma A => t a.1 a.2) w Q y := by
  obtain ⟨d,hd,rfl⟩ := ht
  let z : Sigma A → ℕ → ℚ := fun a => t a.1 a.2
  refine sum_printed (z := z) (y := fun j => value (t i j) * d j) ?_
  intro j _
  exact Written.entry (value ∘ z) (Sigma.mk i j) ((hd j).mono h)

private theorem separate_sum {H M S d R D : ℝ} {y : I → Limit}
    (hH : 0 < H) (hh : Budget (fun a : Sigma A => t a.1 a.2) H)
    (hM : H < realPlace.weight * M)
    (hS : 3 + H + 4 * Fintype.card (Sigma A) * H < realPlace.weight * (S-1))
    (hd : 0 ≤ d) (hd' : 8 * Fintype.card (Sigma A) * H + 2 < w.weight * d)
    (hp : Apart (ray (c i) D) (others c i D) R (Fintype.card (Sigma A) * d))
    (hy : ∀ j, Printed (t j) w (ray (c j) D) (y j)) (hs : Small (R-S) (∑ j, y j)) :
    Small (M+R) (y i) := by
  let z := ∑ j ∈ Finset.univ.erase i, y j
  have hz : Printed (fun a : Sigma A => t a.1 a.2) w (others c i D) z :=
    sum_printed fun j hj => lift_printed (hy j)
      (fun _ _ h => ⟨j,(Finset.mem_erase.mp hj).1,h⟩)
  have h₀ : Printed (fun a : Sigma A => t a.1 a.2) w (others c i D) 0 :=
    ⟨0,fun _ => InBand.zero,by simp⟩
  refine separation hH hh hM hS hd hd'
    (lift_printed (hy i) (fun _ _ => id)) (Written.sub h₀ hz) hp ?_
  rw [zero_sub,sub_neg_eq_add,show y i + z = ∑ j, y j from
    Finset.add_sum_erase _ y (Finset.mem_univ _)]
  exact hs

omit [Sampling] in
/-- For any desired gain B in the singled-out term there is a fixed
precision loss. The loss is independent of the distance D along the rays. -/
theorem separate_rays (w : Place ℚ) (hc : ∀ j, j ≠ i → c i ≠ c j)
    (A : I → Type) [∀ j, Fintype (A j)] {H : I → ℝ} (hH : ∀ j, 0 < H j) (B : ℝ) :
    ∃ W : ℝ, ∀ᶠ D in atTop, ∀ [Sampling] (t : (j : I) → A j → ℕ → ℚ) (y : I → Limit),
      (∀ j, Budget (t j) (H j)) →
      (∀ j R, ∃ z, Printed (t j) w (ray (c j) D) z ∧ Small R (y j - z)) →
      Small (-D-W) (∑ j, y j) → Small (-D-B) (y i) := by
  let L := 1 + ∑ j, H j
  have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => (hH j).le)
  let v := realPlace
  let N := (Fintype.card (Sigma A) : ℝ)
  let M := (1+L)/v.weight
  let S := (4+L+4*N*L)/v.weight+1
  let d := (8*N*L+3)/w.weight
  have hM : L < v.weight * M := by
    rw [show v.weight * M = 1+L from mul_div_cancel₀ _ v.weight_pos.ne']
    linarith
  have hS : 3 + L + 4*N*L < v.weight * (S-1) := by
    dsimp only [S]
    rw [add_sub_cancel_right,mul_div_cancel₀ _ v.weight_pos.ne']
    linarith
  have hd : 0 ≤ d := by
    have := w.weight_pos
    dsimp [d,N]
    positivity
  have hd' : 8*N*L + 2 < w.weight * d := by
    dsimp only [d]
    rw [mul_div_cancel₀ _ w.weight_pos.ne']
    linarith
  refine ⟨B+M+S,?_⟩
  filter_upwards [disjoint_rays hc (B+M) (N*d)] with D hp
  intro σ t y ht hy hs
  let R := -D-(B+M)
  choose z hz he using fun j => hy j (min (-D-B) (R-S))
  have hs' : Small (R-S) (∑ j, z j) := by
    have h := (Small.sum (s := Finset.univ) (f := fun j => y j - z j)
      (fun j _ => (he j).mono (min_le_right ..)))
    erw [Finset.sum_sub_distrib] at h
    have h₁ := (hs.mono (show -D-(B+M+S) ≤ R-S by dsimp [R]; linarith)).sub h
    erw [sub_sub_cancel] at h₁
    exact h₁
  have hz' := separate_sum hL (budget_all ht) hM hS hd hd' hp hz hs'
  have hy' := ((he i).mono (min_le_left ..)).add
    (hz'.mono (show M+R ≤ -D-B by dsimp [R]; linarith))
  rwa [sub_add_cancel] at hy'

end TruthMines.LowComplexityNumbers
