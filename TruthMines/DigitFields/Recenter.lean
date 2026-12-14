module

public import TruthMines.DigitFields.Cutoff
public import TruthMines.DigitFields.Fractions
public import TruthMines.DigitFields.Separation

/-!
# Recentering at the actual growth rate

There is no uniform bound on the number of powers that precede the
leading rate after cancellation. Translate their sum as one rational
block. Its denominator is controlled by the original table, and its
absolute value by subtracting the remaining tail from the full sum.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable [Sampling] {A : Type} [Fintype A] {s : A → ℕ → ℚ} {q : ℕ → ℚ} {x : Limit}
  {a p : ℕ} {D H M K U C r : ℝ} {w : Place ℚ}

private theorem tail_bound (hH : 0 < H) (hh : LowComplexityNumbers.Budget s H)
    (hM : H < realPlace.weight * M) {c : ℝ} (h : Printed s w (ray c D) x) :
    Small (-D+(M+1)) x := by
  obtain ⟨b,hb,rfl⟩ := h
  refine Small.sum fun i _ => ?_
  have hi := (hb i).small (r := -D+1) fun _ _ ht => ht.1.trans_lt (lt_add_one _)
  exact ((hh.entry_small hH hM i).mul hi).mono (by linarith)

private theorem add_block {P : ℝ → ℝ → Prop} {u : Limit}
    (h : Printed s w P (x - value q * u)) (hu : InBand w P u) :
    Printed (Sum.elim s (fun _ : Unit => q)) w P x := by
  let t (_ : Unit) := q
  have he : Printed t w P (value q * u) := Written.entry (value ∘ t) () hu
  have h' := Written.add (left_table h t) (right_table s he)
  rwa [sub_add_cancel] at h'

variable [Fact p.Prime]

private theorem translate (ha : 1 < a) (hD : 0 < D) (hH : 0 < H)
    (hh : LowComplexityNumbers.Budget s H)
    (hM : 0 < M) (hM' : H < realPlace.weight * M)
    (hq : q ∈ shiftedBy (powers (a:ℚ)⁻¹) s) (hu : Small (-D+(M+1)) (value q)) :
    ∃ t : Unit → ℕ → ℚ, Stock t (M+1+H+1) ∧
      Printed (Sum.elim s t) (primePlace p) (ray (direction p a) D) (value q) := by
  obtain ⟨_,z,hz,hzm,he⟩ := split_table (p := p) ha hD (hh.moderate hH) hq
  have hs := hu.sub (tail_bound hH hh hM' he)
  rw [sub_sub_cancel] at hs
  have hl := cutoff_level ha hD
  have ht := hl.lower.small_mul hs
  rw [mul_left_comm,inv_mul_cancel₀ hl.ne,mul_one,neg_add_cancel_left] at ht
  exact ⟨_,fun _ => hz.control hh hzm (by positivity) ht,add_block he (firstPower_ray ha hD)⟩

private theorem from_ray {c : ℝ} (hC : |c| ≤ C) (hD : -D ≤ U)
    (h : Printed s w (ray c D) x) :
    Printed s w (Cone C U (c*U) (c*U)) x := by
  obtain ⟨b,hb,rfl⟩ := h
  refine ⟨b,fun i => (hb i).mono ?_,rfl⟩
  rintro u v ⟨hu,hv⟩
  have he := hu.trans hD
  obtain ⟨h₁,h₂⟩ := abs_le.mp hC
  unfold line at hv
  refine ⟨he,?_,?_⟩
  · linarith only [hv,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr he)]
  · linarith only [hv,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr he)]

private theorem recenter (ha : 1 < a) (hC : |direction p a| ≤ C) (hK : 0 < K)
    (hH : 0 < H) (he : H = (Fintype.card A + 1 : ℝ)*K)
    (hM : 0 < M) (hM' : H < realPlace.weight * M)
    (hl : Level U x) (h : Reading a A K x (min r U)) :
    Approx (A ⊕ Unit) (K+(M+1+H+1)) (primePlace p)
      (Cone C U (direction p a * U) (direction p a * U)) x r := by
  obtain ⟨s,q,hs,_,hq,hr⟩ := h
  have hh : LowComplexityNumbers.Budget s H := he.symm ▸ hs.budget hK
  have ht : 0 < M+1+H+1 := by positivity
  rcases le_or_gt 0 U with hU|hU
  · have ho : Stock (fun _ : Unit => (1 : ℕ → ℚ)) (M+1+H+1) := by
      intro i
      filter_upwards with n
      simp only [Pi.one_apply,height_one]
      positivity
    refine ⟨_,_,hs.sum ho hK ht,?_,hr.mono (min_le_left ..)⟩
    exact left_table (from_ray hC (by simpa using hU)
      (suffix_written (p := p) ha (hh.moderate hH) hq).2) _
  have hu : Small (- -U+(M+1)) (value q) := by
    have hu := hl.upper (U+(M+1)) (by linarith)
    simpa using hu.sub (hr.mono ((min_le_right ..).trans (by linarith)))
  obtain ⟨t,ht',he'⟩ := translate (p := p) ha (neg_pos.mpr hU) hH hh hM hM' hq hu
  exact ⟨_,_,hs.sum ht' hK ht,from_ray hC (neg_neg U).le he',hr.mono (min_le_left ..)⟩

theorem Raw.good (ha : 1 < a) (hC : |direction p a| ≤ C) (h : Raw a x) (hl : Level U x) :
    Good (primePlace p) C x U (direction p a * U) (direction p a * U) := by
  obtain ⟨A,iA,K,hK,h⟩ := h
  let H := (Fintype.card A + 1 : ℝ)*K
  let M := (H+1)/realPlace.weight
  have hH : 0 < H := by unfold H; positivity
  have hM : 0 < M := div_pos (by positivity) realPlace.weight_pos
  have hM' : H < realPlace.weight * M := by
    unfold M
    rw [mul_div_cancel₀ _ realPlace.weight_pos.ne']
    linarith
  refine ⟨A ⊕ Unit,inferInstance,K+(M+1+H+1),by positivity,?_⟩
  intro τ D f r
  rw [mul_left_comm D (direction p a)]
  exact recenter ha hC hK hH rfl hM hM' (f.level hl) (h f _)

end TruthMines.DigitFields
