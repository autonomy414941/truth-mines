/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Finite covers by actual unit windows

A fixed bounded translate of an interval is covered by a finite
partition into truncated unit intervals. The angular patch is an
arbitrary measurable subset of the real line. All integrals are the
ordinary restricted Euclidean Lebesgue integrals. This is only the
elementary finite-window comparison needed at the normalization step,
not a bound on a family of solutions or a choice of geometric charts.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.WindowEnergy

/-- Exact additivity across a vertical section of a rectangle.
The half-open partition is disjoint, and its rectangular endpoint
has zero planar volume, even for an unbounded measurable patch. -/
theorem rectangle_integral_split (A : Set ℝ) (f : ℝ×ℝ→ℝ)
    {a c b : ℝ} (hA : MeasurableSet A) (hac : a≤c) (hcb : c≤b)
    (hf : IntegrableOn f (Icc a b ×ˢ A) volume) :
    (∫ z in Icc a b ×ˢ A,f z)=
      (∫ z in Icc a c ×ˢ A,f z)+(∫ z in Icc c b ×ˢ A,f z) := by
  have hd : Disjoint (Icc a c ×ˢ A) (Ioc c b ×ˢ A) := by
    rw [Set.disjoint_left]
    intro z hz h
    exact (not_lt_of_ge hz.1.2) h.1.1
  have hL : Icc a c ×ˢ A ⊆ Icc a b ×ˢ A :=
    fun z hz=>⟨⟨hz.1.1,hz.1.2.trans hcb⟩,hz.2⟩
  have hR : Ioc c b ×ˢ A ⊆ Icc a b ×ˢ A :=
    fun z hz=>⟨⟨hac.trans hz.1.1.le,hz.1.2⟩,hz.2⟩
  have h := setIntegral_union hd (measurableSet_Ioc.prod hA)
    (hf.mono_set hL) (hf.mono_set hR)
  rw [← Set.union_prod,Icc_union_Ioc_eq_Icc hac hcb] at h
  have hre : Ioc c b ×ˢ A =ᵐ[(volume : Measure (ℝ×ℝ))] Icc c b ×ˢ A := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Filter.EventuallyEq.rfl
  rw [setIntegral_congr_set hre] at h
  exact h

/-- A window of length at most n+1 has energy at most (n+1)M.
In the truncated version sign is not needed, because the partition
is exact and endpoint integrals agree. -/
theorem rectangle_integral_le_unit_partition (A : Set ℝ) (f : ℝ×ℝ→ℝ)
    (n : ℕ) {a b M : ℝ} (hA : MeasurableSet A) (hab : a≤b)
    (hlen : b-a≤(n:ℝ)+1) (hM : 0≤M)
    (hf : IntegrableOn f (Icc a b ×ˢ A) volume)
    (hunit : ∀ c d : ℝ,a≤c→c≤d→d≤b→d-c≤1→(∫ z in Icc c d ×ˢ A,f z)≤M) :
    (∫ z in Icc a b ×ˢ A,f z)≤((n:ℝ)+1)*M := by
  induction n generalizing a b with
  | zero =>
    have hlen' : b-a≤1 := by simpa using hlen
    simpa using hunit a b le_rfl hab le_rfl hlen'
  | succ n ih =>
    by_cases hsmall : b-a≤1
    · exact (hunit a b le_rfl hab le_rfl hsmall).trans
        (le_mul_of_one_le_left hM (le_add_of_nonneg_left (Nat.cast_nonneg (n+1))))
    · let c := a+1
      have hac : a≤c := by dsimp [c]; linarith
      have hcb : c≤b := by dsimp [c]; linarith
      have hleft := hunit a c le_rfl hac hcb (by dsimp [c]; linarith)
      have hright := ih hcb (by push_cast at hlen; dsimp [c]; linarith)
        (hf.mono_set (fun z hz=>⟨⟨hac.trans hz.1.1,hz.1.2⟩,hz.2⟩))
        (fun x y hx hxy hy hyx=>hunit x y (hac.trans hx) hxy hy hyx)
      rw [rectangle_integral_split A f hA hac hcb hf]
      push_cast
      linarith

/-- A true rectangle of bounded length needs at most ceil(L)+1
truncated unit intervals. The upper bound is independent of the
position of the window. -/
theorem rectangle_integral_le_finite_window_cover (A : Set ℝ) (f : ℝ×ℝ→ℝ)
    {a b L M : ℝ} (hA : MeasurableSet A) (hab : a≤b)
    (hlen : b-a≤L) (hM : 0≤M)
    (hf : IntegrableOn f (Icc a b ×ˢ A) volume)
    (hunit : ∀ c d : ℝ,a≤c→c≤d→d≤b→d-c≤1→(∫ z in Icc c d ×ˢ A,f z)≤M) :
    (∫ z in Icc a b ×ˢ A,f z)≤((⌈L⌉₊:ℝ)+1)*M :=
  rectangle_integral_le_unit_partition A f ⌈L⌉₊ hA hab
    (by linarith [Nat.le_ceil L]) hM hf hunit

/-- Fixed full unit windows are enough on a half-cylinder: each
truncated interval is contained in the full unit window starting
at its left end. Nonnegativity and integrability on the actual
enlarged window justify this monotonicity. -/
theorem rectangle_integral_le_full_unit_windows (A : Set ℝ) (f : ℝ×ℝ→ℝ)
    {t₀ a b L M : ℝ} (hA : MeasurableSet A) (ht : t₀≤a) (hab : a≤b)
    (hlen : b-a≤L) (hM : 0≤M)
    (hf : IntegrableOn f (Icc a b ×ˢ A) volume)
    (hunit : ∀ t≥t₀,
      IntegrableOn f (Icc t (t+1) ×ˢ A) volume ∧
      (0≤ᵐ[volume.restrict (Icc t (t+1) ×ˢ A)] f) ∧
      (∫ z in Icc t (t+1) ×ˢ A,f z)≤M) :
    (∫ z in Icc a b ×ˢ A,f z)≤((⌈L⌉₊:ℝ)+1)*M := by
  apply rectangle_integral_le_finite_window_cover A f hA hab hlen hM hf
  intro c d hac hcd hdb hwidth
  obtain ⟨hI,hn,hB⟩ := hunit c (ht.trans hac)
  have hs : Icc c d ×ˢ A ⊆ Icc c (c+1) ×ˢ A :=
    fun z hz=>⟨⟨hz.1.1,hz.1.2.trans (by linarith)⟩,hz.2⟩
  exact (setIntegral_mono_set hI hn hs.eventuallySubset).trans hB

end TruthMines.Results.KerrDeSitterUniqueness.WindowEnergy
