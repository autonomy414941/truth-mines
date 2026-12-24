module

public import TruthMines.Core.NumberTheory.Analytic.Waring.MinorArcs

/-!
# The power-saving Waring minor-arc integral

The entire complement of the standard major arcs is controlled by the
uniform Weyl estimate and Hua's highest dyadic moment. This proves the
minor-arc error needed in the classical Waring asymptotic, for every
number of variables at least `2^k + 1`.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The minor arcs of the unit interval at the natural kth-power scale. -/
def waringMinorArcs (k N : ℕ) (P : ℝ) : Set ℝ :=
  Ioc 0 1 \ majorArcs (N ^ k) P

/-- The actual minor-arc contribution to the ordered representation count
has a power saving whenever s is at least 2^k+1 and the arc cutoff is N^δ,
where 0 < δ ≤ 1. The displayed saving is δ/2^k. -/
theorem waring_minor_arc_integral (k s : ℕ) (hk : 2 ≤ k) (hs : 2 ^ k + 1 ≤ s)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 0 < N →
      ‖∫ α in waringMinorArcs k N ((N : ℝ) ^ δ),
          waringExpSum k N α ^ s * (𝐞 (-(α * n)) : ℂ)‖ ≤
        C * (N : ℝ) ^ ((s : ℝ) - k - δ / ((2 ^ k : ℕ) : ℝ)) := by
  let K := 2 ^ k
  let t := s - K
  have hKt : K + t = s := Nat.add_sub_cancel' (by omega)
  have ht : 1 ≤ t := by omega
  have hKk : k ≤ K := (Nat.lt_two_pow_self).le
  let κ : ℝ := 1 / ((2 ^ (k - 1) : ℕ) : ℝ)
  have hκ : 0 < κ := by unfold κ; positivity
  let η := δ * κ / (2 * ((s : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D, hD, hw⟩ := waring_weyl_minor_arc k hk η hη
  obtain ⟨B, hB, hm⟩ := hua_lemma k hk k (by omega) le_rfl η hη
  refine ⟨D ^ t * B, by positivity, ?_⟩
  intro N n hN
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let P := (N : ℝ) ^ δ
  have hP : 1 ≤ P := Real.one_le_rpow hN1 hδ.le
  have hPN : P ≤ N := by
    unfold P
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hδ1
  let A := D ^ t * (N : ℝ) ^ ((1 + η - δ * κ) * t)
  have hA : 0 ≤ A := by unfold A; positivity
  let M := waringMinorArcs k N P
  have hM : MeasurableSet M := measurableSet_Ioc.diff (measurableSet_majorArcs _ _)
  have hMI : M ⊆ Ioc (0 : ℝ) 1 := sdiff_subset
  have hMC : M ⊆ Icc (0 : ℝ) 1 := hMI.trans Ioc_subset_Icc_self
  let F (α : ℝ) : ℂ := waringExpSum k N α ^ s * (𝐞 (-(α * n)) : ℂ)
  let G (α : ℝ) : ℝ := A * ‖waringExpSum k N α‖ ^ K
  have hFc : Continuous F := by unfold F; fun_prop
  have hGc : Continuous G := by unfold G; fun_prop
  have hp (α : ℝ) (hα : α ∈ M) : ‖F α‖ ≤ G α := by
    have hw' := hw N P α hN hP hPN hα.2
    unfold P at hw'
    change ‖waringExpSum k N α‖ ≤ D * (N : ℝ) ^ (1 + η) * ((N : ℝ) ^ δ) ^ (-κ) at hw'
    rw [← Real.rpow_mul hN0.le, mul_assoc, ← Real.rpow_add hN0] at hw'
    have hw'' : ‖waringExpSum k N α‖ ≤ D * (N : ℝ) ^ (1 + η - δ * κ) := by
      rw [show 1 + η + δ * (-κ) = 1 + η - δ * κ by ring] at hw'
      exact hw'
    have hwt := pow_le_pow_left₀ (norm_nonneg _) hw'' t
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 + η - δ * κ)) t, ← Real.rpow_mul hN0.le] at hwt
    change ‖waringExpSum k N α‖ ^ t ≤ A at hwt
    unfold F G
    rw [norm_mul, norm_pow, Circle.norm_coe, mul_one, ← hKt, pow_add]
    exact (mul_le_mul_of_nonneg_left hwt (by positivity)).trans_eq (mul_comm _ _)
  have hGi : IntegrableOn G (Ioc (0 : ℝ) 1) := hGc.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hFi : IntegrableOn (fun α ↦ ‖F α‖) M := hFc.norm.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set hMC
  have hmain : ‖∫ α in M, F α‖ ≤ A * (∫ α in (0 : ℝ)..1, ‖waringExpSum k N α‖ ^ K) := by
    calc
      _ ≤ ∫ α in M, ‖F α‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ α in M, G α := setIntegral_mono_on hFi (hGi.mono_set hMI) hM hp
      _ ≤ ∫ α in Ioc (0 : ℝ) 1, G α := setIntegral_mono_set hGi
        (Filter.Eventually.of_forall (fun α ↦ by unfold G; positivity)) hMI.eventuallySubset
      _ = _ := by unfold G; rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
  have hmoment := hm N hN
  change (∫ α in (0 : ℝ)..1, ‖waringExpSum k N α‖ ^ K) ≤
    B * (N : ℝ) ^ (K - k) * (N : ℝ) ^ η at hmoment
  have he : (1 + η - δ * κ) * (t : ℝ) + ((K - k : ℕ) : ℝ) + η ≤
      (s : ℝ) - k - δ / ((2 ^ k : ℕ) : ℝ) := by
    have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
    have hts : (t : ℝ) + 1 ≤ (s : ℝ) + 1 := by
      exact_mod_cast (Nat.succ_le_succ (Nat.sub_le _ _))
    have hsum : (K : ℝ) + (t : ℝ) = (s : ℝ) := by exact_mod_cast hKt
    have hcast : ((K - k : ℕ) : ℝ) = (K : ℝ) - k := Nat.cast_sub hKk
    have hηt : η * ((t : ℝ) + 1) ≤ δ * κ / 2 := by
      calc
        _ ≤ η * ((s : ℝ) + 1) := mul_le_mul_of_nonneg_left hts hη.le
        _ = _ := by unfold η; field_simp
    have hδt : δ * κ ≤ δ * κ * (t : ℝ) := le_mul_of_one_le_right (by positivity) ht1
    have hpow : (2 ^ k : ℕ) = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hsaving : δ / ((2 ^ k : ℕ) : ℝ) = δ * κ / 2 := by
      unfold κ
      rw [hpow, Nat.cast_mul, Nat.cast_two]
      field_simp
    rw [hcast, hsaving]
    nlinarith only [hsum, hηt, hδt]
  calc
    _ ≤ A * (∫ α in (0 : ℝ)..1, ‖waringExpSum k N α‖ ^ K) := hmain
    _ ≤ A * (B * (N : ℝ) ^ (K - k) * (N : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hmoment hA
    _ = D ^ t * B * (N : ℝ) ^
        ((1 + η - δ * κ) * (t : ℝ) + ((K - k : ℕ) : ℝ) + η) := by
      unfold A
      rw [← Real.rpow_natCast (N : ℝ) (K - k), Real.rpow_add hN0, Real.rpow_add hN0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 he) (by positivity)

end TruthMines.Core.NumberTheory.Analytic
