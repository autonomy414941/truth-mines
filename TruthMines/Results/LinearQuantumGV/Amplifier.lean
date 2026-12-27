module
public import TruthMines.Results.LinearQuantumGV.SamplingCoverage
public import TruthMines.Results.LinearQuantumGV.UniformEvents

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

/-- Failure bound for a genuine sparse linear readout, even translated
by an arbitrary fixed binary word. The coefficient randomness is independent
of the balanced sample positions. -/
theorem sparse_shift_weight_le {d m t : ℕ} (S : SamplingShape d m) (hd : 0<d)
    (z : Word d) (η : ℝ) (hη : 0<η) (hη1 : η≤1)
    (hz : η*d≤(hammingNorm z:ℝ)) (ht : (1-η/2)^t≤(1/2:ℝ)^64)
    (v : Word m) (b : ℝ) :
    fraction (fun p : SamplePerms S t × SampleCoeffs t m =>
      (hammingNorm (v+(randomSparse S p.1 p.2).matrix.mulVec z):ℝ)≤b) ≤
      (1/2:ℝ)^(7*m)+(2:ℝ)^b*(3/4:ℝ)^((7:ℝ)*m/8) := by
  classical
  let Bad : SamplePerms S t → Prop := fun p => (m+7)/8 ≤ ((coveredRows S p z)ᶜ).card
  let E : SamplePerms S t × SampleCoeffs t m → Prop := fun a =>
    (hammingNorm (v+(randomSparse S a.1 a.2).matrix.mulVec z):ℝ)≤b
  let bound : ℝ := (2:ℝ)^b*(3/4:ℝ)^((7:ℝ)*m/8)
  have hcond (p : SamplePerms S t) (hp : ¬Bad p) :
      fraction (fun w : SampleCoeffs t m => E (p,w))≤bound := by
    let C := coveredRows S p z
    let f := coveredOutput S p z
    let vr : C → Bit := fun i => v i.1
    have hsurj : Function.Surjective f := coveredOutput_surjective S p z
    have he : ∀ w : SampleCoeffs t m, E (p,w) →
        (hammingNorm (vr+f w):ℝ)≤b := by
      intro w hw
      apply le_trans _ hw
      have hr := weight_restrict_le C (v+(randomSparse S p w).matrix.mulVec z)
      have he : (fun i : C => (v+(randomSparse S p w).matrix.mulVec z) i.1)=vr+f w := by
        funext i
        simp only [Pi.add_apply]
        rw [coveredOutput_apply]
      rw [he] at hr
      exact_mod_cast hr
    calc
      _ ≤ fraction (fun w : SampleCoeffs t m => (hammingNorm (vr+f w):ℝ)≤b) := fraction_mono he
      _ = fraction (fun w : C→Bit => (hammingNorm w:ℝ)≤b) :=
        fraction_addHom_shift_event (A:=SampleCoeffs t m) (B:=C→Bit) f.toAddMonoidHom hsurj vr
          (fun w => (hammingNorm w:ℝ)≤b)
      _ ≤ (2:ℝ)^b*(3/4:ℝ)^Fintype.card C := fraction_binary_weight_le b
      _ ≤ bound := by
        rw [← Real.rpow_natCast]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        simpa [C,Fintype.card_coe] using covered_card_lower S p z hp
  change fraction E ≤ _
  rw [fraction_prod_fiber]
  have hc : 0<(Fintype.card (SamplePerms S t):ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (∑ p : SamplePerms S t, (((if Bad p then 1 else 0):ℝ)+bound)) /
        Fintype.card (SamplePerms S t) := by
      apply div_le_div_of_nonneg_right _ hc.le
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : Bad p
      · rw [if_pos hp]
        linarith [fraction_le_one (fun w : SampleCoeffs t m => E (p,w)),
          show 0≤bound by positivity]
      · simpa [hp] using hcond p hp
    _ = fraction Bad+bound := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        add_div,mul_div_cancel_left₀ _ hc.ne',fraction_eq_filter]
      rw [Finset.sum_boole]
    _ ≤ _ := add_le_add_left (uncovered_fraction S hd z η hη hη1 hz ht) _

/-- A fixed number of samples suffices, uniformly in all dimensions. -/
theorem sample_count_exists (η : ℝ) (hη : 0<η) (hη1 : η≤1) :
    ∃ t : ℕ, (1-η/2)^t≤(1/2:ℝ)^64 := by
  have h0 : 0≤1-η/2 := by linarith
  have h1 : 1-η/2<1 := by linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0<(1/2:ℝ)^64 by positivity) h1
  exact ⟨n,hn.le⟩

theorem shift_weight_rate (m : ℕ) (hm : 64≤m) :
    (1/2:ℝ)^(7*m)+(2:ℝ)^((m:ℝ)/16)*(3/4:ℝ)^((7:ℝ)*m/8) ≤
      (1/2:ℝ)^((m:ℝ)/4) := by
  have hm' : (64:ℝ)≤m := by exact_mod_cast hm
  have hr : (2:ℝ)^((m:ℝ)/16)*(3/4:ℝ)^((7:ℝ)*m/8) ≤
      (1/2:ℝ)^((9:ℝ)*m/32) := by
    have hp : (2:ℝ)^2*(3/4:ℝ)^28≤(1/2:ℝ)^9 := by norm_num
    have hh := Real.rpow_le_rpow (by positivity :
      0≤(2:ℝ)^2*(3/4:ℝ)^28) hp (show 0≤(m:ℝ)/32 by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)] at hh
    convert hh using 2 <;> ring
  have ha : (1/2:ℝ)^((9:ℝ)*m/32) ≤ (1/2:ℝ)^((m:ℝ)/4)*(1/2:ℝ) := by
    nth_rw 3 [← Real.rpow_one (1/2:ℝ)]
    rw [← Real.rpow_add (by norm_num : 0<(1/2:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have hb : (1/2:ℝ)^(7*m) ≤ (1/2:ℝ)^((m:ℝ)/4)*(1/2:ℝ) := by
    rw [← Real.rpow_natCast]
    nth_rw 3 [← Real.rpow_one (1/2:ℝ)]
    rw [← Real.rpow_add (by norm_num : 0<(1/2:ℝ))]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  linarith

theorem shift_balance_rate (m : ℕ) (hm : 240≤m) :
    (1/2:ℝ)^(7*m)+(2:ℝ)^((m:ℝ)/3)*(3/4:ℝ)^((7:ℝ)*m/8) ≤
      (1/2:ℝ)^((m:ℝ)/120) := by
  have hm' : (240:ℝ)≤m := by exact_mod_cast hm
  have hr : (2:ℝ)^((m:ℝ)/3)*(3/4:ℝ)^((7:ℝ)*m/8) ≤
      (1/2:ℝ)^((m:ℝ)/60) := by
    have hp : (2:ℝ)^40*(3/4:ℝ)^105≤(1/2:ℝ)^2 := by norm_num
    have hh := Real.rpow_le_rpow (by positivity :
      0≤(2:ℝ)^40*(3/4:ℝ)^105) hp (show 0≤(m:ℝ)/120 by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)] at hh
    convert hh using 2 <;> ring
  have ha : (1/2:ℝ)^((m:ℝ)/60) ≤ (1/2:ℝ)^((m:ℝ)/120)*(1/2:ℝ) := by
    nth_rw 3 [← Real.rpow_one (1/2:ℝ)]
    rw [← Real.rpow_add (by norm_num : 0<(1/2:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have hb : (1/2:ℝ)^(7*m) ≤ (1/2:ℝ)^((m:ℝ)/120)*(1/2:ℝ) := by
    rw [← Real.rpow_natCast]
    nth_rw 3 [← Real.rpow_one (1/2:ℝ)]
    rw [← Real.rpow_add (by norm_num : 0<(1/2:ℝ))]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  linarith

end TruthMines.Results.LinearQuantumGV
