module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Weighted
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Window
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Actual zero boxes and short ordinate windows

The finite zero set is defined by the genuine (pole-removed) entire L-function and the
usual critical-strip box. Its counts use the multiplicity of the ordinary L-function.
The integration identity counts every zero according to its multiplicity, without a
separation hypothesis on the imaginary parts.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Metric Set MeasureTheory
open scoped BigOperators Classical

/-- The actual nontrivial zeros in the closed ordinate window, with real part at least σ. -/
noncomputable def dirichletZeroBox {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (σ T : ℝ) : Finset ℂ :=
  (zerosInClosedDisc (poleFreeLFunction χ) 2 (T+3)).filter
    (fun z => 0 < z.re ∧ z.re < 1 ∧ σ ≤ z.re ∧ |z.im| ≤ T)

@[simp] theorem mem_dirichletZeroBox {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ T : ℝ} {z : ℂ} :
    z ∈ dirichletZeroBox χ σ T ↔
      0 < z.re ∧ z.re < 1 ∧ σ ≤ z.re ∧ |z.im| ≤ T ∧ LFunction χ z = 0 := by
  have hc : poleFreeLFunction χ 2 ≠ 0 := poleFreeLFunction_ne_zero_of_one_le_re χ (by norm_num)
  rw [dirichletZeroBox,Finset.mem_filter,mem_zerosInClosedDisc (differentiable_poleFreeLFunction χ) hc]
  constructor
  · rintro ⟨⟨_,hz⟩,h0,h1,hσ,ht⟩
    exact ⟨h0,h1,hσ,ht,(poleFree_eq_zero_iff_strip χ h1).mp hz⟩
  · rintro ⟨h0,h1,hσ,ht,hz⟩
    refine ⟨⟨?_,(poleFree_eq_zero_iff_strip χ h1).mpr hz⟩,h0,h1,hσ,ht⟩
    rw [mem_closedBall_iff_norm]
    have h := Complex.norm_le_abs_re_add_abs_im (z-2)
    simp only [sub_re,sub_im] at h
    norm_num at h
    rw [abs_of_nonpos (by linarith : z.re-2 ≤ 0)] at h
    linarith

/-- Classical N(σ,T,χ), with each zero counted with its analytic multiplicity.
The zero-modulus branch is outside the positive-conductor family and is set to zero. -/
noncomputable def dirichletZeroBoxCount {N : ℕ} (χ : DirichletCharacter ℂ N) (σ T : ℝ) : ℝ :=
  if hN : N=0 then 0 else
    letI : NeZero N := ⟨hN⟩
    ∑ z ∈ dirichletZeroBox χ σ T, (dirichletNontrivialZeroOrder χ z:ℝ)

theorem dirichletZeroBoxCount_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (σ T : ℝ) :
    dirichletZeroBoxCount χ σ T =
      ∑ z ∈ dirichletZeroBox χ σ T, (analyticOrderNatAt (poleFreeLFunction χ) z:ℝ) := by
  simp only [dirichletZeroBoxCount,NeZero.ne N,dite_false]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨h0,h1,_,_,_⟩ := (mem_dirichletZeroBox χ).mp hz
  rw [dirichletNontrivialZeroOrder_eq_poleFree χ h0 h1]

/-- Classical family zero count over primitive characters of conductor at most Q. -/
noncomputable def dirichletFamilyZeroCount (Q : ℕ) (σ T : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    dirichletZeroBoxCount χ σ T

/-- A polynomial coarse bound suffices away from the narrow strip where zero detection is
needed. The proof uses the adopted Davenport weighted sum rather than a new count. -/
theorem dirichlet_family_zero_count_coarse :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (σ T : ℝ), 1 ≤ Q → 1 ≤ T →
      dirichletFamilyZeroCount Q σ T ≤ C*((Q:ℝ)*(T+3))^5 := by
  obtain ⟨C,hC,hweighted⟩ := davenport_weighted_zero_estimate
  refine ⟨C,hC,?_⟩
  intro Q σ T hQ hT
  let R := (Q:ℝ)*(T+3)
  have hQR : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hR : 1 ≤ R := by dsimp [R]; nlinarith
  have hTr : T+3 ≤ R := by dsimp [R]; nlinarith
  have hQr : (Q:ℝ) ≤ R := by dsimp [R]; nlinarith
  have hT2 : 1+T^2 ≤ R^2 := by nlinarith
  have hcount (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
      dirichletZeroBoxCount χ σ T ≤ C*R^3 := by
    let : NeZero q := ⟨(Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1).ne'⟩
    have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
    have hqQ : (q:ℝ)≤Q := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    obtain ⟨hsum,hb⟩ := hweighted hχ 0
    simp only [sub_zero,abs_zero,zero_add] at hsum hb
    have hlog0 : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by
      have : (1:ℝ)≤q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      linarith)
    have hlog : Real.log (2*(q:ℝ)) ≤ R := by
      apply Real.log_le_sub_one_of_pos (by positivity) |>.trans
      dsimp [R]
      nlinarith
    simp only [dirichletZeroBoxCount,NeZero.ne q,dite_false]
    calc
      _ ≤ ∑ z ∈ dirichletZeroBox χ σ T,
          (1+T^2)*((dirichletNontrivialZeroOrder χ z:ℝ)/(1+z.im^2)) := by
        apply Finset.sum_le_sum
        intro z hz
        have ht := ((mem_dirichletZeroBox χ).mp hz).2.2.2.1
        have hz2 : z.im^2 ≤ T^2 := by nlinarith [abs_le.mp ht]
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (by positivity : 0 < 1+z.im^2)).mpr
        rw [mul_comm (1+T^2)]
        gcongr
      _ = _ * ∑ z ∈ dirichletZeroBox χ σ T,
          ((dirichletNontrivialZeroOrder χ z:ℝ)/(1+z.im^2)) := (Finset.mul_sum ..).symm
      _ ≤ (1+T^2)*(C*Real.log (2*(q:ℝ))) := by
        refine mul_le_mul_of_nonneg_left ((hsum.sum_le_tsum _ (fun _ _ => by positivity)).trans ?_) (by positivity)
        simpa [mul_comm (2:ℝ)] using hb
      _ ≤ C*R^3 := by
        calc _ ≤ R^2*(C*R) := by gcongr
          _ = _ := by ring
  have hchars (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, dirichletZeroBoxCount χ σ T) ≤ Q*(C*R^3) := by
    let : NeZero q := ⟨(Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1).ne'⟩
    have hcard : Fintype.card (DirichletCharacter ℂ q) ≤ Q := by
      rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le _).trans (Finset.mem_Icc.mp hq).2
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, C*R^3 :=
        Finset.sum_le_sum fun χ hχ => hcount q hq χ (Finset.mem_filter.mp hχ).2
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simpa using hcard)
  calc
    dirichletFamilyZeroCount Q σ T ≤ ∑ q ∈ Finset.Icc 1 Q, (Q:ℝ)*(C*R^3) :=
      Finset.sum_le_sum fun q hq => hchars q hq
    _ = (Q:ℝ)^2*(C*R^3) := by simp [Nat.card_Icc]; ring
    _ ≤ _ := by
      calc _ ≤ R^2 * (C*R^3) := by gcongr
        _ = _ := by ring

/-- Multiplicity-weighted number of zeros in a short window centered at t. -/
noncomputable def dirichletShortZeroCount {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (σ T η t : ℝ) : ℝ :=
  ∑ z ∈ dirichletZeroBox χ σ T with |z.im-t|≤η,
    (analyticOrderNatAt (poleFreeLFunction χ) z:ℝ)

theorem dirichletShortZeroCount_nonneg {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (σ T η t : ℝ) :
    0 ≤ dirichletShortZeroCount χ σ T η t := Finset.sum_nonneg fun _ _ => by positivity

private theorem shortCount_indicator {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (σ T η : ℝ) :
    dirichletShortZeroCount χ σ T η = fun t =>
      ∑ z ∈ dirichletZeroBox χ σ T,
        (Icc (z.im-η) (z.im+η)).indicator
          (fun _ => (analyticOrderNatAt (poleFreeLFunction χ) z:ℝ)) t := by
  funext t
  rw [dirichletShortZeroCount,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  have he : |z.im-t|≤η ↔ t ∈ Icc (z.im-η) (z.im+η) := by
    rw [abs_le,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases h : |z.im-t|≤η
  · simp [h,he.mp h]
  · have hnot : t ∉ Icc (z.im-η) (z.im+η) := fun hm => h (he.mpr hm)
    simp [h,Set.indicator_of_notMem hnot]

theorem dirichletShortZeroCount_integrable {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (σ T η : ℝ) :
    Integrable (dirichletShortZeroCount χ σ T η) volume := by
  rw [shortCount_indicator]
  apply integrable_finsetSum
  intro z _
  apply IntegrableOn.integrable_indicator
    (integrableOn_const (by simp : volume (Icc (z.im-η) (z.im+η)) ≠ ⊤)) measurableSet_Icc

/-- Integrating short windows over the enlarged height interval counts each zero with
the exact same factor 2η, including zeros at either endpoint of the original box. -/
theorem dirichletShortZeroCount_integral {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (σ T η : ℝ) (hη : 0 < η) :
    (∫ t in Icc (-T-η) (T+η), dirichletShortZeroCount χ σ T η t) =
      2*η*dirichletZeroBoxCount χ σ T := by
  rw [shortCount_indicator,dirichletZeroBoxCount_eq]
  change (∫ t in Icc (-T-η) (T+η), ∑ z ∈ dirichletZeroBox χ σ T,
    (Icc (z.im-η) (z.im+η)).indicator
      (fun _ => (analyticOrderNatAt (poleFreeLFunction χ) z:ℝ)) t) = _
  rw [integral_finsetSum (dirichletZeroBox χ σ T) (fun z _ => by
    exact (IntegrableOn.integrable_indicator (integrableOn_const
      (by simp : volume (Icc (z.im-η) (z.im+η)) ≠ ⊤)) measurableSet_Icc).integrableOn
       (s := Icc (-T-η) (T+η)))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have ht := abs_le.mp ((mem_dirichletZeroBox χ).mp hz).2.2.2.1
  have hsub : Icc (z.im-η) (z.im+η) ⊆ Icc (-T-η) (T+η) :=
    Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
  rw [setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr hsub,integral_const]
  rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤z.im+η-(z.im-η))]
  simp only [smul_eq_mul]
  ring

end TruthMines.Core.NumberTheory.Analytic
