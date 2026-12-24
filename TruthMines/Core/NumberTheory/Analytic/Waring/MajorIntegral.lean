module

public import TruthMines.Core.NumberTheory.Analytic.Waring.SingularIntegral
public import TruthMines.Core.NumberTheory.Analytic.Waring.SingularSeries
public import TruthMines.Core.NumberTheory.Analytic.Waring.MinorIntegral
public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.MajorArcs

/-!
# Waring major-arc evaluation

All reduced fractions in one period are accounted for by the shared
disjoint-arc theorem. The local power-sum approximation gives a uniform
total error of order N^(s-1-k) P^5.
-/

@[expose] public section

open Finset MeasureTheory Complex
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

private theorem periodic_waringExpSum_pow (k N n s : ℕ) :
    Function.Periodic (fun α ↦ waringExpSum k N α ^ s * (𝐞 (-(α * n)) : ℂ)) 1 := by
  intro α
  have h1 : (𝐞 (-((α + 1) * n)) : ℂ) = 𝐞 (-(α * n)) := by
    rw [← fourierChar_add_intCast (-(α * n)) (-(n : ℤ))]
    congr 2
    push_cast
    ring
  have h2 : waringExpSum k N (α + 1) = waringExpSum k N α := by
    rw [waringExpSum_Ioc_eq, waringExpSum_Ioc_eq]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← fourierChar_add_intCast (α * (m : ℝ)^k) ((m : ℤ)^k)]
    congr 3
    push_cast
    ring
  simp only [h1, h2]

/-- Exact major-arc factorization, with the full summed error and
no distribution or local counting assumptions. -/
theorem waring_major_arc_integral (k j n : ℕ) (hk : 0 < k) {N : ℕ} (hN : 0 < N)
    {P : ℝ} (hP : 1 ≤ P) (hPN : 2 * P^3 < (N : ℝ)^k) :
    ‖(∫ α in Set.Ioc 0 1 ∩ majorArcs (N^k) P,
        waringExpSum k N α ^ (j+1) * (𝐞 (-(α*n)) : ℂ)) -
      (∑ q ∈ Ioc 0 ⌊P⌋₊, waringCoefficient k (j+1) n q) *
        ∫ β in (-(P/(N : ℝ)^k))..(P/(N : ℝ)^k),
          waringIntegral k N β ^ (j+1) * (𝐞 (-(β*n)) : ℂ)‖ ≤
    48 * (j+1 : ℝ) * (N : ℝ)^j * P^5 / (N : ℝ)^k := by
  have hP0 : 0 < P := by linarith
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hδ : 0 < P/(N : ℝ)^k := by positivity
  have hcS := continuous_waringExpSum k N
  have hcT := continuous_waringIntegral hk hNr.le
  have hfour (x : ℝ) : Continuous (fun β ↦ (𝐞 (-((x+β)*n)) : ℂ)) := by
    exact Real.differentiable_fourierChar.continuous.comp
      (((continuous_const.add continuous_id).mul continuous_const).neg)
  have hf : Continuous (fun α ↦ waringExpSum k N α ^ (j+1) * (𝐞 (-(α*n)) : ℂ)) :=
    (hcS.pow _).mul (Real.differentiable_fourierChar.continuous.comp
      ((continuous_id.mul continuous_const).neg))
  rw [integral_majorArcs_eq_sum hf (periodic_waringExpSum_pow k N n (j+1))
    (pow_pos hN _) hP (by exact_mod_cast hPN), Nat.cast_pow]
  let J := ∫ β in (-(P/(N : ℝ)^k))..(P/(N : ℝ)^k),
    waringIntegral k N β ^ (j+1) * (𝐞 (-(β*n)) : ℂ)
  have hmain : (∑ q ∈ Ioc 0 ⌊P⌋₊, waringCoefficient k (j+1) n q) * J =
      ∑ q ∈ Ioc 0 ⌊P⌋₊, ∑ a ∈ range q with a.Coprime q,
        ∫ β in (-(P/(N : ℝ)^k))..(P/(N : ℝ)^k),
          (waringCompleteSum k q a / (q : ℂ) * waringIntegral k N β) ^ (j+1) *
            (𝐞 (-((a / q + β)*n)) : ℂ) := by
    rw [sum_mul]
    refine sum_congr rfl fun q _ ↦ ?_
    unfold waringCoefficient
    rw [sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    dsimp [J]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro β _
    dsimp only
    have he : (𝐞 (-((a / q + β)*n)) : ℂ) = 𝐞 (-(a : ℝ)*n/q) * 𝐞 (-(β*n)) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      congr 3
      ring
    rw [he, mul_pow]
    ring
  change ‖_ - (∑ q ∈ Ioc 0 ⌊P⌋₊, waringCoefficient k (j+1) n q) * J‖ ≤ _
  rw [hmain, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  let E := 48 * (j+1 : ℝ) * (N : ℝ)^j * P^3 / (N : ℝ)^k
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have harc : ∀ i ∈ reducedFractions ⌊P⌋₊,
      ‖(∫ β in (-(P/(N : ℝ)^k))..(P/(N : ℝ)^k),
          waringExpSum k N (i.2 / i.1 + β) ^ (j+1) *
            (𝐞 (-((i.2 / i.1 + β)*n)) : ℂ)) -
        ∫ β in (-(P/(N : ℝ)^k))..(P/(N : ℝ)^k),
          (waringCompleteSum k i.1 i.2 / (i.1 : ℂ) * waringIntegral k N β) ^ (j+1) *
            (𝐞 (-((i.2 / i.1 + β)*n)) : ℂ)‖ ≤ E := by
    rintro ⟨q,a⟩ hi
    rw [mem_reducedFractions] at hi
    obtain ⟨⟨hq,hqP⟩,ha,hcop⟩ := hi
    dsimp only
    have hqP' := (Nat.le_floor_iff hP0.le).mp hqP
    have hcont1 : Continuous (fun β ↦ waringExpSum k N ((a:ℝ)/q+β) ^ (j+1) *
        (𝐞 (-(((a:ℝ)/q+β)*n)) : ℂ)) :=
      ((hcS.comp (continuous_const.add continuous_id)).pow _).mul (hfour _)
    have hcont2 : Continuous (fun β ↦
        (waringCompleteSum k q a / (q : ℂ) * waringIntegral k N β) ^ (j+1) *
          (𝐞 (-(((a:ℝ)/q+β)*n)) : ℂ)) :=
      ((continuous_const.mul hcT).pow _).mul (hfour _)
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable ..) (hcont2.intervalIntegrable ..)]
    have hbound : ∀ β ∈ Set.uIoc (-(P/(N : ℝ)^k)) (P/(N : ℝ)^k),
        ‖waringExpSum k N (a / q + β) ^ (j+1) * (𝐞 (-((a/q+β)*n)) : ℂ) -
          (waringCompleteSum k q a / (q : ℂ) * waringIntegral k N β) ^ (j+1) *
            (𝐞 (-((a/q+β)*n)) : ℂ)‖ ≤
          24 * (j+1 : ℝ) * (N : ℝ)^j * P^2 := by
      intro β hβ
      rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hβ
      have hβ' : |β| * (N : ℝ)^k ≤ P :=
        (le_div_iff₀ (by positivity)).mp (abs_le.mpr ⟨hβ.1.le,hβ.2⟩)
      have h1 := waring_major_arc_approx hk hq N (a : ℤ) β
      have h2 : 3 * (q : ℝ) * (1 + 2*Real.pi* |β| *(N : ℝ)^k) ≤ 24 * P^2 := by
        have hp : Real.pi ≤ 3.5 := by linarith [Real.pi_lt_d2]
        have he : 1 + 2*Real.pi* |β| *(N : ℝ)^k ≤ 8 * P := by
          calc
            _ = 1 + 2 * Real.pi * (|β| * (N : ℝ)^k) := by ring
            _ ≤ P + 2*3.5*P := by gcongr
            _ = _ := by ring
        calc
          _ ≤ 3*P*(8*P) := by gcongr
          _ = _ := by ring
      have h3 : ‖waringCompleteSum k q a / (q : ℂ) * waringIntegral k N β‖ ≤ N := by
        rw [norm_mul]
        exact (mul_le_mul (norm_complete_mean_le_one k hq (a : ℤ))
          (norm_waringIntegral_le k hNr.le β) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [← sub_mul, norm_mul, Circle.norm_coe, mul_one]
      refine (norm_pow_sub_pow_le (norm_polynomialPhaseSum_le _ _) h3 j).trans ?_
      calc
        _ ≤ (24*P^2) * ((j+1 : ℝ) * (N : ℝ)^j) := by
          gcongr
          exact (by simpa only [Int.cast_natCast] using h1 : ‖waringExpSum k N ((a : ℝ)/q+β) -
            waringCompleteSum k q a / (q : ℂ) * waringIntegral k N β‖ ≤ _) |>.trans h2
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq ?_
    rw [abs_of_pos (by linarith)]
    dsimp [E]
    ring
  let err : (Σ _ : ℕ, ℕ) → ℂ := fun i ↦
    (∫ β in (-(P/(N : ℝ)^k))..(P/(N : ℝ)^k),
      waringExpSum k N (i.2 / i.1 + β) ^ (j+1) *
        (𝐞 (-((i.2 / i.1 + β)*n)) : ℂ)) -
    ∫ β in (-(P/(N : ℝ)^k))..(P/(N : ℝ)^k),
      (waringCompleteSum k i.1 i.2 / (i.1 : ℂ) * waringIntegral k N β) ^ (j+1) *
        (𝐞 (-((i.2 / i.1 + β)*n)) : ℂ)
  change ‖∑ q ∈ Ioc 0 ⌊P⌋₊, ∑ a ∈ (range q).filter (fun a ↦ a.Coprime q), err ⟨q,a⟩‖ ≤ _
  rw [← sum_sigma]
  change ‖∑ i ∈ reducedFractions ⌊P⌋₊, err i‖ ≤ _
  have hcard : (#(reducedFractions ⌊P⌋₊) : ℝ) ≤ P^2 := by
    calc
      _ ≤ (⌊P⌋₊ : ℝ) * ⌊P⌋₊ := by exact_mod_cast card_reducedFractions_le ⌊P⌋₊
      _ ≤ P * P := by gcongr <;> exact Nat.floor_le hP0.le
      _ = _ := by ring
  calc
    _ ≤ #(reducedFractions ⌊P⌋₊) * E := by
      exact (norm_sum_le_of_le _ harc).trans_eq (by rw [sum_const,nsmul_eq_mul])
    _ ≤ P^2 * E := mul_le_mul_of_nonneg_right hcard hE
    _ = _ := by dsimp [E]; ring

end TruthMines.Core.NumberTheory.Analytic
