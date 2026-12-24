module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LocalCount
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Davenport's weighted zero estimate

The ordinate partition is indexed by integers. Each unit interval is bounded by the local
multiplicity theorem; the tails of the Poisson weight are uniformly summable even after the
logarithmic shift in height. No ordering or prior global enumeration of the zeros is assumed.

Reference: H. Davenport, *Multiplicative Number Theory*, second edition, §16, (3).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Set

private noncomputable def windowTail (k : ℤ) : ℝ :=
  1 / (|(k : ℝ)| + 1) ^ (3 / 2 : ℝ)

private theorem windowTail_summable : Summable windowTail := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  have hab (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
  have hab2 (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  constructor <;> simpa [windowTail, hab, hab2] using h

private theorem windowTail_nonneg (k : ℤ) : 0 ≤ windowTail k := by unfold windowTail; positivity

/-- Explicit logarithmic scale of the local Jensen bound. -/
noncomputable def dirichletWindowLog (N : ℕ) (t : ℝ) : ℝ :=
  Real.log (48 * N * (|t| + 5)^2)

theorem dirichletWindowLog_one_le (N : ℕ) [NeZero N] (t : ℝ) : 1 ≤ dirichletWindowLog N t := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have h : (3 : ℝ) ≤ 48 * N * (|t| + 5)^2 := by
    calc (3 : ℝ) ≤ 48 * 1 * 5 ^ 2 := by norm_num
      _ ≤ _ := by gcongr; linarith [abs_nonneg t]
  apply (Real.le_log_iff_exp_le (by linarith : 0 < 48 * (N : ℝ) * (|t|+5)^2)).2
  exact Real.exp_one_lt_three.le.trans h

private theorem dirichletWindowLog_shift (N : ℕ) [NeZero N] (t : ℝ) (k : ℤ) :
    dirichletWindowLog N (t+k) ≤ 5 * dirichletWindowLog N t * (|(k : ℝ)|+1)^(1/2 : ℝ) := by
  let x : ℝ := |(k : ℝ)|+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [abs_nonneg (k : ℝ)]
  have hxp : 0 < x := by linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht : 0 < |t|+5 := by linarith [abs_nonneg t]
  have hshift : |t+k|+5 ≤ (|t|+5)*x := by
    dsimp [x]; nlinarith [abs_add_le t (k : ℝ), abs_nonneg (k : ℝ), mul_nonneg (abs_nonneg t) (abs_nonneg (k : ℝ))]
  have hl : dirichletWindowLog N (t+k) ≤ dirichletWindowLog N t + 2*Real.log x := by
    unfold dirichletWindowLog
    calc Real.log (48 * N * (|t+k|+5)^2) ≤ Real.log (48 * N * ((|t|+5)*x)^2) := by
          apply Real.log_le_log (by positivity); gcongr
      _ = _ := by
        rw [mul_pow, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  have hs : 1 ≤ x^(1/2 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog := Real.log_le_rpow_div hxp.le (by norm_num : (0 : ℝ) < 1/2)
  have hW := dirichletWindowLog_one_le N t
  change _ ≤ 5 * dirichletWindowLog N t * x^(1/2 : ℝ)
  nlinarith [mul_nonneg (sub_nonneg.mpr hW) (show 0 ≤ x^(1/2:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ dirichletWindowLog N t by linarith)]

private theorem zeroWeight_bin {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) (t : ℝ) (k : ℤ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (k : ℝ) ≤ z.im-t ∧ z.im-t < k+1) :
    (∑ z ∈ S, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ) / (1 + (z.im-t)^2)) ≤
      (80 / Real.log (30/29) * dirichletWindowLog N t) * windowTail k := by
  let x : ℝ := |(k : ℝ)|+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hd : 0 < Real.log (30/29 : ℝ) := Real.log_pos (by norm_num)
  have hl := dirichlet_local_zero_count_explicit hχ (t+k) S (fun z hz => by
    obtain ⟨hr,hr',hlo,hhi⟩ := hS z hz
    exact ⟨hr,hr', abs_le.mpr ⟨by linarith, by linarith⟩⟩)
  change _ ≤ 2 * (dirichletWindowLog N (t+k) / _) at hl
  have hweight (z) (hz : z ∈ S) : x^2 ≤ 8*(1+(z.im-t)^2) := by
    obtain ⟨_,_,hlo,hhi⟩ := hS z hz
    have hka : |(k : ℝ)| ≤ |z.im-t|+1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le (z.im-t)], by linarith [le_abs_self (z.im-t)]⟩
    have hx2 : x ≤ |z.im-t|+2 := by dsimp [x]; linarith
    calc x^2 ≤ (|z.im-t|+2)^2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (|z.im-t|-1), sq_abs (z.im-t)]
  have hp : x^(1/2:ℝ) * x^(3/2:ℝ) = x^2 := by
    rw [← Real.rpow_add hx, show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_two]
  calc
    _ ≤ ∑ z ∈ S, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ) * (8 / x^2) := by
      apply Finset.sum_le_sum; intro z hz
      rw [div_eq_mul_inv]
      gcongr
      rw [← one_div]; exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith [hweight z hz])
    _ = (∑ z ∈ S, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ)) * (8/x^2) := (Finset.sum_mul ..).symm
    _ ≤ (2 * ((5 * dirichletWindowLog N t * x^(1/2:ℝ)) / Real.log (30/29))) * (8/x^2) := by
        gcongr; exact hl.trans (by gcongr; exact dirichletWindowLog_shift N t k)
    _ = _ := by
      change _ = _ * (1 / x^(3/2:ℝ))
      field_simp [hd.ne', (ne_of_gt hx), (Real.rpow_pos_of_pos hx (3/2:ℝ)).ne']
      linear_combination 80 * dirichletWindowLog N t * hp

private theorem finite_zeroWeight_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) (t : ℝ) (S : Finset ℂ) (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1) :
    (∑ z ∈ S, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ) / (1 + (z.im-t)^2)) ≤
      (80 / Real.log (30/29) * dirichletWindowLog N t) * ∑' k, windowTail k := by
  classical
  let bin (z : ℂ) : ℤ := ⌊z.im-t⌋
  have hbin : ∀ z ∈ S, bin z ∈ S.image bin := fun _ => Finset.mem_image_of_mem bin
  rw [← Finset.sum_fiberwise_of_maps_to hbin]
  calc _ ≤ ∑ k ∈ S.image bin, (80 / Real.log (30/29) * dirichletWindowLog N t) * windowTail k := by
          apply Finset.sum_le_sum; intro k _
          apply zeroWeight_bin hχ
          intro z hz
          obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
          have h0 := Int.floor_le (z.im-t)
          have h1 := Int.lt_floor_add_one (z.im-t)
          change ⌊z.im-t⌋ = k at he
          rw [he] at h0 h1
          exact ⟨(hS z hz).1,(hS z hz).2,h0,h1⟩
    _ = _ * ∑ k ∈ S.image bin, windowTail k := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hw := dirichletWindowLog_one_le N t
      have hd : 0 ≤ Real.log (30/29 : ℝ) := Real.log_nonneg (by norm_num)
      gcongr; exact windowTail_summable.sum_le_tsum _ (fun k _ => windowTail_nonneg k)


/-- The multiplicity of an actual nontrivial zero of the ordinary Dirichlet L-function.
The ordinate is not constrained here: the weighted full sum ranges over the whole strip. -/
noncomputable def dirichletNontrivialZeroOrder {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (z : ℂ) : ℕ := by
  classical
  exact if 0 < z.re ∧ z.re < 1 then analyticOrderNatAt (LFunction χ) z else 0

/-- Removing the principal pole does not alter any interior-strip zero multiplicity. -/
theorem dirichletNontrivialZeroOrder_eq_poleFree {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    dirichletNontrivialZeroOrder χ z = analyticOrderNatAt (poleFreeLFunction χ) z := by
  classical
  simp only [dirichletNontrivialZeroOrder, ite_eq_left (And.intro h0 h1)]
  by_cases hχ : χ = 1
  · subst χ
    have hzne : z ≠ 1 := by rintro rfl; simp at h1
    have hU : IsOpen ({1}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hmem : z ∈ ({1}ᶜ : Set ℂ) := hzne
    have hL : AnalyticAt ℂ (LFunction (1 : DirichletCharacter ℂ N)) z := by
      apply DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ)) _ (hU.mem_nhds hmem)
      intro w hw; exact (differentiableAt_LFunction _ w (.inl hw)).differentiableWithinAt
    have he : poleFreeLFunction (1 : DirichletCharacter ℂ N) =ᶠ[nhds z]
        (fun w : ℂ => w-1) * LFunction (1 : DirichletCharacter ℂ N) := by
      filter_upwards [hU.mem_nhds hmem] with w hw
      simp [poleFreeLFunction,LFunctionTrivChar₁,Function.update_of_ne (show w ≠ 1 from hw),LFunctionTrivChar]
    have ha : AnalyticAt ℂ (fun w : ℂ => w-1) z := by fun_prop
    rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul ha hL,
      ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hzne),zero_add]
  · simp [poleFreeLFunction,hχ]

theorem dirichletWindowLog_le_log {N : ℕ} [NeZero N] (t : ℝ) :
    dirichletWindowLog N t ≤ 12 * Real.log ((N : ℝ) * (|t|+2)) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  let Y : ℝ := N * (|t|+2)
  have hY : 2 ≤ Y := by
    calc (2 : ℝ) = 1 * 2 := by norm_num
      _ ≤ (N : ℝ)*(|t|+2) := by gcongr; linarith [abs_nonneg t]
  have hYN : (N : ℝ) ≤ Y := by dsimp [Y]; nlinarith [mul_nonneg (le_trans zero_le_one hN) (abs_nonneg t)]
  have hYt : |t|+2 ≤ Y := le_mul_of_one_le_left (by positivity) hN
  have hT : |t|+5 ≤ 3*Y := by linarith
  have hY9 : 432 ≤ Y^9 := by
    calc (432 : ℝ) ≤ 2 ^ 9 := by norm_num
      _ ≤ _ := by gcongr
  have hbase : 48 * (N : ℝ) * (|t|+5)^2 ≤ Y^12 := by
    calc _ ≤ 48 * Y * (3*Y)^2 := by gcongr
      _ = 432 * Y^3 := by ring
      _ ≤ Y^9 * Y^3 := by gcongr
      _ = _ := by ring
  exact (Real.log_le_log (by positivity) hbase).trans_eq (by rw [Real.log_pow]; norm_num [Y])

/-- **Davenport's weighted local zero estimate** (§16, (3)). All primitive Dirichlet characters,
including the Riemann zeta case, and every real height. Both absolute summability over the actual
zeros and the bound are asserted, so an undefined divergent sum cannot satisfy the statement. -/
theorem davenport_weighted_zero_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N},
      IsPrimitive χ → ∀ t : ℝ,
      Summable (fun z : ℂ => (dirichletNontrivialZeroOrder χ z : ℝ) / (1 + (z.im-t)^2)) ∧
      (∑' z : ℂ, (dirichletNontrivialZeroOrder χ z : ℝ) / (1 + (z.im-t)^2)) ≤
        C * Real.log ((N : ℝ) * (|t|+2)) := by
  classical
  have hd : 0 < Real.log (30/29 : ℝ) := Real.log_pos (by norm_num)
  have hsum : 0 ≤ ∑' k, windowTail k := tsum_nonneg windowTail_nonneg
  refine ⟨12 * (80 / Real.log (30/29)) * (1 + ∑' k, windowTail k), by positivity, ?_⟩
  intro N _ χ hχ t
  let f (z : ℂ) := (dirichletNontrivialZeroOrder χ z : ℝ) / (1 + (z.im-t)^2)
  have hf : 0 ≤ f := fun z => by dsimp [f]; positivity
  have hfinite (S : Finset ℂ) : ∑ z ∈ S, f z ≤
      (80 / Real.log (30/29) * dirichletWindowLog N t) * ∑' k, windowTail k := by
    let T := S.filter fun z => 0 < z.re ∧ z.re < 1
    have h1 : (∑ z ∈ S, f z) = ∑ z ∈ T, f z := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hz'; have hnot : ¬ (0 < z.re ∧ z.re < 1) := fun h => hz' (Finset.mem_filter.mpr ⟨hz,h⟩)
      simp [f,dirichletNontrivialZeroOrder,hnot]
    rw [h1]
    calc _ = ∑ z ∈ T, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ) / (1+(z.im-t)^2) := by
                apply Finset.sum_congr rfl; intro z hz
                obtain ⟨h0,h1'⟩ := (Finset.mem_filter.mp hz).2
                dsimp [f]; rw [dirichletNontrivialZeroOrder_eq_poleFree χ h0 h1']
      _ ≤ _ := finite_zeroWeight_bound hχ t T (fun z hz => (Finset.mem_filter.mp hz).2)
  refine ⟨summable_of_sum_le hf hfinite, (Real.tsum_le_of_sum_le hf hfinite).trans ?_⟩
  have hL : 0 ≤ Real.log ((N : ℝ) * (|t|+2)) := by
    apply Real.log_nonneg
    apply one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos N) (by linarith [abs_nonneg t])
  calc _ ≤ (80 / Real.log (30/29) * (12 * Real.log ((N : ℝ) * (|t|+2)))) * (1 + ∑' k, windowTail k) := by
          gcongr
          · exact dirichletWindowLog_le_log t
          · linarith
    _ = _ := by ring

end TruthMines.Core.NumberTheory.Analytic
