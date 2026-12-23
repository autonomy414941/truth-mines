import TruthMines.BoussinesqPlaneBlowup.CascadeCriterion
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Blowup from Schwartz data

`exists_schwartz_datum_of_cascade` turns a cascade of approximate solutions into a divergence-free
Schwartz datum without a regular solution on `[0, T]`. The class of data matters: smooth data in
`L²` with an unbounded gradient have no regular solution for a trivial reason.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology SchwartzMap ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

section Series

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A series of Schwartz functions that converges absolutely in every seminorm has a Schwartz
sum. -/
theorem exists_schwartz_tsum {d : ℕ → 𝓢(Plane, F)}
    (hd : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (d j)) :
    ∃ s : 𝓢(Plane, F), ∀ x, s x = ∑' j, d j x := by
  have hb : ∀ (n j : ℕ) (x : Plane),
      ‖iteratedFDeriv ℝ n (d j) x‖ ≤ SchwartzMap.seminorm ℝ 0 n (d j) :=
    fun n j x => (d j).norm_iteratedFDeriv_le_seminorm ℝ n x
  have hc : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d j) := fun j => (d j).smooth ⊤
  refine ⟨⟨fun x => ∑' j, d j x, contDiff_tsum (N := ⊤) hc
    (fun n _ => hd 0 n) (fun n j x _ => hb n j x),
    fun k n => ⟨∑' j, SchwartzMap.seminorm ℝ k n (d j), fun x => ?_⟩⟩, fun x => rfl⟩
  rw [iteratedFDeriv_tsum_apply (N := ⊤) hc (fun n _ => hd 0 n)
    (fun n j x _ => hb n j x) le_top x]
  have h1 : Summable fun j => ‖iteratedFDeriv ℝ n (d j) x‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb n j x) (hd 0 n)
  calc _ ≤ ‖x‖ ^ k * ∑' j, ‖iteratedFDeriv ℝ n (d j) x‖ := by
        gcongr; exact norm_tsum_le_tsum_norm h1
    _ = ∑' j, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (d j) x‖ := tsum_mul_left.symm
    _ ≤ _ := (h1.mul_left _).tsum_le_tsum (fun j => (d j).le_seminorm ℝ k n x) (hd k n)

theorem summable_apply {d : ℕ → 𝓢(Plane, F)}
    (hd : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (d j)) (x : Plane) :
    Summable fun j => d j x :=
  .of_norm_bounded (hd 0 0) fun j => (d j).norm_le_seminorm ℝ x

end Series

/-- A series of divergence-free fields has a divergence-free sum. -/
theorem divergence_tsum_eq_zero {d : ℕ → 𝓢(Plane, Plane)} {s : 𝓢(Plane, Plane)}
    (hd : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (d j))
    (hs : ∀ x, s x = ∑' j, d j x) (hdiv : ∀ j x, divergence (d j) x = 0) (x : Plane) :
    divergence s x = 0 := by
  have hb : ∀ (j : ℕ) (y : Plane), ‖fderiv ℝ (d j) y‖ ≤ SchwartzMap.seminorm ℝ 0 1 (d j) :=
    fun j y => by
      rw [← norm_iteratedFDeriv_one]; exact (d j).norm_iteratedFDeriv_le_seminorm ℝ 1 y
  have hf : fderiv ℝ s x = ∑' j, fderiv ℝ (d j) x := by
    rw [show (s : Plane → Plane) = fun y => ∑' j, d j y from funext hs]
    exact fderiv_tsum_apply (hd 0 1) (fun j => (d j).differentiable) hb (summable_apply hd x) x
  have h2 : Summable fun j => fderiv ℝ (d j) x := .of_norm_bounded (hd 0 1) fun j => hb j x
  let ℓ : Fin 2 → (Plane →L[ℝ] Plane) →L[ℝ] ℝ := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single i (1 : ℝ)))
  have h3 : (∑ i, ℓ i) (∑' j, fderiv ℝ (d j) x) = ∑' j, (∑ i, ℓ i) (fderiv ℝ (d j) x) :=
    (∑ i, ℓ i).map_tsum h2
  have h4 : ∀ A : Plane →L[ℝ] Plane,
      (∑ i, ℓ i) A = ∑ i : Fin 2, (A (EuclideanSpace.single i 1)) i := fun A => by
    simp [ℓ]
  have h5 : ∀ j, (∑ i, ℓ i) (fderiv ℝ (d j) x) = 0 := fun j => (h4 _).trans (hdiv j x)
  calc divergence s x = (∑ i, ℓ i) (∑' j, fderiv ℝ (d j) x) := by rw [h4, ← hf]; rfl
    _ = 0 := by rw [h3, tsum_congr h5, tsum_zero]

/-- A size of a datum that controls its `L²` norm. -/
noncomputable def dataSize (a : 𝓢(Plane, Plane)) (b : 𝓢(Plane, ℝ)) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 a + SchwartzMap.seminorm ℝ 2 0 a +
    (SchwartzMap.seminorm ℝ 0 0 b + SchwartzMap.seminorm ℝ 2 0 b)

theorem le_dataSize (a : 𝓢(Plane, Plane)) (b : 𝓢(Plane, ℝ)) (x : Plane) :
    (1 + ‖x‖ ^ 2) * (‖a x‖ + |b x|) ≤ dataSize a b := by
  have h1 := a.norm_le_seminorm ℝ x
  have h2 := a.norm_pow_mul_le_seminorm ℝ 2 x
  have h3 := b.norm_le_seminorm ℝ x
  have h4 := b.norm_pow_mul_le_seminorm ℝ 2 x
  rw [Real.norm_eq_abs] at h3 h4
  unfold dataSize
  linarith

theorem integrable_weight : Integrable fun x : Plane => ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Plane) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  have h0 : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by positivity
  simp only
  rw [show (-4 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h0, Real.rpow_natCast]

/-- The `L²` distance from the partial sums of the data to their limit. -/
theorem integral_tail_le {d : ℕ → 𝓢(Plane, Plane)} {η : ℕ → 𝓢(Plane, ℝ)}
    {u₀ : 𝓢(Plane, Plane)} {θ₀ : 𝓢(Plane, ℝ)}
    (hd : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (d j))
    (hη : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (η j))
    (hu₀ : ∀ x, u₀ x = ∑' j, d j x) (hθ₀ : ∀ x, θ₀ x = ∑' j, η j x) (m : ℕ) :
    ∫ x, (‖(∑ i ∈ Finset.range m, d i x) - u₀ x‖ ^ 2 +
        ((∑ i ∈ Finset.range m, η i x) - θ₀ x) ^ 2) ≤
      (∑' i, dataSize (d (i + m)) (η (i + m))) ^ 2 * ∫ x : Plane, ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  have hsum : Summable fun i => dataSize (d (i + m)) (η (i + m)) :=
    (summable_nat_add_iff (f := fun i => dataSize (d i) (η i)) m).mpr
      (((hd 0 0).add (hd 2 0)).add ((hη 0 0).add (hη 2 0)))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
    (integrable_weight.const_mul _) (Eventually.of_forall fun x => ?_)
  have hd' := (summable_nat_add_iff (f := fun i => d i x) m).mpr (summable_apply hd x)
  have hη' := (summable_nat_add_iff (f := fun i => η i x) m).mpr (summable_apply hη x)
  have hdn : Summable fun i => ‖d (i + m) x‖ :=
    (summable_nat_add_iff (f := fun i => ‖d i x‖) m).mpr
      (.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (d j).norm_le_seminorm ℝ x) (hd 0 0))
  have hηn : Summable fun i => ‖η (i + m) x‖ :=
    (summable_nat_add_iff (f := fun i => ‖η i x‖) m).mpr
      (.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (η j).norm_le_seminorm ℝ x) (hη 0 0))
  have e1 : (∑ i ∈ Finset.range m, d i x) - u₀ x = -∑' i, d (i + m) x := by
    rw [hu₀, ← (summable_apply hd x).sum_add_tsum_nat_add m]; abel
  have e2 : (∑ i ∈ Finset.range m, η i x) - θ₀ x = -∑' i, η (i + m) x := by
    rw [hθ₀, ← (summable_apply hη x).sum_add_tsum_nat_add m]; abel
  set a := ‖∑' i, d (i + m) x‖
  set b := ‖∑' i, η (i + m) x‖
  set s := ∑' i, dataSize (d (i + m)) (η (i + m))
  have hw : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have hab : (1 + ‖x‖ ^ 2) * (a + b) ≤ s := by
    calc _ ≤ (1 + ‖x‖ ^ 2) * ((∑' i, ‖d (i + m) x‖) + ∑' i, ‖η (i + m) x‖) := by
          gcongr
          exacts [norm_tsum_le_tsum_norm hdn, norm_tsum_le_tsum_norm hηn]
      _ = ∑' i, (1 + ‖x‖ ^ 2) * (‖d (i + m) x‖ + ‖η (i + m) x‖) := by
          rw [← hdn.tsum_add hηn, tsum_mul_left]
      _ ≤ s := ((hdn.add hηn).mul_left _).tsum_le_tsum
          (fun i => le_dataSize (d (i + m)) (η (i + m)) x) hsum
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h6 : ((1 + ‖x‖ ^ 2) * (a + b)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hab 2
  simp only
  rw [e1, e2, norm_neg, neg_sq, ← sq_abs (∑' i, η (i + m) x), ← Real.norm_eq_abs,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (a ^ 2 + b ^ 2) * (1 + ‖x‖ ^ 2) ^ 2 ≤ (a + b) ^ 2 * (1 + ‖x‖ ^ 2) ^ 2 := by
        gcongr; nlinarith [mul_nonneg ha hb]
    _ = ((1 + ‖x‖ ^ 2) * (a + b)) ^ 2 := by ring
    _ ≤ s ^ 2 := h6

/-- **Cascade criterion for Schwartz data.** Let `d j`, `η j` be the increments of the data from
one stage to the next, absolutely summable in every Schwartz seminorm, with `div (d j) = 0`. If
stage `j` is an approximate solution with data `∑ i ≤ j, d i`, `∑ i ≤ j, η i`, its density has
increments of slope `G j → ∞` over a ball of radius `r j` at a time `t j < T`, and the later
increments and the residual are small compared with `r j`, then some divergence-free Schwartz datum
has no regular solution on `[0, T]`. -/
theorem exists_schwartz_datum_of_cascade {T : ℝ}
    {d : ℕ → 𝓢(Plane, Plane)} {η : ℕ → 𝓢(Plane, ℝ)}
    (hd : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (d j))
    (hη : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (η j))
    (hdiv : ∀ j x, divergence (d j) x = 0)
    {U f : ℕ → ℝ → Plane → Plane} {Θ P g : ℕ → ℝ → Plane → ℝ} {S t : ℕ → ℝ} {x e : ℕ → Plane}
    {r G ρ : ℕ → ℝ} (hsol : ∀ j, IsApproximateSolution (S j) (U j) (Θ j) (P j) (f j) (g j))
    (hU : ∀ j y, U j 0 y = ∑ i ∈ Finset.range (j + 1), d i y)
    (hΘ : ∀ j y, Θ j 0 y = ∑ i ∈ Finset.range (j + 1), η i y)
    (hρ : ∀ j, 0 ≤ ρ j)
    (hres : ∀ j, ∀ s ∈ Ioo 0 (S j), Integrable (residualDensity (f j) (g j) s) ∧
      ∫ y, residualDensity (f j) (g j) s y ≤ ρ j)
    (ht : ∀ j, t j ∈ Ioo 0 (S j)) (htT : ∀ j, t j < T) (hr : ∀ j, 0 < r j) (he : ∀ j, ‖e j‖ ≤ 1)
    (hinc : ∀ j, ∀ y ∈ Metric.ball (x j) (r j),
      r j * G j ≤ |Θ j (t j) (y + r j • e j) - Θ j (t j) y|)
    (hG : Tendsto G atTop atTop)
    (hsmall : Tendsto (fun j => ((r j) ^ 4)⁻¹ *
      ((∑' i, dataSize (d (i + (j + 1))) (η (i + (j + 1)))) ^ 2 + ρ j)) atTop (𝓝 0)) :
    ∃ (u₀ : 𝓢(Plane, Plane)) (θ₀ : 𝓢(Plane, ℝ)), (∀ y, divergence u₀ y = 0) ∧
      ¬∃ (v : ℝ → Plane → Plane) (φ q : ℝ → Plane → ℝ),
        IsRegularSolution T v φ q ∧ v 0 = u₀ ∧ φ 0 = θ₀ := by
  obtain ⟨u₀, hu₀⟩ := exists_schwartz_tsum hd
  obtain ⟨θ₀, hθ₀⟩ := exists_schwartz_tsum hη
  refine ⟨u₀, θ₀, divergence_tsum_eq_zero hd hu₀ hdiv, ?_⟩
  refine cascade_blowup hsol hρ hres ht htT hr he hinc hG ?_
  set I := ∫ y : Plane, ((1 + ‖y‖ ^ 2) ^ 2)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun y => by positivity
  have hlim := hsmall.const_mul (I + 1)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun j => ?_) (fun j => ?_) hlim
  · have := hρ j
    have := hr j
    have : 0 ≤ ∫ y, (‖U j 0 y - u₀ y‖ ^ 2 + (Θ j 0 y - θ₀ y) ^ 2) :=
      integral_nonneg fun y => by positivity
    positivity
  · have h := integral_tail_le hd hη hu₀ hθ₀ (j + 1)
    simp only [← hU, ← hΘ] at h
    set s := ∑' i, dataSize (d (i + (j + 1))) (η (i + (j + 1)))
    have h1 : (∫ y, (‖U j 0 y - u₀ y‖ ^ 2 + (Θ j 0 y - θ₀ y) ^ 2)) + ρ j ≤
        (I + 1) * (s ^ 2 + ρ j) := by
      nlinarith [hρ j, sq_nonneg s, mul_nonneg hI (hρ j)]
    have hr4 : 0 ≤ ((r j) ^ 4)⁻¹ := by have := hr j; positivity
    calc _ ≤ ((r j) ^ 4)⁻¹ * ((I + 1) * (s ^ 2 + ρ j)) := mul_le_mul_of_nonneg_left h1 hr4
      _ = _ := by ring

end TruthMines.BoussinesqPlaneBlowup
