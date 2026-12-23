module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology BigOperators NNReal ENNReal

namespace OSWLocalHolomorphicExtension

variable {ι : Type*} [Fintype ι]

def realIn (x : ι → ℝ) : ι → ℂ := fun i => x i

private theorem norm_realIn (x : ι → ℝ) : ‖realIn x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa [realIn] using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa [realIn] using norm_le_pi_norm (realIn x) i

private def coordinateComplexification {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => (ι → ℝ)) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => (ι → ℂ)) ℂ := by
  classical
  exact ∑ w : Fin n → ι,
    p (fun j => Pi.single (w j) (1 : ℝ)) •
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
        (fun j => ContinuousLinearMap.proj (w j))

private theorem coordinateComplexification_real {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => (ι → ℝ)) ℂ)
    (x : Fin n → ι → ℝ) :
    coordinateComplexification p (fun i => realIn (x i)) = p x := by
  classical
  have hdec : (fun i : Fin n => ∑ j : ι, x i j • Pi.single j (1 : ℝ)) = x := by
    funext i j
    simp [Pi.single_apply]
  have hs := p.toMultilinearMap.map_sum (g := fun i j => x i j • Pi.single j (1 : ℝ))
  rw [hdec] at hs
  change p x = ∑ w : Fin n → ι, p (fun j => x j (w j) • Pi.single (w j) (1 : ℝ)) at hs
  rw [coordinateComplexification, sum_apply, hs]
  apply Finset.sum_congr rfl
  intro w _
  rw [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  change p (fun j => Pi.single (w j) (1 : ℝ)) *
      (∏ j, ((x j (w j) : ℝ) : ℂ)) =
      p (fun j => x j (w j) • Pi.single (w j) (1 : ℝ))
  have hr := p.toMultilinearMap.map_smul_univ (fun j => x j (w j))
    (fun j => (Pi.single (w j) (1 : ℝ) : ι → ℝ))
  change p (fun j => x j (w j) • Pi.single (w j) (1 : ℝ)) = _ at hr
  rw [hr, ← Complex.ofReal_prod]
  simp [Algebra.smul_def, mul_comm]

private theorem norm_coordinateComplexification {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => (ι → ℝ)) ℂ) :
    ‖coordinateComplexification p‖ ≤ (Fintype.card ι : ℝ)^n * ‖p‖ := by
  classical
  rw [coordinateComplexification]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _w : Fin n → ι, ‖p‖ := by
      apply Finset.sum_le_sum
      intro w _
      have hp : ‖p (fun j => Pi.single (w j) (1 : ℝ))‖ ≤ ‖p‖ := by
        apply (p.le_opNorm _).trans
        refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_)
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
        intro i
        by_cases h : i = w j <;> simp [h]
      have he : ‖((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
          (fun j => (ContinuousLinearMap.proj (w j) : (ι → ℂ) →L[ℂ] ℂ)))‖ ≤ 1 := by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
        apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        intro j _
        exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y =>
          by simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm y (w j)
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) he).trans hp
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_pow]

private def seriesComplexification (p : FormalMultilinearSeries ℝ (ι → ℝ) ℂ) :
    FormalMultilinearSeries ℂ (ι → ℂ) ℂ :=
  fun n => coordinateComplexification (p n)

theorem germ {f : (ι → ℝ) → ℂ} {x : ι → ℝ} (h : AnalyticAt ℝ f x) :
    ∃ (r : ℝ≥0) (G : (ι → ℂ) → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ G (ball (realIn x) r) ∧
      ∀ y : ι → ℝ, y ∈ ball x r → G (realIn y) = f y := by
  obtain ⟨p, R, hp⟩ := h
  obtain ⟨a, ha, haR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have ha0 : 0 < a := by exact_mod_cast ha
  let D : ℝ≥0 := max 1 (Fintype.card ι : ℝ≥0)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let r : ℝ≥0 := a / D
  have hr : 0 < r := div_pos ha0 hD
  have hrA : r ≤ a := div_le_self (zero_le : (0:ℝ≥0) ≤ a) (le_max_left _ _)
  have hDmul : (D : ℝ) * (r : ℝ) = a := by
    exact_mod_cast (mul_div_cancel₀ a (ne_of_gt hD))
  let q := seriesComplexification p
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius (haR.trans_le hp.r_le)
  have hq : (r : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_bound C
    intro n
    calc
      _ ≤ (D:ℝ)^n * ‖p n‖ * (r:ℝ)^n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply (norm_coordinateComplexification (p n)).trans
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply pow_le_pow_left₀ (by positivity)
        have hd : (Fintype.card ι : ℝ≥0) ≤ D := le_max_right _ _
        exact_mod_cast hd
      _ = ‖p n‖ * (a:ℝ)^n := by rw [mul_comm ((D:ℝ)^n), mul_assoc, ← mul_pow, hDmul]
      _ ≤ C := hC n
  have hq0 : 0 < q.radius := (by exact_mod_cast hr : (0 : ℝ≥0∞) < r).trans_le hq
  let G := fun z => q.sum (z - realIn x)
  refine ⟨r, G, hr, ?_, ?_⟩
  · intro z hz
    have hzq : z - realIn x ∈ eball (0 : ι → ℂ) q.radius := by
      apply (eball_subset_eball hq)
      rw [Metric.eball_coe, mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hz
    have hs : AnalyticAt ℂ (fun w : ι → ℂ => w - realIn x) z :=
      (show AnalyticAt ℂ (fun w : ι → ℂ => w) z from analyticAt_id).sub analyticAt_const
    exact AnalyticAt.comp (g := q.sum) (f := fun w : ι → ℂ => w - realIn x) (x := z)
      ((q.hasFPowerSeriesOnBall hq0).analyticOnNhd _ hzq) hs
  · intro y hy
    have hyR : y - x ∈ eball (0 : ι → ℝ) R := by
      apply eball_subset_eball ((show (r : ℝ≥0∞) ≤ a from ENNReal.coe_le_coe.mpr hrA).trans haR.le)
      rw [Metric.eball_coe, mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hy
    have hyq : realIn y - realIn x ∈ eball (0 : ι → ℂ) q.radius := by
      apply eball_subset_eball hq
      have he : realIn y - realIn x = realIn (y - x) := by ext; simp [realIn]
      rw [Metric.eball_coe, mem_ball, dist_zero_right, he, norm_realIn, ← dist_eq_norm]
      exact hy
    have hseries := hp.hasSum hyR
    rw [show x + (y - x) = y by abel] at hseries
    change q.sum (realIn y - realIn x) = f y
    have he : realIn y - realIn x = realIn (y - x) := by ext; simp [realIn]
    apply (q.hasSum hyq).unique
    have terms (n : ℕ) : q n (fun _ => realIn y - realIn x) = p n (fun _ => y - x) := by
      rw [he]
      exact coordinateComplexification_real (p n) _
    simpa only [terms] using hseries


private theorem reSlice_mem {z : ι → ℂ} {x : ι → ℝ} {r : ℝ}
    (hz : z ∈ ball (realIn x) r) :
    realIn (fun i => (z i).re) ∈ ball (realIn x) r := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  apply lt_of_le_of_lt _ hz
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  change ‖((z i).re : ℂ) - (x i : ℂ)‖ ≤ ‖z - realIn x‖
  rw [← Complex.ofReal_sub, Complex.norm_real]
  have h := (Complex.abs_re_le_norm (z i - (x i : ℂ)))
  rw [Complex.sub_re, Complex.ofReal_re] at h
  exact h.trans (norm_le_pi_norm (z - realIn x) i)

/-- Holomorphic germs on real-centered balls agree throughout an overlap
if they agree on the real slice. At each complex point, a line from its
real part through that point reduces the identity principle to one variable. -/
private theorem charts_compatible
    {g₁ g₂ : (ι → ℂ) → ℂ} {x₁ x₂ : ι → ℝ} {r₁ r₂ : ℝ}
    (ha₁ : AnalyticOnNhd ℂ g₁ (ball (realIn x₁) r₁))
    (ha₂ : AnalyticOnNhd ℂ g₂ (ball (realIn x₂) r₂))
    (ha : ∀ y : ι → ℝ, realIn y ∈ ball (realIn x₁) r₁ ∩ ball (realIn x₂) r₂ →
      g₁ (realIn y) = g₂ (realIn y)) :
    EqOn g₁ g₂ (ball (realIn x₁) r₁ ∩ ball (realIn x₂) r₂) := by
  intro z hz
  let S := ball (realIn x₁) r₁ ∩ ball (realIn x₂) r₂
  have hSo : IsOpen S := isOpen_ball.inter isOpen_ball
  have hSc : Convex ℝ S := (convex_ball _ _).inter (convex_ball _ _)
  let u := fun j : ι => (z j).re
  let v := fun j : ι => (z j).im
  let L : ℂ →L[ℂ] (ι → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight (realIn v)
  let line : ℂ → (ι → ℂ) := fun ζ => realIn u + L ζ
  let A : ℂ →ᵃ[ℝ] (ι → ℂ) :=
    (AffineEquiv.constVAdd ℝ (ι → ℂ) (realIn u)).toAffineMap.comp
      ((L.restrictScalars ℝ).toLinearMap.toAffineMap)
  have hEq : ⇑A = line := rfl
  let U := line ⁻¹' S
  have hU : Convex ℝ U := by
    change Convex ℝ (line ⁻¹' S)
    rw [← hEq]
    exact hSc.affine_preimage A
  have hAna (ζ : ℂ) : AnalyticAt ℂ line ζ := (analyticAt_const.add (L.analyticAt ζ))
  have hUo : IsOpen U := hSo.preimage (continuous_const.add L.continuous)
  have h0 : (0 : ℂ) ∈ U := by
    have hh : line 0 = realIn u := by simp [line]
    change line 0 ∈ S
    rw [hh]
    exact ⟨reSlice_mem hz.1, reSlice_mem hz.2⟩
  have hi : line Complex.I = z := by
    funext j
    change (z j).re + Complex.I * ((z j).im : ℂ) = z j
    rw [mul_comm, Complex.re_add_im]
  have hiU : Complex.I ∈ U := by
    change line Complex.I ∈ S
    rwa [hi]
  have hReal (t : ℝ) : line (t : ℂ) = realIn (fun j => u j + t * v j) := by
    funext j
    change (u j : ℂ) + (t : ℂ) * (v j : ℂ) = ((u j + t * v j : ℝ) : ℂ)
    simp
  have hOne : AnalyticOnNhd ℂ (g₁ ∘ line) U :=
    fun ζ hζ => (ha₁ (line ζ) hζ.1).comp (hAna ζ)
  have hTwo : AnalyticOnNhd ℂ (g₂ ∘ line) U :=
    fun ζ hζ => (ha₂ (line ζ) hζ.2).comp (hAna ζ)
  let a := fun n : ℕ => ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  have ht₁ : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto a atTop (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp ht₁
  have hcl : (0 : ℂ) ∈ closure ({ζ | (g₁ ∘ line) ζ = (g₂ ∘ line) ζ} \ {0}) := by
    apply mem_closure_of_tendsto ht
    filter_upwards [ht.eventually (hUo.mem_nhds h0)] with n hn
    refine ⟨?_, ?_⟩
    · change g₁ (line (a n)) = g₂ (line (a n))
      change line (a n) ∈ S at hn
      dsimp only [a] at hn ⊢
      rw [hReal] at hn ⊢
      exact ha _ hn
    · change a n ≠ 0
      exact fun h => (by positivity : 0 < (1 : ℝ) / (((n + 1 : ℕ) : ℝ))).ne'
        (Complex.ofReal_eq_zero.mp h)
  have hh := hOne.eqOn_of_preconnected_of_mem_closure hTwo hU.isPreconnected h0 hcl hiU
  change g₁ (line Complex.I) = g₂ (line Complex.I) at hh
  simpa only [hi] using hh

/-- A real-analytic function on a real set extends to a single
holomorphic function in a complex neighborhood of that set. -/
theorem complex_neighborhood {f : (ι → ℝ) → ℂ} {O : Set (ι → ℝ)}
    (h : AnalyticOnNhd ℝ f O) :
    ∃ (U : Set (ι → ℂ)) (G : (ι → ℂ) → ℂ), IsOpen U ∧
      AnalyticOnNhd ℂ G U ∧ ∀ x ∈ O, realIn x ∈ U ∧ G (realIn x) = f x := by
  classical
  choose r g hr hg he using fun x : O => germ (h x.val x.property)
  let V := fun x : O => ball (realIn x.val) (r x)
  let U := ⋃ x, V x
  have hSub {x : O} : V x ⊆ U := subset_iUnion V x
  have hO : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have cover {z : ι → ℂ} (hz : z ∈ U) : ∃ x : O, z ∈ V x := mem_iUnion.mp hz
  let G := fun z => if hz : z ∈ U then g (cover hz).choose z else 0
  have hball {x y : ι → ℝ} {r : ℝ} : realIn y ∈ ball (realIn x) r ↔ y ∈ ball x r := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
    have eq : realIn y - realIn x = realIn (y - x) := by ext; simp [realIn]
    rw [eq, norm_realIn]
  have coincide (x y : O) : EqOn (g x) (g y) (V x ∩ V y) := by
    apply charts_compatible (hg x) (hg y)
    intro z hz
    exact (he x z (hball.mp hz.1)).trans (he y z (hball.mp hz.2)).symm
  have hG (x : O) : EqOn G (g x) (V x) := by
    intro z hz
    have hu := hSub hz
    change (if hv : z ∈ U then g (cover hv).choose z else 0) = g x z
    rw [dite_eq_left hu]
    exact coincide (cover hu).choose x ⟨(cover hu).choose_spec, hz⟩
  refine ⟨U, G, hO, ?_, ?_⟩
  · intro z hz
    let x := (cover hz).choose
    have hx : z ∈ V x := (cover hz).choose_spec
    exact (hg x z hx).congr ((hG x).symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  · intro x hx
    let y : O := ⟨x,hx⟩
    have hy : 0 < (r y : ℝ) := by exact_mod_cast hr y
    have hz : realIn x ∈ V y := mem_ball_self hy
    exact ⟨hSub hz, (hG y hz).trans (he y x (mem_ball_self hy))⟩


end OSWLocalHolomorphicExtension
