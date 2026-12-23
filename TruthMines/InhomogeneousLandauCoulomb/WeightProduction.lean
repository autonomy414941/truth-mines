import TruthMines.InhomogeneousLandauCoulomb.SlowDecay

/-!
# Production of a convex functional by Landau--Coulomb collisions

Let `β'' (s) = γ'(s)² / s`. For positive `h` with bounded potential,
`∫ Q(h) β'(h) ≤ ∫ (h² β'(h) - h β(h) - γ(h)²)`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

variable {k m : ℝ}

/-- Scalar functions which vanish to second order at `0`, with two derivatives on `(0, C]`. -/
structure Flat (C : ℝ) (φ φ₁ φ₂ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 φ (Ioi 0 ∩ {s | s < C})
  d1 : ∀ s, 0 < s → s < C → HasDerivAt φ (φ₁ s) s
  d2 : ∀ s, 0 < s → s < C → HasDerivAt φ₁ (φ₂ s) s

/-- Composition with a decaying function. The bounds are only used on the range of `h`. -/
lemma Flat.comp {C : ℝ} {φ φ₁ φ₂ : ℝ → ℝ} (hφ : Flat C φ φ₁ φ₂) {h : V → ℝ}
    (hh : Decays k h) (hpos : ∀ v, 0 < h v) (hC : ∀ v, h v < C) {A : ℝ} (hA : 0 ≤ A)
    (b0 : ∀ v, |φ (h v)| ≤ A * h v ^ 2) (b1 : ∀ v, |φ₁ (h v)| ≤ A * h v)
    (b2 : ∀ v, |φ₂ (h v)| ≤ A) :
    Decays (2 * k) (fun v => φ (h v)) ∧
      (∀ v i, partialD (fun v => φ (h v)) v i = φ₁ (h v) * partialD h v i) ∧
      ∀ v i j, hess (fun v => φ (h v)) v i j
        = φ₁ (h v) * hess h v i j + φ₂ (h v) * (partialD h v i * partialD h v j) := by
  have hd : Differentiable ℝ h := hh.smooth.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ h) :=
    (hh.smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e1 : (fderiv ℝ fun v => φ (h v)) = fun v => φ₁ (h v) • fderiv ℝ h v := by
    funext v
    exact ((hφ.d1 _ (hpos v) (hC v)).comp_hasFDerivAt v (hd v).hasFDerivAt).fderiv
  have e2 : ∀ v, fderiv ℝ (fderiv ℝ fun v => φ (h v)) v = φ₁ (h v) • fderiv ℝ (fderiv ℝ h) v
      + (φ₂ (h v) • fderiv ℝ h v).smulRight (fderiv ℝ h v) := by
    intro v
    rw [e1]
    exact (((hφ.d2 _ (hpos v) (hC v)).comp_hasFDerivAt v (hd v).hasFDerivAt).smul
      (hd2 v).hasFDerivAt).fderiv
  obtain ⟨B, hB, hb⟩ := hh.bound
  have hJ : ∀ v : V, 0 ≤ (1 + ‖v‖) ^ (-k) := fun v => by positivity
  have hJ2 : ∀ v : V, (1 + ‖v‖) ^ (-(2 * k)) = (1 + ‖v‖) ^ (-k) * (1 + ‖v‖) ^ (-k) := fun v => by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hle : ∀ v, h v ≤ B * (1 + ‖v‖) ^ (-k) := fun v => (le_abs_self _).trans (hb v).1
  refine ⟨⟨hφ.smooth.comp_contDiff hh.smooth fun v => ⟨hpos v, hC v⟩, 2 * (A * B ^ 2),
    by positivity, fun v => ?_⟩, fun v i => ?_, fun v i j => ?_⟩
  · have h0 := (hpos v).le
    have hq : h v * h v ≤ (B * (1 + ‖v‖) ^ (-k)) * (B * (1 + ‖v‖) ^ (-k)) :=
      mul_le_mul (hle v) (hle v) h0 (mul_nonneg hB (hJ v))
    have hx : 0 ≤ A * ((B * (1 + ‖v‖) ^ (-k)) * (B * (1 + ‖v‖) ^ (-k))) := by positivity
    have n1 : ‖φ₁ (h v) • fderiv ℝ h v‖
        ≤ A * ((B * (1 + ‖v‖) ^ (-k)) * (B * (1 + ‖v‖) ^ (-k))) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ (A * (B * (1 + ‖v‖) ^ (-k))) * (B * (1 + ‖v‖) ^ (-k)) :=
            mul_le_mul ((b1 v).trans (by gcongr; exact hle v)) (hb v).2.1 (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    rw [hJ2]
    refine ⟨?_, ?_, ?_⟩
    · refine (b0 v).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hq hA]
    · rw [e1]; nlinarith
    · rw [e2]
      have n2 : ‖φ₁ (h v) • fderiv ℝ (fderiv ℝ h) v‖
          ≤ A * ((B * (1 + ‖v‖) ^ (-k)) * (B * (1 + ‖v‖) ^ (-k))) := by
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_eq_abs]
        calc _ ≤ (A * (B * (1 + ‖v‖) ^ (-k))) * (B * (1 + ‖v‖) ^ (-k)) :=
              mul_le_mul ((b1 v).trans (by gcongr; exact hle v)) (hb v).2.2
                (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
          _ = _ := by ring
      have n3 : ‖(φ₂ (h v) • fderiv ℝ h v).smulRight (fderiv ℝ h v)‖
          ≤ A * ((B * (1 + ‖v‖) ^ (-k)) * (B * (1 + ‖v‖) ^ (-k))) := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
        calc _ ≤ (A * (B * (1 + ‖v‖) ^ (-k))) * (B * (1 + ‖v‖) ^ (-k)) :=
              mul_le_mul (mul_le_mul (b2 v) (hb v).2.1 (norm_nonneg _) hA) (hb v).2.1
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have := norm_add_le (φ₁ (h v) • fderiv ℝ (fderiv ℝ h) v)
        ((φ₂ (h v) • fderiv ℝ h v).smulRight (fderiv ℝ h v))
      nlinarith
  · simp only [partialD]; rw [e1]; simp
  · simp only [hess, partialD]; rw [e2]; simp; ring

/-- **Production of a convex functional.** `β₁ = β'`, and `β'' = γ₁² / s` where `γ₁ = γ'`. -/
theorem integral_collision_weight_le (hk : 2 < k) {h : V → ℝ} (hh : Decays k h)
    (hpos : ∀ v, 0 < h v) {C : ℝ} (hC : ∀ v, h v < C) {β β₁ γ γ₁ γ₂ : ℝ → ℝ}
    (hβ : Flat C β β₁ fun s => γ₁ s ^ 2 / s) (hγ : Flat C γ γ₁ γ₂) {A : ℝ} (hA : 0 ≤ A)
    (b0 : ∀ v, |β (h v)| ≤ A * h v ^ 2) (b1 : ∀ v, |β₁ (h v)| ≤ A * h v)
    (b2 : ∀ v, |γ₁ (h v) ^ 2 / h v| ≤ A)
    (c0 : ∀ v, |γ (h v)| ≤ A * h v ^ 2) (c1 : ∀ v, |γ₁ (h v)| ≤ A * h v)
    (c2 : ∀ v, |γ₂ (h v)| ≤ A) :
    ∫ v, collision h v * β₁ (h v)
      ≤ ∫ v, (h v ^ 2 * β₁ (h v) - h v * β (h v) - γ (h v) ^ 2) := by
  have hk0 : 0 ≤ k := by linarith
  have hm : 3 < 2 * k := by linarith
  obtain ⟨dβ, -, hβ2⟩ := hβ.comp hh hpos hC hA b0 b1 b2
  obtain ⟨dγ, hγ1, -⟩ := hγ.comp hh hpos hC hA c0 c1 c2
  have hP : PotBdd h := hh.dec.potBdd hk
  let D : Fin 3 → Fin 3 → V → ℝ := fun i j v =>
    γ₁ (h v) ^ 2 / h v * (partialD h v i * partialD h v j)
  obtain ⟨B, hB, hb⟩ := hh.dec.bound
  have hβ1c : Continuous fun v => β₁ (h v) := continuous_iff_continuousAt.mpr fun v =>
    (hβ.d2 _ (hpos v) (hC v)).continuousAt.comp (f := h) hh.smooth.continuous.continuousAt
  have hγ1c : Continuous fun v => γ₁ (h v) := continuous_iff_continuousAt.mpr fun v =>
    (hγ.d2 _ (hpos v) (hC v)).continuousAt.comp (f := h) hh.smooth.continuous.continuousAt
  have hJ2 : ∀ v : V, (1 + ‖v‖) ^ (-(2 * k)) = (1 + ‖v‖) ^ (-k) * (1 + ‖v‖) ^ (-k) := fun v => by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have mk2 : ∀ {F₁ F₂ : V → ℝ}, Dec k F₁ → Dec k F₂ → Dec (2 * k) fun v => F₁ v * F₂ v := by
    rintro F₁ F₂ ⟨a1, B1, hB1, a2⟩ ⟨a3, B2, hB2, a4⟩
    refine ⟨a1.mul a3, B1 * B2, by positivity, fun v => ?_⟩
    rw [abs_mul, hJ2]
    calc _ ≤ (B1 * (1 + ‖v‖) ^ (-k)) * (B2 * (1 + ‖v‖) ^ (-k)) :=
          mul_le_mul (a2 v) (a4 v) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hD : ∀ i j, Dec (2 * k) (D i j) := by
    intro i j
    obtain ⟨a1, B1, hB1, a2⟩ := mk2 (hh.dec_partial i) (hh.dec_partial j)
    refine ⟨((hγ1c.pow 2).div hh.smooth.continuous fun v => (hpos v).ne').mul a1, A * B1,
      by positivity, fun v => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (b2 v) (a2 v) (abs_nonneg _) hA
  have hS : Dec (2 * k) fun v => h v ^ 2 * β₁ (h v) := by
    obtain ⟨a1, B1, hB1, a2⟩ := mk2 hh.dec hh.dec
    refine ⟨(hh.smooth.continuous.pow 2).mul hβ1c, B1 * (A * C), ?_, fun v => ?_⟩
    · have : 0 < C := (hpos 0).trans (hC 0)
      positivity
    · rw [abs_mul, sq]
      calc _ ≤ (B1 * (1 + ‖v‖) ^ (-(2 * k))) * (A * C) :=
            mul_le_mul (a2 v) ((b1 v).trans (by gcongr; exact (hC v).le)) (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
  have iS := hS.integrable hm
  have iβ : Integrable fun v => h v * β (h v) := by
    refine ((dβ.dec.integrable hm).abs.const_mul C).mono' (hh.smooth.continuous.mul
      dβ.smooth.continuous).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos v)]
    exact mul_le_mul_of_nonneg_right (hC v).le (abs_nonneg _)
  have iγ : Integrable fun v => γ (h v) ^ 2 := by
    have := (dγ.dec.mul (by linarith) dγ.dec).integrable hm
    simpa only [sq] using this
  -- the two identities
  have h1 := hP.integral_diffusion_hess hm dβ
  have h2 := hP.integral_sq_le_diffusion hm hpos dγ hD (fun i j v => by
    rw [hγ1, hγ1]; simp only [D]; ring)
  have iH := fun i j => hP.integrable_diffusion_mul (dβ.dec_hess i j).cont
    ((dβ.dec_hess i j).integrable hm) i j
  have iD := fun i j => hP.integrable_diffusion_mul (hD i j).cont ((hD i j).integrable hm) i j
  have hpt : ∀ v, collision h v * β₁ (h v)
      = (∑ i, ∑ j, (diffusion h v i j * hess (fun v => β (h v)) v i j
          - diffusion h v i j * D i j v)) + h v ^ 2 * β₁ (h v) := by
    intro v
    rw [collision, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hβ2]; simp only [D]; ring
  have iHD : ∀ i j, Integrable fun v => diffusion h v i j * hess (fun v => β (h v)) v i j
      - diffusion h v i j * D i j v := fun i j => (iH i j).sub (iD i j)
  have h3 : ∫ v, collision h v * β₁ (h v) = -(∫ v, h v * β (h v))
      - (∑ i, ∑ j, ∫ v, diffusion h v i j * D i j v) + ∫ v, h v ^ 2 * β₁ (h v) := by
    simp only [hpt]
    rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iHD i j)
      iS, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iHD i j, ← h1,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => iHD i j, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => integral_sub (iH i j) (iD i j)
  have h4 : ∫ v, (h v ^ 2 * β₁ (h v) - h v * β (h v) - γ (h v) ^ 2)
      = (∫ v, h v ^ 2 * β₁ (h v)) - (∫ v, h v * β (h v)) - ∫ v, γ (h v) ^ 2 :=
    (integral_sub (iS.sub iβ) iγ).trans (by rw [← integral_sub iS iβ]; rfl)
  rw [h3, h4]
  linarith

end TruthMines.LandauCoulomb
