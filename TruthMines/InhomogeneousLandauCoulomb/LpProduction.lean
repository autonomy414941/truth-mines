import TruthMines.InhomogeneousLandauCoulomb.KernelBilinear
import TruthMines.InhomogeneousLandauCoulomb.Powers

/-!
# Production of `∫ h^p` by Landau--Coulomb collisions

For positive decaying `h` and `p ≥ 3`,
`∫ Q(h) h^{p-1} ≤ (p-1)³ / (p (p+1)²) ∫ h^{p+1}`.
This is the inequality of Gressman--Krieger--Strain applied to `g = h^{(p+1)/2}`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

variable {k : ℝ}

/-- **Production of `∫ h^p`.** For positive decaying `h` and `p ≥ 3`, collisions satisfy
`∫ Q(h) h^{p-1} ≤ (p-1)³ / (p (p+1)²) ∫ h^{p+1}`. -/
theorem integral_collision_rpow_le (hk : 3 < k) {h : V → ℝ} (hh : Decays k h)
    (hpos : ∀ v, 0 < h v) {p : ℝ} (hp : 3 ≤ p) :
    ∫ v, collision h v * h v ^ (p - 1)
      ≤ (p - 1) ^ 3 / (p * (p + 1) ^ 2) * ∫ v, h v ^ (p + 1) := by
  have hk0 : 0 ≤ k := by linarith
  have hp0 : 0 < p := by linarith
  let E : Fin 3 → Fin 3 → V → ℝ := fun i j v => h v ^ (p - 2) * (partialD h v i * partialD h v j)
  have hE : ∀ i j, Dec k (E i j) := fun i j => hh.dec_dissipation hk0 hpos (by linarith) i j
  have hG := hh.rpow hk0 hpos (q := p) (by linarith)
  have hS : Integrable fun v => h v ^ (p + 1) :=
    ((hh.rpow hk0 hpos (q := p + 1) (by linarith)).dec).integrable hk
  -- first identity: two derivatives fall on the kernel
  have h1 := integral_diffusion_hess hk hh.dec hG
  have h1' : ∫ w, h w * h w ^ p = ∫ v, h v ^ (p + 1) :=
    integral_congr_ae (ae_of_all _ fun w => by
      simp only; rw [Real.rpow_add_one (hpos w).ne', mul_comm])
  rw [h1'] at h1
  -- the inequality with `g = h^{(p+1)/2}`
  have hg := hh.rpow hk0 hpos (q := (p + 1) / 2) (by linarith)
  have h2 := integral_sq_le_diffusion hk hpos hh.dec hg
    (D := fun i j v => ((p + 1) / 2) ^ 2 * E i j v)
    (fun i j => by
      obtain ⟨C, hC, hb⟩ := (hE i j).bound
      refine ⟨continuous_const.mul (hE i j).cont, ((p + 1) / 2) ^ 2 * C, by positivity,
        fun z => ?_⟩
      rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
      gcongr
      exact hb z)
    (fun i j v => by
      rw [partialD_rpow hh.smooth hpos, partialD_rpow hh.smooth hpos]
      have e1 : h v ^ (p - 2) * h v = h v ^ ((p + 1) / 2 - 1) * h v ^ ((p + 1) / 2 - 1) := by
        rw [← Real.rpow_add_one (hpos v).ne', ← Real.rpow_add (hpos v)]; congr 1; ring
      rw [eq_div_iff (hpos v).ne']
      simp only [E]
      linear_combination ((p + 1) / 2) ^ 2 * (partialD h v i * partialD h v j) * e1)
  have h2' : ∫ v, (h v ^ ((p + 1) / 2)) ^ 2 = ∫ v, h v ^ (p + 1) :=
    integral_congr_ae (ae_of_all _ fun v => by
      simp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos v).le]; congr 1; push_cast; ring)
  rw [h2'] at h2
  set S := ∫ v, h v ^ (p + 1)
  set X := ∑ i, ∑ j, ∫ v, diffusion h v i j * E i j v with hX
  have h3 : S ≤ ((p + 1) / 2) ^ 2 * X := by
    refine h2.trans_eq ?_
    simp only [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  -- decomposition of the collision term
  have hpt : ∀ v, collision h v * h v ^ (p - 1)
      = (∑ i, ∑ j, (p⁻¹ * (diffusion h v i j * hess (fun v => h v ^ p) v i j)
          - (p - 1) * (diffusion h v i j * E i j v))) + h v ^ (p + 1) := by
    intro v
    have e1 : h v ^ 2 * h v ^ (p - 1) = h v ^ (p + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hpos v)]; congr 1; push_cast; ring
    rw [collision, add_mul, e1, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hess_rpow hh.smooth hpos]
    simp only [E]
    field_simp
    ring
  have iA : ∀ i j, Integrable fun v =>
      p⁻¹ * (diffusion h v i j * hess (fun v => h v ^ p) v i j) := fun i j =>
    (integrable_diffusion_mul hk hh.dec (hG.dec_hess i j) i j).const_mul _
  have iB : ∀ i j, Integrable fun v => (p - 1) * (diffusion h v i j * E i j v) := fun i j =>
    (integrable_diffusion_mul hk hh.dec (hE i j) i j).const_mul _
  have iAB : ∀ i j, Integrable fun v => p⁻¹ * (diffusion h v i j * hess (fun v => h v ^ p) v i j)
      - (p - 1) * (diffusion h v i j * E i j v) := fun i j => (iA i j).sub (iB i j)
  have h4 : ∫ v, collision h v * h v ^ (p - 1) = -(p⁻¹ * S) - (p - 1) * X + S := by
    simp only [hpt]
    rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iAB i j)
      hS, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iAB i j]
    have e2 : ∀ i, ∫ v, ∑ j, (p⁻¹ * (diffusion h v i j * hess (fun v => h v ^ p) v i j)
        - (p - 1) * (diffusion h v i j * E i j v))
        = ∑ j, (p⁻¹ * (∫ v, diffusion h v i j * hess (fun v => h v ^ p) v i j)
          - (p - 1) * ∫ v, diffusion h v i j * E i j v) := by
      intro i
      rw [integral_finsetSum _ fun j _ => iAB i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_sub (iA i j) (iB i j), integral_const_mul, integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ => e2 i]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, ← hX]
    ring
  rw [h4]
  have h5 : S * (4 / (p + 1) ^ 2) ≤ X := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h6 : (p - 1) * (S * (4 / (p + 1) ^ 2)) ≤ (p - 1) * X :=
    mul_le_mul_of_nonneg_left h5 (by linarith)
  have h7 : (p - 1) ^ 3 / (p * (p + 1) ^ 2) * S
      = -(p⁻¹ * S) - (p - 1) * (S * (4 / (p + 1) ^ 2)) + S := by
    field_simp
    ring
  rw [h7]
  linarith

end TruthMines.LandauCoulomb
