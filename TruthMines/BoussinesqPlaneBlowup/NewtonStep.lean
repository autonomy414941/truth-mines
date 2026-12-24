import TruthMines.BoussinesqPlaneBlowup.NewtonBounds

/-!
# The Newton step

One step of the iteration that turns an approximate flow into an exact one. The error after the
step is bounded by the square of the error before it, with one factor of the size of the
derivatives `d i` and a loss of radius.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

/-- A state of the iteration: a displacement, the error in the label form of the pressure gradient,
and the error in the determinant. -/
structure NState (τ : ℝ) where
  ξ : Fin 2 → Jet τ
  g : Fin 2 → TF τ
  r : Fin 2 → Jet τ

/-- The two equations up to the recorded errors. -/
structure NState.Valid (hτ : 0 < τ) (d : Fin 2 → Shifts) (ϑ : Fin 2 → TF τ) (s : NState τ) : Prop where
  smooth_ξ : ∀ i, IsSmooth (s.ξ i)
  real_ξ : ∀ i, s.ξ i ∈ realJets hτ
  smooth_g : ∀ i, IsSmooth (s.g i)
  smooth_r : ∀ i, IsSmooth (s.r i)
  null_r : ∀ i, s.r i ∈ nullJets hτ
  curl : curlT d (presE d ϑ s.ξ s.g) = 0
  det : jacE d s.ξ = d0 (divJ d s.r)

/-- The size of the errors. -/
noncomputable def NState.err (ρ : ℝ≥0) (s : NState τ) : ℝ≥0∞ :=
  ∑ i, anorm ρ (s.g i) + ∑ i, anorm ρ (s.r i)

theorem NState.g_le (ρ : ℝ≥0) (s : NState τ) (i : Fin 2) : anorm ρ (s.g i) ≤ s.err ρ :=
  (Finset.single_le_sum (f := fun i => anorm ρ (s.g i)) (fun _ _ => zero_le)
    (Finset.mem_univ i)).trans le_self_add

theorem NState.r_le (ρ : ℝ≥0) (s : NState τ) (i : Fin 2) : anorm ρ (s.r i) ≤ s.err ρ :=
  (Finset.single_le_sum (f := fun i => anorm ρ (s.r i)) (fun _ _ => zero_le)
    (Finset.mem_univ i)).trans le_add_self

variable {hτ : 0 < τ} {d : Fin 2 → Shifts}

theorem linE_actF_sub (ϑ : Fin 2 → TF τ) (ξ w r : Fin 2 → Jet τ) (i : Fin 2) :
    linE d ϑ ξ (actF d ξ (w - r)) i = linE d ϑ ξ (actF d ξ w) i - linE d ϑ ξ (actF d ξ r) i := by
  simp only [linE_actF, Pi.sub_apply, map_sub, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

theorem isSmooth_presE {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ : Fin 2 → Jet τ} {g : Fin 2 → TF τ}
    (hξ : ∀ i, IsSmooth (ξ i)) (hg : ∀ i, IsSmooth (g i)) (i : Fin 2) :
    IsSmooth (presE d ϑ ξ g i) :=
  ((isSmooth_force hϑ hξ i).add (isSmooth_sum _ fun k _ =>
    (isSmooth_grad hξ k i).d0.tmul (isSmooth_force hϑ hξ k))).add (hg i)

theorem isSmooth_linE {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ Y : Fin 2 → Jet τ}
    (hξ : ∀ i, IsSmooth (ξ i)) (hY : ∀ i, IsSmooth (Y i)) (i : Fin 2) :
    IsSmooth (linE d ϑ ξ Y i) :=
  ((hY i).d2.add (isSmooth_sum _ fun k _ => (isSmooth_grad hξ k i).d0.tmul (hY k).d2)).add
    (isSmooth_sum _ fun k _ => ((isSmooth_force hϑ hξ k).dir _).tmul (hY k).d0)

theorem isSmooth_coef {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ : Fin 2 → Jet τ}
    (hξ : ∀ i, IsSmooth (ξ i)) (k : Fin 3) (i j : Fin 2) : IsSmooth (coef d ϑ ξ k i j) := by
  have hg := fun i j => isSmooth_grad (d := d) hξ i j
  unfold coef
  split_ifs
  · exact ((hg i j).d0.add (hg j i).d0).add (isSmooth_sum _ fun l _ => (hg l i).d0.tmul (hg l j).d0)
  · exact (hg i j).d1.add (isSmooth_sum _ fun l _ => (hg l i).d0.tmul (hg l j).d1)
  · exact ((hg i j).d2.add (isSmooth_sum _ fun l _ => (hg l i).d0.tmul (hg l j).d2)).add
      (((isSmooth_force hϑ hξ j).dir _).add (isSmooth_sum _ fun l _ =>
        ((isSmooth_force hϑ hξ l).dir _).tmul (hg l j).d0))

theorem curlT_step {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ Y : Fin 2 → Jet τ} {g q : Fin 2 → TF τ}
    (hξ : ∀ i, IsSmooth (ξ i)) (hY : ∀ i, IsSmooth (Y i)) (hg : ∀ i, IsSmooth (g i))
    (hq : ∀ i, IsSmooth (q i)) (h : ∀ i, linE d ϑ ξ Y i + q i = -g i)
    (hc : curlT d (presE d ϑ ξ g) = 0) (hcq : curlT d q = 0) :
    curlT d (presE d ϑ (ξ + Y) (newG d Y)) = 0 := by
  set φ := ∑ k, force ϑ ξ k ⋆ d0 (Y k) with hφ
  have hφs : IsSmooth φ := isSmooth_sum _ fun k _ => (isSmooth_force hϑ hξ k).tmul (hY k).d0
  have hP := fun i => isSmooth_presE (d := d) hϑ hξ hg i
  have h1 : ∀ e i, dir e (presE d ϑ (ξ + Y) (newG d Y) i) =
      dir e (presE d ϑ ξ g i) + dir e (dir (d i) φ) + dir e (q i) := fun e i => by
    rw [presE_step hϑ hξ hY h i, dir_add ((hP i).add (hφs.dir _)) (hq i),
      dir_add (hP i) (hφs.dir _)]
  rw [curlT] at hc hcq ⊢
  rw [h1, h1, dir_comm hφs (d 0) (d 1)]
  have h2 : ∀ a b c a' c' : TF τ, a - a' = 0 → c - c' = 0 → a + b + c - (a' + b + c') = 0 := by
    intro a b c a' c' h3 h4
    rw [sub_eq_zero.mp h3, sub_eq_zero.mp h4, sub_self]
  exact h2 _ _ _ _ _ hc hcq

/-- The constant in the bound for the correction. -/
noncomputable def stepConst (K p : ℝ≥0) : ℝ≥0 := 26568 * K * (sobConst + 1) * p ^ 3

/-- **The Newton step.** -/
theorem newton_step (h1 : τ ≤ 1) {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ₀ : Fin 2 → Jet τ}
    (e : TH τ ≃L[ℝ] TH τ) (he : (e : TH τ →L[ℝ] TH τ) = opOf hτ d (coef d ϑ ξ₀)) {K p δ : ℝ≥0}
    (hK : ‖(e.symm : TH τ →L[ℝ] TH τ)‖₊ ≤ K) (hK1 : 1 ≤ K) (hp : 1 ≤ p) (hδ : δ ≤ 1)
    (hsmall : 1344 * K * p * δ ≤ 1) (h₀ : ∀ i j, ‖grad d ξ₀ i j‖₊ ≤ p)
    (h₀' : ∀ i j, ‖dir (d i) (force ϑ ξ₀ j)‖₊ ≤ p) {s : NState τ} (hs : s.Valid hτ d ϑ)
    {ρ ρ' σ N : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hρ : ρ' + 4 * σ ≤ ρ) (hN : ∀ i, ‖d i‖₊ ≤ N)
    (hn : ∀ i j, near ρ (grad d s.ξ i j) (grad d ξ₀ i j) ≤ δ)
    (hn' : ∀ i j, near ρ (dir (d i) (force ϑ s.ξ j)) (dir (d i) (force ϑ ξ₀ j)) ≤ δ) :
    ∃ (Y : Fin 2 → Jet τ) (s' : NState τ), s'.Valid hτ d ϑ ∧ s'.ξ = s.ξ + Y ∧
      (∀ i, IsSmooth (Y i)) ∧ (∀ i, Y i ∈ nullJets hτ) ∧
      (∀ i, anorm ρ' (Y i) ≤ (stepConst K p * σ⁻¹ ^ 3 : ℝ≥0) * s.err ρ) ∧
      (∀ i j, anorm ρ' (grad d Y i j) ≤ (N * stepConst K p * σ⁻¹ ^ 4 : ℝ≥0) * s.err ρ) ∧
      s'.err ρ' ≤ (28 * N * stepConst K p ^ 2 * σ⁻¹ ^ 7 : ℝ≥0) * s.err ρ ^ 2 := by
  obtain ⟨sξ, rξ, sg, sr, nr, hc, hdet⟩ := hs
  set P : ℝ≥0∞ := 2 * (p : ℝ≥0∞) with hP
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hP1 : 1 ≤ P := hp'.trans (by rw [hP, two_mul]; exact le_self_add)
  have hδ' : (δ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hδ
  set E := s.err ρ with hE
  have h₀e : ∀ i j, ‖grad d ξ₀ i j‖ₑ ≤ p := fun i j => by
    rw [enorm_eq_nnnorm]; exact_mod_cast h₀ i j
  have h₀e' : ∀ i j, ‖dir (d i) (force ϑ ξ₀ j)‖ₑ ≤ p := fun i j => by
    rw [enorm_eq_nnnorm]; exact_mod_cast h₀' i j
  have bg : ∀ i j, anorm ρ (grad d s.ξ i j) ≤ P := fun i j =>
    (anorm_le_near_add ρ (isSmooth_grad sξ i j) _).trans
      ((add_le_add ((hn i j).trans (hδ'.trans hp')) (h₀e i j)).trans (two_mul _).ge)
  have bf : ∀ i j, anorm ρ (dir (d i) (force ϑ s.ξ j)) ≤ P := fun i j =>
    (anorm_le_near_add ρ ((isSmooth_force hϑ sξ j).dir _) _).trans
      ((add_le_add ((hn' i j).trans (hδ'.trans hp')) (h₀e' i j)).trans (two_mul _).ge)
  set R := actF d s.ξ s.r with hR
  have sR : ∀ i, IsSmooth (R i) := isSmooth_actF sξ sr
  have bR : ∀ i, anorm ρ (R i) ≤ 9 * P * E := anorm_actF_le sξ sr hP1 bg (s.r_le ρ)
  set G : Fin 2 → TF τ := fun i => linE d ϑ s.ξ R i - s.g i with hG
  have sG : ∀ i, IsSmooth (G i) := fun i => (isSmooth_linE hϑ sξ sR i).sub (sg i)
  have hEP : E ≤ P ^ 2 * E := le_mul_of_one_le_left zero_le (one_le_pow₀ hP1)
  have bG : ∀ i, anorm ρ (G i) ≤ 46 * P ^ 2 * E := fun i => by
    refine (anorm_sub_le ρ (isSmooth_linE hϑ sξ sR i) (sg i)).trans ?_
    calc _ ≤ 5 * P * (9 * P * E) + P ^ 2 * E :=
          add_le_add (anorm_linE_le hϑ sξ sR hP1 bg bf bR i) ((s.g_le ρ i).trans hEP)
      _ = _ := by ring
  have bGs : ∑ i, anorm ρ (G i) ≤ 92 * P ^ 2 * E := by
    rw [Fin.sum_univ_two]
    calc _ ≤ 46 * P ^ 2 * E + 46 * P ^ 2 * E := add_le_add (bG 0) (bG 1)
      _ = _ := by ring
  have hη : ∀ k i j, orbitNorm ρ (fun v => shift v (coef d ϑ s.ξ k i j) - coef d ϑ ξ₀ k i j) ≤
      ((14 * p * δ : ℝ≥0) : ℝ≥0∞) := fun k i j => by
    push_cast
    exact near_coef_le hϑ sξ hp' hδ' h₀e h₀e' hn hn' k i j
  obtain ⟨w, q, sw, sq, nw, heq, hdiv, hcurl, bw⟩ := exists_field_solution hτ d h1
    (isSmooth_coef hϑ sξ) e he hK hη (by
      calc 96 * K * (14 * p * δ) = 1344 * K * p * δ := by ring
        _ ≤ 1 := hsmall) hσ hσ1 (ρ' := ρ' + σ) (ρ := ρ) (by
      calc ρ' + σ + 3 * σ = ρ' + 4 * σ := by ring
        _ ≤ ρ := hρ) sG
  set v : Fin 2 → Jet τ := w - s.r with hv
  have sv : ∀ i, IsSmooth (v i) := fun i => (sw i).sub (sr i)
  set Y := actF d s.ξ v with hY
  have sY : ∀ i, IsSmooth (Y i) := isSmooth_actF sξ sv
  have hlin : ∀ i, linE d ϑ s.ξ Y i + q i = -s.g i := fun i => by
    have h2 : linE d ϑ s.ξ (actF d s.ξ w) i + q i = G i := by
      rw [linE_actF]; exact heq i
    rw [hY, hv, linE_actF_sub, eq_sub_of_add_eq h2, hG]
    simp only
    rw [← hR]; abel
  have hdv : divJ d v = -divJ d s.r := by
    have h2 : divJ d v = divJ d w - divJ d s.r := by
      simp only [divJ, hv, Pi.sub_apply, dir_sub (sw 0) (sr 0), dir_sub (sw 1) (sr 1)]
      abel
    rw [h2, show divJ d w = 0 from hdiv, zero_sub]
  -- sizes
  set κ : ℝ≥0 := K * (sobConst + 1) * σ⁻¹ ^ 3 with hκ
  have hκ1 : 1 ≤ κ := by
    have a1 : 1 ≤ sobConst + 1 := le_add_self
    have a2 : 1 ≤ σ⁻¹ ^ 3 := one_le_pow₀ ((one_le_inv₀ hσ).mpr hσ1)
    calc (1 : ℝ≥0) = 1 * 1 * 1 := by norm_num
      _ ≤ K * (sobConst + 1) * σ⁻¹ ^ 3 := by gcongr
  have hκ' : (1 : ℝ≥0∞) ≤ κ := by exact_mod_cast hκ1
  have hκ4 : 4 * K * sobConst * σ⁻¹ ^ 3 ≤ 4 * κ :=
    calc 4 * K * sobConst * σ⁻¹ ^ 3 = 4 * (K * sobConst * σ⁻¹ ^ 3) := by ring
      _ ≤ 4 * (K * (sobConst + 1) * σ⁻¹ ^ 3) := by gcongr; exact le_self_add
  have hρσ : ρ' + σ ≤ ρ := le_trans (by
    gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)) hρ
  have brσ : ∀ i, anorm (ρ' + σ) (s.r i) ≤ E := fun i => (anorm_mono hρσ _).trans (s.r_le ρ i)
  have bv : ∀ i, anorm (ρ' + σ) (v i) ≤ 369 * κ * P ^ 2 * E := fun i => by
    refine (anorm_sub_le _ (sw i) (sr i)).trans ?_
    calc _ ≤ ((4 * K * sobConst * σ⁻¹ ^ 3 : ℝ≥0) : ℝ≥0∞) * (92 * P ^ 2 * E) +
          κ * (P ^ 2 * E) := add_le_add ((bw i).trans (mul_le_mul' le_rfl bGs))
            (((brσ i).trans hEP).trans (le_mul_of_one_le_left zero_le hκ'))
      _ ≤ ((4 * κ : ℝ≥0) : ℝ≥0∞) * (92 * P ^ 2 * E) + κ * (P ^ 2 * E) :=
          add_le_add (mul_le_mul' (ENNReal.coe_le_coe.mpr hκ4) le_rfl) le_rfl
      _ = _ := by push_cast; ring
  have bgσ : ∀ i j, anorm (ρ' + σ) (grad d s.ξ i j) ≤ P := fun i j =>
    (anorm_mono hρσ _).trans (bg i j)
  set B : ℝ≥0∞ := (stepConst K p * σ⁻¹ ^ 3 : ℝ≥0) * E with hB
  have hBeq : 9 * P * (369 * κ * P ^ 2 * E) = B := by
    rw [hB, stepConst, hP, hκ]; push_cast; ring
  have bY : ∀ i, anorm (ρ' + σ) (Y i) ≤ B := fun i =>
    (anorm_actF_le sξ sv hP1 bgσ bv i).trans hBeq.le
  have hVB : 369 * κ * P ^ 2 * E ≤ B := by
    rw [← hBeq]
    refine le_mul_of_one_le_left zero_le ?_
    calc (1 : ℝ≥0∞) = 1 * 1 := by norm_num
      _ ≤ 9 * P := by gcongr; norm_num
  have hEB : E ≤ B := by
    refine le_trans ?_ hVB
    calc E ≤ κ * (P ^ 2 * E) := hEP.trans (le_mul_of_one_le_left zero_le hκ')
      _ = 1 * κ * P ^ 2 * E := by ring
      _ ≤ _ := by gcongr; norm_num
  set W : ℝ≥0∞ := ((N * σ⁻¹ : ℝ≥0) : ℝ≥0∞) * B with hW
  have hNd : ∀ j, ((‖d j‖₊ / σ : ℝ≥0) : ℝ≥0∞) ≤ ((N * σ⁻¹ : ℝ≥0) : ℝ≥0∞) := fun j => by
    rw [div_eq_mul_inv]
    exact_mod_cast mul_le_mul' (hN j) le_rfl
  have bdY : ∀ i j, anorm ρ' (grad d Y i j) ≤ W := fun i j =>
    (anorm_dir_le hσ le_rfl (sY i) (d j)).trans (mul_le_mul' (hNd j) (bY i))
  have bdr : anorm ρ' (divJ d s.r) ≤ 2 * W := by
    refine (anorm_add_le ρ' ((sr 0).dir _) ((sr 1).dir _)).trans ?_
    rw [two_mul]
    exact add_le_add
      ((anorm_dir_le hσ le_rfl (sr 0) (d 0)).trans (mul_le_mul' (hNd 0) ((brσ 0).trans hEB)))
      ((anorm_dir_le hσ le_rfl (sr 1) (d 1)).trans (mul_le_mul' (hNd 1) ((brσ 1).trans hEB)))
  have bY' : ∀ i, anorm ρ' (Y i) ≤ B := fun i => (anorm_mono le_self_add _).trans (bY i)
  have bv' : ∀ i, anorm ρ' (v i) ≤ B := fun i =>
    (anorm_mono le_self_add _).trans ((bv i).trans hVB)
  have nv : ∀ i, v i ∈ nullJets hτ := fun i => (nullJets hτ).sub_mem (nw i) (nr i)
  have nY : ∀ i, Y i ∈ nullJets hτ := fun i =>
    (nullJets hτ).add_mem (nv i) ((nullJets hτ).sum_mem fun j _ =>
      jmul_mem_nullJets (dir_mem_realJets (sξ i) (rξ i) (d j)) (nv j))
  have rY : ∀ i, Y i ∈ realJets hτ := fun i => (nY i).1
  have hdr : divJ d s.r ∈ realJets hτ := (realJets hτ).add_mem
    (dir_mem_realJets (sr 0) (nr 0).1 _) (dir_mem_realJets (sr 1) (nr 1).1 _)
  refine ⟨Y, ⟨s.ξ + Y, newG d Y, newR d s.r v Y⟩, ⟨fun i => (sξ i).add (sY i),
    fun i => (realJets hτ).add_mem (rξ i) (rY i), isSmooth_newG sY, isSmooth_newR sr sv sY,
    fun i => ?_, curlT_step hϑ sξ sY sg sq hlin hc hcurl, jacE_step sξ sr sv hdet hdv⟩, rfl, sY, nY,
    bY', fun i j => (bdY i j).trans (le_of_eq ?_), ?_⟩
  · refine (nullJets hτ).add_mem (jmul_mem_nullJets hdr (nv i)) ((nullJets hτ).smul_mem _ ?_)
    split_ifs
    · exact (nullJets hτ).sub_mem (jmul_mem_nullJets (dir_mem_realJets (sY 1) (rY 1) _) (nY 0))
        (jmul_mem_nullJets (dir_mem_realJets (sY 0) (rY 0) _) (nY 1))
    · exact (nullJets hτ).sub_mem (jmul_mem_nullJets (dir_mem_realJets (sY 0) (rY 0) _) (nY 1))
        (jmul_mem_nullJets (dir_mem_realJets (sY 1) (rY 1) _) (nY 0))
  · rw [hW, hB]; push_cast; ring
  · have b1 := anorm_newG_le sY bY' bdY
    have b2 := anorm_newR_le sr sv sY bv' bY' bdY bdr
    rw [NState.err, Fin.sum_univ_two, Fin.sum_univ_two]
    calc _ ≤ (2 * (W * B) + 2 * (W * B)) + (12 * (W * B) + 12 * (W * B)) :=
          add_le_add (add_le_add (b1 0) (b1 1)) (add_le_add (b2 0) (b2 1))
      _ = _ := by rw [hW, hB]; push_cast; ring

end TruthMines.BoussinesqPlaneBlowup
