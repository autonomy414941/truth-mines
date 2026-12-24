import TruthMines.BoussinesqPlaneBlowup.ImproveJet

/-!
# Identities for the oscillation of a wave

Let `ξ` be the displacement of a wave of frequency `N` with label covector `n`, and `Z` its
derivative in the phase. The two equations of the flow express, up to a factor `N⁻¹`, the cross
product of `Z` with the stretched vector `T = n^⊥ + ∂_⊥ ξ` and the radial expression
`T · Z'' - T'' · Z - β Z₁` by derivatives of `ξ` in the labels.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup.Improve

variable {τ : ℝ} {n : Fin 2 → ℝ} {ξ : Fin 2 → Jet τ}

theorem tmul_comm (f g : TF τ) : f ⋆ g = g ⋆ f := TF.ext fun t x => by
  rw [ev_mul, ev_mul, mul_comm]

theorem jmul_comm (f g : Jet τ) : jmul τ f g = jmul τ g f := by
  refine Jet.ext ?_ ?_ ?_
  · rw [d0_jmul, d0_jmul, tmul_comm]
  · rw [d1_jmul, d1_jmul, tmul_comm (d1 f), tmul_comm (d0 f), add_comm]
  · rw [d2_jmul, d2_jmul, tmul_comm (d2 f), tmul_comm (d0 f), tmul_comm (d1 f)]; abel

/-- The part of a field that oscillates in the phase. -/
noncomputable def osc (f : TF τ) : TF τ := f - zmean τ f

/-- The part of a jet that oscillates in the phase. -/
noncomputable def oscJ (f : Jet τ) : Jet τ := f - zmeanJ τ f

/-- The cross product of `T = n^⊥ + t` and `u`. -/
noncomputable def crossJ (n : Fin 2 → ℝ) (t u : Fin 2 → Jet τ) : Jet τ :=
  aJ (-n 1) (t 0) (u 1) - aJ (n 0) (t 1) (u 0)

/-- The radial expression `T · u'' - T'' · u - β u₁` with `T = n^⊥ + t`. -/
noncomputable def rad (n : Fin 2 → ℝ) (t : Fin 2 → Jet τ) (β : TF τ) (u : Fin 2 → Jet τ) : TF τ :=
  aT (-n 1) (d0 (t 0)) (d2 (u 0)) + aT (n 0) (d0 (t 1)) (d2 (u 1)) -
    (d2 (t 0) ⋆ d0 (u 0) + d2 (t 1) ⋆ d0 (u 1)) - β ⋆ d0 (u 1)

/-- The Jacobian determinant minus one, formed with the derivatives in the labels only. -/
noncomputable def slowJac (ξ : Fin 2 → Jet τ) : Jet τ :=
  dir (ax 0) (ξ 0) + dir (ax 1) (ξ 1) + jmul τ (dir (ax 0) (ξ 0)) (dir (ax 1) (ξ 1)) -
    jmul τ (dir (ax 1) (ξ 0)) (dir (ax 0) (ξ 1))

/-- The expression `Σ (T_i ∂_z G_i - Z_i ∂_⊥ G_i)`. -/
noncomputable def fastE (n : Fin 2 → ℝ) (ξ : Fin 2 → Jet τ) (G : Fin 2 → TF τ) : TF τ :=
  aT (-n 1) (d0 (dir (perp n) (ξ 0))) (dir (ax 2) (G 0)) +
    aT (n 0) (d0 (dir (perp n) (ξ 1))) (dir (ax 2) (G 1)) -
    (dir (perp n) (G 0) ⋆ d0 (dir (ax 2) (ξ 0)) + dir (perp n) (G 1) ⋆ d0 (dir (ax 2) (ξ 1)))

/-- The curl of `Fᵀ G`, formed with the derivatives in the labels only. -/
noncomputable def slowW (ξ : Fin 2 → Jet τ) (G : Fin 2 → TF τ) : TF τ :=
  dir (ax 1) (G 0) - dir (ax 0) (G 1) +
    ((d0 (dir (ax 0) (ξ 0)) ⋆ dir (ax 1) (G 0) + d0 (dir (ax 0) (ξ 1)) ⋆ dir (ax 1) (G 1)) -
      (d0 (dir (ax 1) (ξ 0)) ⋆ dir (ax 0) (G 0) + d0 (dir (ax 1) (ξ 1)) ⋆ dir (ax 0) (G 1)))

/-- A jet whose field vanishes is zero. -/
theorem eq_zero_of_real {hτ : 0 < τ} {a : Jet τ} (ha : a ∈ realJets hτ) (h : d0 a = 0) : a = 0 := by
  have key : ∀ {u v : C(Time τ, WaveField)}, IsTimeDeriv hτ u v → u = 0 → v = 0 := by
    intro u v huv hu
    refine ContinuousMap.ext fun t => ?_
    have h1 := huv t t.2
    have h2 : lift hτ u = fun _ => 0 := by rw [hu]; rfl
    rw [h2, lift_coe] at h1
    exact ((uniqueDiffOn_Icc hτ) t t.2).eq_deriv _ h1 (hasDerivWithinAt_const _ _ _)
  have h1 : d1 a = 0 := key ha.1 h
  exact Jet.ext h h1 (key ha.2 h1)

theorem grad_waveDir (N : ℝ) (n : Fin 2 → ℝ) (ξ : Fin 2 → Jet τ) (i : Fin 2) :
    grad (waveDir N n) ξ i 0 = dir (ax 0) (ξ i) + (N * n 0) • dir (ax 2) (ξ i) ∧
      grad (waveDir N n) ξ i 1 = dir (ax 1) (ξ i) + (N * n 1) • dir (ax 2) (ξ i) :=
  ⟨dir_waveDir N n 0 (ξ i), dir_waveDir N n 1 (ξ i)⟩

/-- **The cross product of `T` and the oscillation**, by the volume constraint. -/
theorem smul_crossJ {hτ : 0 < τ} {N : ℝ} (hs : ∀ i, IsSmooth (ξ i)) (hr : ∀ i, ξ i ∈ realJets hτ)
    (hJ : jacE (waveDir N n) ξ = 0) :
    N • crossJ n (fun i => dir (perp n) (ξ i)) (fun i => dir (ax 2) (ξ i)) = slowJac ξ := by
  have hd : ∀ i e, dir e (ξ i) ∈ realJets hτ := fun i e => dir_mem_realJets (hs i) (hr i) e
  have hmem : slowJac ξ - N • crossJ n (fun i => dir (perp n) (ξ i)) (fun i => dir (ax 2) (ξ i)) ∈
      realJets hτ := by
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (hd _ _) (hd _ _)) (jmul_mem_realJets (hd _ _) (hd _ _)))
      (jmul_mem_realJets (hd _ _) (hd _ _)))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)) <;>
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hd _ _))
      (jmul_mem_realJets (hd _ _) (hd _ _))
  have h0 : d0 (slowJac ξ -
      N • crossJ n (fun i => dir (perp n) (ξ i)) (fun i => dir (ax 2) (ξ i))) = 0 := by
    rw [← hJ]
    refine TF.ext fun t x => ?_
    simp only [jacE, grad_waveDir, slowJac, crossJ, aJ, dir_perp, d0_add, d0_sub, d0_smul, d0_jmul,
      ev_add, ev_sub, ev_smul, ev_mul]
    ring
  exact (sub_eq_zero.mp (eq_zero_of_real hmem h0)).symm

/-- **The curl equation** in terms of derivatives in the labels and in the phase. -/
theorem curl_eq {N : ℝ} (hs : ∀ i, IsSmooth (ξ i)) {φ : Fin 2 → TF τ} (hφ : ∀ i, IsSmooth (φ i)) :
    curlT (waveDir N n) (presE (waveDir N n) φ ξ 0) =
      N • fastE n ξ (force φ ξ) - slowW ξ (force φ ξ) := by
  set G := force φ ξ with hG
  have hGs : ∀ i, IsSmooth (G i) := isSmooth_force hφ hs
  have hg : ∀ i j, IsSmooth (d0 (grad (waveDir N n) ξ i j)) := fun i j => (isSmooth_grad hs i j).d0
  have hp : ∀ i, presE (waveDir N n) φ ξ 0 i = G i +
      (d0 (grad (waveDir N n) ξ 0 i) ⋆ G 0 + d0 (grad (waveDir N n) ξ 1 i) ⋆ G 1) := fun i => by
    rw [presE, Fin.sum_univ_two, Pi.zero_apply, add_zero]
  have hdp : ∀ i e, dir e (presE (waveDir N n) φ ξ 0 i) = dir e (G i) +
      ((d0 (dir e (grad (waveDir N n) ξ 0 i)) ⋆ G 0 + d0 (grad (waveDir N n) ξ 0 i) ⋆ dir e (G 0)) +
        (d0 (dir e (grad (waveDir N n) ξ 1 i)) ⋆ G 1 +
          d0 (grad (waveDir N n) ξ 1 i) ⋆ dir e (G 1))) := fun i e => by
    rw [hp, dir_add (hGs i) (((hg 0 i).tmul (hGs 0)).add ((hg 1 i).tmul (hGs 1))),
      dir_add ((hg 0 i).tmul (hGs 0)) ((hg 1 i).tmul (hGs 1)), dir_tmul (hg 0 i) (hGs 0),
      dir_tmul (hg 1 i) (hGs 1), dir_d0 (isSmooth_grad hs 0 i), dir_d0 (isSmooth_grad hs 1 i)]
  have hc : ∀ i, dir (waveDir N n 0) (grad (waveDir N n) ξ i 1) =
      dir (waveDir N n 1) (grad (waveDir N n) ξ i 0) := fun i => dir_comm (hs i) _ _
  have hw : ∀ x : TF τ, dir (waveDir N n 0) x = dir (ax 0) x + (N * n 0) • dir (ax 2) x ∧
      dir (waveDir N n 1) x = dir (ax 1) x + (N * n 1) • dir (ax 2) x := fun x =>
    ⟨dir_waveDir N n 0 x, dir_waveDir N n 1 x⟩
  rw [curlT, hdp, hdp, hc, hc]
  refine TF.ext fun t x => ?_
  simp only [grad_waveDir, hw, fastE, slowW, aT, dir_perp, d0_add, d0_smul, ev_add, ev_sub, ev_smul,
    ev_mul]
  ring

/-- The buoyancy in the second component plus an artificial force. -/
noncomputable def totalForce (ϑ : TF τ) (f : Fin 2 → TF τ) (i : Fin 2) : TF τ :=
  (if i = 1 then ϑ else 0) + f i

theorem isSmooth_totalForce {ϑ : TF τ} {f : Fin 2 → TF τ} (hϑ : IsSmooth ϑ)
    (hf : ∀ i, IsSmooth (f i)) (i : Fin 2) : IsSmooth (totalForce ϑ f i) := by
  unfold totalForce
  split_ifs
  exacts [hϑ.add (hf i), isSmooth_zero.add (hf i)]

/-- The terms with the artificial force. -/
noncomputable def forceF (n : Fin 2 → ℝ) (ξ : Fin 2 → Jet τ) (f : Fin 2 → TF τ) : TF τ :=
  aT (-n 1) (d0 (dir (perp n) (ξ 0))) (dir (ax 2) (f 0)) +
    aT (n 0) (d0 (dir (perp n) (ξ 1))) (dir (ax 2) (f 1)) -
    (d0 (dir (ax 2) (ξ 0)) ⋆ dir (perp n) (f 0) + d0 (dir (ax 2) (ξ 1)) ⋆ dir (perp n) (f 1))

/-- The derivative of the acceleration in the phase does not see the buoyancy. -/
theorem dir_force_phase (hs : ∀ i, IsSmooth (ξ i)) {ϑ : TF τ} (hϑ : IsSmooth ϑ) (hF : Flat ϑ)
    {f : Fin 2 → TF τ} (hf : ∀ i, IsSmooth (f i)) (i : Fin 2) :
    dir (ax 2) (force (totalForce ϑ f) ξ i) = dir (ax 2) (f i) - d2 (dir (ax 2) (ξ i)) := by
  rw [force, dir_sub (isSmooth_totalForce hϑ hf i) (hs i).d2, dir_d2 (hs i)]
  congr 1
  unfold totalForce
  split_ifs
  · rw [dir_add hϑ (hf i), hF.dir_ax_two, zero_add]
  · rw [zero_add]

/-- **The radial expression of the oscillation.** -/
theorem rad_eq (hs : ∀ i, IsSmooth (ξ i)) {ϑ : TF τ} (hϑ : IsSmooth ϑ) (hF : Flat ϑ)
    {f : Fin 2 → TF τ} (hf : ∀ i, IsSmooth (f i)) :
    rad n (fun i => dir (perp n) (ξ i)) (-dir (perp n) ϑ) (fun i => dir (ax 2) (ξ i)) =
      forceF n ξ f - fastE n ξ (force (totalForce ϑ f) ξ) := by
  have h0 : dir (perp n) (force (totalForce ϑ f) ξ 0) =
      dir (perp n) (f 0) - d2 (dir (perp n) (ξ 0)) := by
    rw [force, dir_sub (isSmooth_totalForce hϑ hf 0) (hs 0).d2, dir_d2 (hs 0)]
    simp [totalForce]
  have h1 : dir (perp n) (force (totalForce ϑ f) ξ 1) =
      dir (perp n) ϑ + dir (perp n) (f 1) - d2 (dir (perp n) (ξ 1)) := by
    rw [force, dir_sub (isSmooth_totalForce hϑ hf 1) (hs 1).d2, dir_d2 (hs 1)]
    simp only [totalForce, ite_true]
    rw [dir_add hϑ (hf 1)]
  refine TF.ext fun t x => ?_
  simp only [rad, forceF, fastE, dir_force_phase hs hϑ hF hf, h0, h1, aT, ev_add, ev_sub, ev_smul,
    ev_mul, ev_neg]
  ring

section Means

theorem isSmooth_osc {f : TF τ} (hf : IsSmooth f) : IsSmooth (osc f) := hf.sub hf.zmean

theorem zmean_phase_d0 {x : Jet τ} (hx : IsSmooth x) : zmean τ (d0 (dir (ax 2) x)) = 0 := by
  rw [← dir_d0 hx, zmean_dir_ax_two hx.d0]

theorem zmeanJ_phase {x : Jet τ} (hx : IsSmooth x) : zmeanJ τ (dir (ax 2) x) = 0 := by
  refine Jet.ext ?_ ?_ ?_
  · rw [d0_zmeanJ, zmean_phase_d0 hx, map_zero]
  · rw [d1_zmeanJ, ← dir_d1 hx, zmean_dir_ax_two hx.d1, map_zero]
  · rw [d2_zmeanJ, ← dir_d2 hx, zmean_dir_ax_two hx.d2, map_zero]

theorem zmean_mul_osc {f g : TF τ} (hg : zmean τ g = 0) :
    zmean τ (f ⋆ g) = zmean τ (osc f ⋆ g) := by
  have h : f ⋆ g = osc f ⋆ g + g ⋆ zmean τ f := TF.ext fun t x => by
    rw [osc, ev_add, ev_mul, ev_mul, ev_mul, ev_sub]; ring
  rw [h, map_add, zmean_tmul_flat g (flat_zmean f), hg, map_zero, zero_apply, add_zero]

theorem zmeanJ_jmul_osc {f g : Jet τ} (hg : zmeanJ τ g = 0) :
    zmeanJ τ (jmul τ f g) = zmeanJ τ (jmul τ (oscJ f) g) := by
  have g0 : zmean τ (d0 g) = 0 := by rw [← d0_zmeanJ, hg, map_zero]
  have g1 : zmean τ (d1 g) = 0 := by rw [← d1_zmeanJ, hg, map_zero]
  have g2 : zmean τ (d2 g) = 0 := by rw [← d2_zmeanJ, hg, map_zero]
  have e0 : d0 (oscJ f) = osc (d0 f) := by rw [oscJ, d0_sub, d0_zmeanJ, osc]
  have e1 : d1 (oscJ f) = osc (d1 f) := by rw [oscJ, d1_sub, d1_zmeanJ, osc]
  have e2 : d2 (oscJ f) = osc (d2 f) := by rw [oscJ, d2_sub, d2_zmeanJ, osc]
  have ha : ∀ x y : TF τ, zmean τ (x + y) = zmean τ x + zmean τ y := fun x y => map_add _ x y
  have hc : ∀ (c : ℝ) (x : TF τ), zmean τ (c • x) = c • zmean τ x := fun c x => map_smul _ c x
  refine Jet.ext ?_ ?_ ?_
  · rw [d0_zmeanJ, d0_zmeanJ, d0_jmul, d0_jmul, zmean_mul_osc g0, e0]
  · rw [d1_zmeanJ, d1_zmeanJ, d1_jmul, d1_jmul, ha, ha, zmean_mul_osc g0, zmean_mul_osc g1, e0, e1]
  · rw [d2_zmeanJ, d2_zmeanJ, d2_jmul, d2_jmul, ha, ha, hc, ha, ha, hc, zmean_mul_osc g0,
      zmean_mul_osc g1, zmean_mul_osc g2, e0, e1, e2]

/-- **The mean of the cross product.** -/
theorem zmeanJ_crossJ (hs : ∀ i, IsSmooth (ξ i)) (t : Fin 2 → Jet τ) :
    zmeanJ τ (crossJ n t (fun i => dir (ax 2) (ξ i))) =
      zmeanJ τ (jmul τ (oscJ (t 0)) (dir (ax 2) (ξ 1)) -
        jmul τ (oscJ (t 1)) (dir (ax 2) (ξ 0))) := by
  have h0 := zmeanJ_phase (hs 0)
  have h1 := zmeanJ_phase (hs 1)
  rw [crossJ, aJ, aJ, map_sub, map_add, map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero,
    zero_add, zero_add, zmeanJ_jmul_osc h0, zmeanJ_jmul_osc h1, map_sub]

/-- **The mean of the fast expression.** -/
theorem zmean_fastE (hs : ∀ i, IsSmooth (ξ i)) {G : Fin 2 → TF τ} (hG : ∀ i, IsSmooth (G i)) :
    zmean τ (fastE n ξ G) = -zmean τ (dir (perp n)
      (osc (G 0) ⋆ d0 (dir (ax 2) (ξ 0)) + osc (G 1) ⋆ d0 (dir (ax 2) (ξ 1)))) := by
  have ht : ∀ i, IsSmooth (d0 (dir (perp n) (ξ i))) := fun i => ((hs i).dir _).d0
  have hZ : ∀ i, IsSmooth (d0 (dir (ax 2) (ξ i))) := fun i => ((hs i).dir _).d0
  have hA : ∀ c i, IsSmooth (aT c (d0 (dir (perp n) (ξ i))) (G i)) := fun c i =>
    ((hG i).smul c).add ((ht i).tmul (hG i))
  have hdA : ∀ c i, dir (ax 2) (aT c (d0 (dir (perp n) (ξ i))) (G i)) = c • dir (ax 2) (G i) +
      (dir (perp n) (d0 (dir (ax 2) (ξ i))) ⋆ G i + d0 (dir (perp n) (ξ i)) ⋆ dir (ax 2) (G i)) :=
    fun c i => by
      rw [aT, dir_add ((hG i).smul c) ((ht i).tmul (hG i)), dir_smul c (hG i),
        dir_tmul (ht i) (hG i), dir_d0 ((hs i).dir _), dir_comm (hs i), dir_d0 ((hs i).dir _)]
  have e : fastE n ξ G = dir (ax 2) (aT (-n 1) (d0 (dir (perp n) (ξ 0))) (G 0) +
      aT (n 0) (d0 (dir (perp n) (ξ 1))) (G 1)) -
      dir (perp n) (G 0 ⋆ d0 (dir (ax 2) (ξ 0)) + G 1 ⋆ d0 (dir (ax 2) (ξ 1))) := by
    rw [dir_add (hA _ 0) (hA _ 1), hdA, hdA, dir_add ((hG 0).tmul (hZ 0)) ((hG 1).tmul (hZ 1)),
      dir_tmul (hG 0) (hZ 0), dir_tmul (hG 1) (hZ 1)]
    refine TF.ext fun t x => ?_
    simp only [fastE, aT, ev_add, ev_sub, ev_smul, ev_mul]
    ring
  have ho : ∀ i, IsSmooth (osc (G i)) := fun i => isSmooth_osc (hG i)
  have h0 := zmean_phase_d0 (hs 0)
  have h1 := zmean_phase_d0 (hs 1)
  rw [e, map_sub, zmean_dir_ax_two ((hA _ 0).add (hA _ 1)), zero_sub,
    ← dir_zmean (((hG 0).tmul (hZ 0)).add ((hG 1).tmul (hZ 1))),
    ← dir_zmean (((ho 0).tmul (hZ 0)).add ((ho 1).tmul (hZ 1))), map_add, map_add,
    zmean_mul_osc h0, zmean_mul_osc h1]

end Means

/-- The cross product of `T` and the oscillation gains a factor `N⁻¹`. -/
theorem crossJ_split {hτ : 0 < τ} {N : ℝ} (hN : 0 < N) (hs : ∀ i, IsSmooth (ξ i))
    (hr : ∀ i, ξ i ∈ realJets hτ) (hJ : jacE (waveDir N n) ξ = 0) :
    crossJ n (fun i => dir (perp n) (ξ i)) (fun i => dir (ax 2) (ξ i)) =
      N⁻¹ • oscJ (slowJac ξ) + zmeanJ τ (jmul τ (oscJ (dir (perp n) (ξ 0))) (dir (ax 2) (ξ 1)) -
        jmul τ (oscJ (dir (perp n) (ξ 1))) (dir (ax 2) (ξ 0))) := by
  have h := zmeanJ_crossJ (n := n) hs fun i => dir (perp n) (ξ i)
  beta_reduce at h
  rw [← smul_crossJ hs hr hJ, ← h, oscJ, map_smul, ← smul_sub, smul_smul, inv_mul_cancel₀ hN.ne',
    one_smul, sub_add_cancel]

/-- The radial expression of the oscillation, up to the artificial force, gains a factor `N⁻¹`. -/
theorem rad_split {N : ℝ} (hN : 0 < N) (hs : ∀ i, IsSmooth (ξ i)) {ϑ : TF τ} (hϑ : IsSmooth ϑ)
    (hF : Flat ϑ) {f : Fin 2 → TF τ} (hf : ∀ i, IsSmooth (f i))
    (hc : curlT (waveDir N n) (presE (waveDir N n) (totalForce ϑ f) ξ 0) = 0) :
    rad n (fun i => dir (perp n) (ξ i)) (-dir (perp n) ϑ) (fun i => dir (ax 2) (ξ i)) =
      forceF n ξ f - N⁻¹ • osc (slowW ξ (force (totalForce ϑ f) ξ)) +
        zmean τ (dir (perp n) (osc (force (totalForce ϑ f) ξ 0) ⋆ d0 (dir (ax 2) (ξ 0)) +
          osc (force (totalForce ϑ f) ξ 1) ⋆ d0 (dir (ax 2) (ξ 1)))) := by
  have hφ := isSmooth_totalForce hϑ hf
  have h1 : N • fastE n ξ (force (totalForce ϑ f) ξ) = slowW ξ (force (totalForce ϑ f) ξ) :=
    sub_eq_zero.mp ((curl_eq hs hφ).symm.trans hc)
  have h2 := zmean_fastE (n := n) hs (isSmooth_force hφ hs)
  rw [rad_eq hs hϑ hF hf, ← h1, osc, map_smul, ← smul_sub, smul_smul, inv_mul_cancel₀ hN.ne',
    one_smul, h2]
  abel

/-- The derivative of the slow Jacobian in the phase. -/
theorem dir_slowJac (hs : ∀ i, IsSmooth (ξ i)) : dir (ax 2) (slowJac ξ) =
    dir (ax 0) (dir (ax 2) (ξ 0)) + dir (ax 1) (dir (ax 2) (ξ 1)) +
      (jmul τ (dir (ax 1) (ξ 1)) (dir (ax 0) (dir (ax 2) (ξ 0))) +
        jmul τ (dir (ax 0) (ξ 0)) (dir (ax 1) (dir (ax 2) (ξ 1)))) -
      (jmul τ (dir (ax 0) (ξ 1)) (dir (ax 1) (dir (ax 2) (ξ 0))) +
        jmul τ (dir (ax 1) (ξ 0)) (dir (ax 0) (dir (ax 2) (ξ 1)))) := by
  have hd : ∀ i e, IsSmooth (dir e (ξ i)) := fun i e => (hs i).dir e
  rw [slowJac, dir_sub (((hd _ _).add (hd _ _)).add ((hd _ _).jmul (hd _ _)))
      ((hd _ _).jmul (hd _ _)), dir_add ((hd _ _).add (hd _ _)) ((hd _ _).jmul (hd _ _)),
    dir_add (hd _ _) (hd _ _), dir_jmul (hd _ _) (hd _ _), dir_jmul (hd _ _) (hd _ _),
    dir_comm (hs 0) (ax 2) (ax 0), dir_comm (hs 0) (ax 2) (ax 1), dir_comm (hs 1) (ax 2) (ax 0),
    dir_comm (hs 1) (ax 2) (ax 1), jmul_comm (dir (ax 0) (dir (ax 2) (ξ 0))),
    jmul_comm (dir (ax 1) (dir (ax 2) (ξ 0)))]

/-- The derivative of the slow curl in the phase. -/
theorem dir_slowW (hs : ∀ i, IsSmooth (ξ i)) {G : Fin 2 → TF τ} (hG : ∀ i, IsSmooth (G i)) :
    dir (ax 2) (slowW ξ G) =
      dir (ax 1) (dir (ax 2) (G 0)) - dir (ax 0) (dir (ax 2) (G 1)) +
        (((dir (ax 1) (G 0) ⋆ d0 (dir (ax 0) (dir (ax 2) (ξ 0))) +
              d0 (dir (ax 0) (ξ 0)) ⋆ dir (ax 1) (dir (ax 2) (G 0))) +
            (dir (ax 1) (G 1) ⋆ d0 (dir (ax 0) (dir (ax 2) (ξ 1))) +
              d0 (dir (ax 0) (ξ 1)) ⋆ dir (ax 1) (dir (ax 2) (G 1)))) -
          ((dir (ax 0) (G 0) ⋆ d0 (dir (ax 1) (dir (ax 2) (ξ 0))) +
              d0 (dir (ax 1) (ξ 0)) ⋆ dir (ax 0) (dir (ax 2) (G 0))) +
            (dir (ax 0) (G 1) ⋆ d0 (dir (ax 1) (dir (ax 2) (ξ 1))) +
              d0 (dir (ax 1) (ξ 1)) ⋆ dir (ax 0) (dir (ax 2) (G 1))))) := by
  have hd : ∀ i e, IsSmooth (d0 (dir e (ξ i))) := fun i e => ((hs i).dir e).d0
  have hg : ∀ i e, IsSmooth (dir e (G i)) := fun i e => (hG i).dir e
  have hm : ∀ i j e e', IsSmooth (d0 (dir e (ξ i)) ⋆ dir e' (G j)) := fun i j e e' =>
    (hd i e).tmul (hg j e')
  have hp : ∀ i e e', dir (ax 2) (d0 (dir e (ξ i)) ⋆ dir e' (G i)) =
      dir e' (G i) ⋆ d0 (dir e (dir (ax 2) (ξ i))) +
        d0 (dir e (ξ i)) ⋆ dir e' (dir (ax 2) (G i)) := fun i e e' => by
    rw [dir_tmul (hd i e) (hg i e'), dir_d0 ((hs i).dir e), dir_comm (hs i) (ax 2) e,
      dir_comm (hG i) (ax 2) e', tmul_comm (d0 (dir e (dir (ax 2) (ξ i))))]
  rw [slowW, dir_add ((hg _ _).sub (hg _ _)) (((hm _ _ _ _).add (hm _ _ _ _)).sub
      ((hm _ _ _ _).add (hm _ _ _ _))), dir_sub (hg _ _) (hg _ _),
    dir_sub ((hm _ _ _ _).add (hm _ _ _ _)) ((hm _ _ _ _).add (hm _ _ _ _)),
    dir_add (hm _ _ _ _) (hm _ _ _ _), dir_add (hm _ _ _ _) (hm _ _ _ _), hp, hp, hp, hp,
    dir_comm (hG 0) (ax 2) (ax 1), dir_comm (hG 1) (ax 2) (ax 0)]

end TruthMines.BoussinesqPlaneBlowup.Improve
