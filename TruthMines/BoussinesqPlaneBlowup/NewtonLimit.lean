import TruthMines.BoussinesqPlaneBlowup.NewtonIteration

/-!
# Exact flows near approximate ones

The Newton iteration converges to a displacement that satisfies the incompressibility condition and
the momentum equation exactly.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ} {hτ : 0 < τ} {d : Fin 2 → Shifts}

/-- The condition of being curl free is closed under limits in norm. -/
theorem curlT_of_tendsto {P : ℕ → Fin 2 → TF τ} {Q : Fin 2 → TF τ}
    (hP : ∀ n i, IsSmooth (P n i)) (hQ : ∀ i, IsSmooth (Q i)) (hc : ∀ n, curlT d (P n) = 0)
    (h : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (Q i))) : curlT d Q = 0 := by
  refine toL2_injective (TL.ext fun t => ?_)
  set L : TF τ →L[ℝ] L2Lab := (atL t).comp toL2 with hL
  have hLs : ∀ v x, L (shift v x) = shift v (L x) := fun v x => rfl
  have sL : ∀ {x : TF τ}, IsSmooth x → IsSmooth (L x) := fun hx => hx.map L hLs
  have hcurl : ∀ {R : Fin 2 → TF τ}, (∀ i, IsSmooth (R i)) →
      L (curlT d R) = dir (d 0) (L (R 1)) - dir (d 1) (L (R 0)) := fun hR => by
    rw [curlT, map_sub, dir_map L hLs (hR 1), dir_map L hLs (hR 0)]
  set φ := L (curlT d Q) with hφ
  have sφ : IsSmooth φ := sL (((hQ 1).dir _).sub ((hQ 0).dir _))
  have key : ∀ {R : Fin 2 → TF τ}, (∀ i, IsSmooth (R i)) →
      ⟪L (curlT d R), φ⟫ = -⟪L (R 1), dir (d 0) φ⟫ + ⟪L (R 0), dir (d 1) φ⟫ := fun hR => by
    rw [hcurl hR, inner_sub_left, inner_dir (sL (hR 1)) sφ, inner_dir (sL (hR 0)) sφ]
    ring
  have h1 : Tendsto (fun n => ⟪L (curlT d (P n)), φ⟫) atTop (𝓝 ⟪φ, φ⟫) := by
    rw [hφ, key hQ, ← hφ]
    simp only [key (hP _)]
    have hl : ∀ i, Tendsto (fun n => L (P n i)) atTop (𝓝 (L (Q i))) := fun i =>
      (L.continuous.tendsto _).comp (h i)
    exact ((hl 1).inner tendsto_const_nhds).neg.add ((hl 0).inner tendsto_const_nhds)
  have h2 : ⟪φ, φ⟫ = 0 := by
    refine tendsto_nhds_unique h1 ?_
    simp only [hc, map_zero, inner_zero_left]
    exact tendsto_const_nhds
  exact (inner_self_eq_zero.mp h2).trans (map_zero L).symm

theorem tendsto_bilin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {a : ℕ → E} {b : ℕ → F} {a' : E} {b' : F}
    (ha : Tendsto a atTop (𝓝 a')) (hb : Tendsto b atTop (𝓝 b')) :
    Tendsto (fun n => L (a n) (b n)) atTop (𝓝 (L a' b')) := by
  have hc : Continuous fun q : E × F => L q.1 q.2 :=
    (L.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.tendsto (a', b')).comp (ha.prodMk_nhds hb)

theorem tendsto_tmul {a b : ℕ → TF τ} {a' b' : TF τ} (ha : Tendsto a atTop (𝓝 a'))
    (hb : Tendsto b atTop (𝓝 b')) : Tendsto (fun n => a n ⋆ b n) atTop (𝓝 (a' ⋆ b')) :=
  tendsto_bilin (tmul τ) ha hb

theorem hf_eq (k : ℕ) : hf k = (2⁻¹ : ℝ≥0) ^ k := rfl

theorem tsum_hf (C : ℝ≥0) : ∑' k, ((C * hf k : ℝ≥0) : ℝ≥0∞) = ((2 * C : ℝ≥0) : ℝ≥0∞) := by
  have h1 : ∀ k, ((C * hf k : ℝ≥0) : ℝ≥0∞) = C * (2⁻¹ : ℝ≥0∞) ^ k := fun k => by
    rw [hf_eq, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero]; rfl
  simp only [h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  push_cast; rfl

/-- A series of vectors with geometric bounds. -/
theorem tsum_anorm_ne_top {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]
    {x : ℕ → B} {ρ C : ℝ≥0} (h : ∀ k, anorm ρ (x k) ≤ ((C * hf k : ℝ≥0) : ℝ≥0∞)) :
    ∑' k, anorm ρ (x k) ≠ ⊤ :=
  ((ENNReal.tsum_le_tsum h).trans_eq (tsum_hf C)).trans_lt ENNReal.coe_lt_top |>.ne

theorem tsum_mem_of_isClosed {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Submodule ℝ B} (hS : IsClosed (S : Set B)) {x : ℕ → B} (hx : ∀ k, x k ∈ S)
    (h : Summable x) : ∑' k, x k ∈ S :=
  hS.mem_of_tendsto h.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun _ => S.sum_mem fun k _ => hx k)

/-- **Exact flows near approximate ones.** -/
theorem exists_exact (h1 : τ ≤ 1) {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {s₀ : NState τ}
    (hs₀ : s₀.Valid hτ d ϑ)
    (e : TH τ ≃L[ℝ] TH τ) (he : (e : TH τ →L[ℝ] TH τ) = opOf hτ d (coef d ϑ s₀.ξ)) {K p δ : ℝ≥0}
    (hK : ‖(e.symm : TH τ →L[ℝ] TH τ)‖₊ ≤ K) (hK1 : 1 ≤ K) (hp : 1 ≤ p) (hδ : δ ≤ 1)
    (hsmall : 1344 * K * p * δ ≤ 1) (h₀ : ∀ i j, ‖grad d s₀.ξ i j‖₊ ≤ p)
    (h₀' : ∀ i j, ‖dir (d i) (force ϑ s₀.ξ j)‖₊ ≤ p) {ρ ε N : ℝ≥0} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hN : ∀ i, ‖d i‖₊ ≤ N) (herr : s₀.err ρ ≤ ε)
    (hε : 256 * (28 * N * stepConst K p ^ 2 * (16 / ρ) ^ 7) * ε ≤ 1)
    (hεδ : 4 * (N * stepConst K p * (16 / ρ) ^ 4) * ε ≤ δ)
    (hn : ∀ i j, near ρ (grad d s₀.ξ i j) (grad d s₀.ξ i j) ≤ ((δ / 2 : ℝ≥0) : ℝ≥0∞))
    (hn' : ∀ i j, near ρ (dir (d i) (force ϑ s₀.ξ j)) (dir (d i) (force ϑ s₀.ξ j)) ≤
      ((δ / 2 : ℝ≥0) : ℝ≥0∞)) :
    ∃ η : Fin 2 → Jet τ, (∀ i, IsSmooth (η i)) ∧ (∀ i, η i ∈ nullJets hτ) ∧
      (∀ i, anorm (ρ / 2) (η i) ≤ ((2 * (stepConst K p * (16 / ρ) ^ 3 * ε) : ℝ≥0) : ℝ≥0∞)) ∧
      jacE d (s₀.ξ + η) = 0 ∧ curlT d (presE d ϑ (s₀.ξ + η) 0) = 0 := by
  have hI0 : Inv hτ d ϑ s₀.ξ ρ ε δ 0 s₀ := by
    have h2 : ((δ / 2 * hf 0 : ℝ≥0) : ℝ≥0∞) = ((δ / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [hf_eq, pow_zero, mul_one]
    have h3 : ((δ / 2 : ℝ≥0) : ℝ≥0∞) + ((δ / 2 : ℝ≥0) : ℝ≥0∞) = δ := by
      rw [← ENNReal.coe_add, add_halves]
    refine ⟨hs₀, ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [rad_zero, hf_eq, pow_zero, one_pow, mul_one]; exact herr
    · rw [rad_zero, h2, ← h3]; exact add_le_add (hn i j) le_rfl
    · rw [rad_zero, h2, ← h3]; exact add_le_add (hn' i j) le_rfl
  have hstep := fun (k : ℕ) (s : {s : NState τ // Inv hτ d ϑ s₀.ξ ρ ε δ k s}) =>
    inv_step h1 hϑ e he hK hK1 hp hδ hsmall h₀ h₀' hρ hρ1 hN hε hεδ s.2
  choose f y hfy hst using hstep
  let S : (k : ℕ) → {s : NState τ // Inv hτ d ϑ s₀.ξ ρ ε δ k s} := fun k =>
    Nat.rec ⟨s₀, hI0⟩ (fun k s => ⟨f k s, hfy k s⟩) k
  set Y : ℕ → Fin 2 → Jet τ := fun k => y k (S k) with hY
  set C₁ := stepConst K p * (16 / ρ) ^ 3 * ε with hC₁
  set C₂ := N * stepConst K p * (16 / ρ) ^ 4 * ε with hC₂
  have hS : ∀ k, StepOf hτ d ρ C₁ C₂ k (S k).1 (S (k + 1)).1 (Y k) := fun k => hst k (S k)
  have hρ2 : 0 < ρ / 2 := by positivity
  have hsY : ∀ i, ∑' k, anorm (ρ / 2) (Y k i) ≠ ⊤ := fun i =>
    tsum_anorm_ne_top fun k => (hS k).bound i
  have hsG : ∀ i j, ∑' k, anorm (ρ / 2) (grad d (Y k) i j) ≠ ⊤ := fun i j =>
    tsum_anorm_ne_top fun k => (hS k).bound_grad i j
  set η : Fin 2 → Jet τ := fun i => ∑' k, Y k i with hη
  have sη : ∀ i, IsSmooth (η i) := fun i => isSmooth_tsum hρ2 (hsY i) fun k => (hS k).smooth i
  have nη : ∀ i, η i ∈ nullJets hτ := fun i => tsum_mem_of_isClosed (isClosed_nullJets hτ)
    (fun k => (hS k).null i) (summable_of_anorm hρ2 (hsY i))
  have sξ := hs₀.smooth_ξ
  have lξ : ∀ i, Tendsto (fun k => (S k).1.ξ i) atTop (𝓝 ((s₀.ξ + η) i)) := fun i => by
    have h2 : ∀ k, (S k).1.ξ i = s₀.ξ i + ∑ l ∈ Finset.range k, Y l i := fun k => by
      induction k with
      | zero => rw [Finset.sum_range_zero, add_zero]; rfl
      | succ k ih => rw [(hS k).eq, Pi.add_apply, ih, Finset.sum_range_succ, add_assoc]
    simp only [h2]
    exact tendsto_const_nhds.add (summable_of_anorm hρ2 (hsY i)).hasSum.tendsto_sum_nat
  have lG : ∀ i j, Tendsto (fun k => grad d (S k).1.ξ i j) atTop (𝓝 (grad d (s₀.ξ + η) i j)) :=
    fun i j => by
    have h2 : ∀ k, grad d (S k).1.ξ i j =
        grad d s₀.ξ i j + ∑ l ∈ Finset.range k, grad d (Y l) i j := fun k => by
      induction k with
      | zero => rw [Finset.sum_range_zero, add_zero]; rfl
      | succ k ih => rw [(hS k).eq, grad_add (S k).2.valid.smooth_ξ (hS k).smooth, ih,
          Finset.sum_range_succ, add_assoc]
    have h3 : grad d η i j = ∑' k, grad d (Y k) i j :=
      dir_tsum hρ2 (hsY i) (fun k => (hS k).smooth i) (d j)
    simp only [h2]
    rw [grad_add sξ sη, h3]
    exact tendsto_const_nhds.add (summable_of_anorm hρ2 (hsG i j)).hasSum.tendsto_sum_nat
  have l0 : ∀ i j, Tendsto (fun k => d0 (grad d (S k).1.ξ i j)) atTop
      (𝓝 (d0 (grad d (s₀.ξ + η) i j))) := fun i j => (d0.continuous.tendsto _).comp (lG i j)
  -- the errors tend to zero
  have lerr : Tendsto (fun k => (S k).1.err (ρ / 2)) atTop (𝓝 0) := by
    have h2 : ∀ k, (S k).1.err (ρ / 2) ≤ ((ε * hf k : ℝ≥0) : ℝ≥0∞) := fun k => by
      refine le_trans ?_ ((S k).2.err_le.trans (ENNReal.coe_le_coe.mpr ?_))
      · exact add_le_add (Finset.sum_le_sum fun i _ => anorm_mono (half_le_rad ρ k) _)
          (Finset.sum_le_sum fun i _ => anorm_mono (half_le_rad ρ k) _)
      · gcongr; exact pow_le_of_le_one zero_le (hf_le_one k) (by norm_num)
    have h3 : Tendsto (fun k => ((ε * hf k : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun k => ε * hf k) atTop (𝓝 0) := by
        have h5 := Tendsto.const_mul ε (tendsto_pow_atTop_nhds_zero_of_lt_one
          (r := (2⁻¹ : ℝ≥0)) zero_le (by apply NNReal.coe_lt_coe.mp; push_cast; norm_num))
        rwa [mul_zero] at h5
      have h6 := ENNReal.tendsto_coe.mpr h4
      rwa [ENNReal.coe_zero] at h6
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) h2
  have lg : ∀ i, Tendsto (fun k => (S k).1.g i) atTop (𝓝 0) := fun i => by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lerr (fun _ => zero_le)
      fun k => (enorm_le_anorm (ρ / 2) _).trans ((S k).1.g_le _ i)
  have ldr : Tendsto (fun k => d0 (divJ d (S k).1.r)) atTop (𝓝 0) := by
    have h2 : ∀ i, Tendsto (fun k => dir (d i) ((S k).1.r i)) atTop (𝓝 0) := fun i => by
      rw [tendsto_zero_iff_enorm_tendsto_zero]
      have h3 := ENNReal.Tendsto.const_mul (a := ((‖d i‖₊ / (ρ / 2) : ℝ≥0) : ℝ≥0∞)) lerr
        (Or.inr ENNReal.coe_ne_top)
      rw [mul_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
        fun k => ?_
      refine (enorm_le_anorm 0 _).trans ((anorm_dir_le hρ2 (zero_add _).le
        ((S k).2.valid.smooth_r i) (d i)).trans ?_)
      gcongr
      exact (S k).1.r_le _ i
    have h4 := (d0.continuous.tendsto _).comp ((h2 0).add (h2 1))
    rw [add_zero, map_zero] at h4
    exact h4
  refine ⟨η, sη, nη, fun i => ?_, ?_, ?_⟩
  · refine (anorm_tsum_le hρ2 (hsY i) fun k => (hS k).smooth i).trans ?_
    exact (ENNReal.tsum_le_tsum fun k => (hS k).bound i).trans_eq (tsum_hf C₁)
  · have h2 : Tendsto (fun k => jacE d (S k).1.ξ) atTop (𝓝 (jacE d (s₀.ξ + η))) :=
      (((l0 0 0).add (l0 1 1)).add (tendsto_tmul (l0 0 0) (l0 1 1))).sub
        (tendsto_tmul (l0 0 1) (l0 1 0))
    refine tendsto_nhds_unique h2 (ldr.congr fun k => ?_)
    exact ((S k).2.valid.det).symm
  · refine curlT_of_tendsto (P := fun k => presE d ϑ (S k).1.ξ (S k).1.g)
      (fun k i => isSmooth_presE hϑ (S k).2.valid.smooth_ξ (S k).2.valid.smooth_g i)
      (fun i => isSmooth_presE hϑ (fun i => (sξ i).add (sη i)) (fun _ => isSmooth_zero) i)
      (fun k => (S k).2.valid.curl) fun i => ?_
    have lf : ∀ i, Tendsto (fun k => force ϑ (S k).1.ξ i) atTop (𝓝 (force ϑ (s₀.ξ + η) i)) :=
      fun i => tendsto_const_nhds.sub ((d2.continuous.tendsto _).comp (lξ i))
    exact ((lf i).add (tendsto_finsetSum _ fun k _ => tendsto_tmul (l0 k i) (lf k))).add (lg i)

end TruthMines.BoussinesqPlaneBlowup
