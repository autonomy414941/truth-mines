import TruthMines.BoussinesqPlaneBlowup.WaveSolve

/-!
# One stage: an exact flow with an added wave

For a family of waves with tame data there is one exponent `C` such that, if the frequency is at least
`P ^ C`, there is an exact flow within `N⁻² P ^ C` of the state with the explicit wave. Its pressure Hessian
is at most `μ + 2ν + N⁻¹ P ^ C`, where `μ` bounds the Hessian of the base flow and `ν` the quantity `Q`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {I : Type*} {P : Scale I} {τ : I → ℝ}

/-- A family of nonnegative numbers bounded by a power of the size. -/
def PolyN (P : Scale I) (X : I → ℝ≥0) : Prop := ∃ C : ℕ, ∀ i, X i ≤ P i ^ C

namespace PolyN

theorem const (c : ℝ≥0) : PolyN P fun _ => c := by
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ≥0) < 2)
  exact ⟨C, fun i => hC.le.trans (by gcongr; exact P.two_le i)⟩

theorem size_pow (n : ℕ) : PolyN P fun i => P i ^ n := ⟨n, fun _ => le_rfl⟩

theorem mul {X Y : I → ℝ≥0} (hX : PolyN P X) (hY : PolyN P Y) : PolyN P fun i => X i * Y i := by
  obtain ⟨C, hC⟩ := hX
  obtain ⟨D, hD⟩ := hY
  exact ⟨C + D, fun i => by rw [pow_add]; exact mul_le_mul' (hC i) (hD i)⟩

theorem add {X Y : I → ℝ≥0} (hX : PolyN P X) (hY : PolyN P Y) : PolyN P fun i => X i + Y i := by
  obtain ⟨C, hC⟩ := hX
  obtain ⟨D, hD⟩ := hY
  refine ⟨max C D + 1, fun i => le_trans ?_ (P.two_mul_pow_le (max C D) i)⟩
  rw [two_mul]
  exact add_le_add ((hC i).trans (P.pow_le (le_max_left _ _) i))
    ((hD i).trans (P.pow_le (le_max_right _ _) i))

theorem pow {X : I → ℝ≥0} (hX : PolyN P X) (n : ℕ) : PolyN P fun i => X i ^ n := by
  induction n with
  | zero => simpa using const (P := P) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hX

theorem ev {X : I → ℝ≥0} (hX : PolyN P X) : ∀ᶠ C : ℕ in atTop, ∀ i, X i ≤ P i ^ C := by
  obtain ⟨C, hC⟩ := hX
  exact eventually_atTop.2 ⟨C, fun C' h i => (hC i).trans (P.pow_le h i)⟩

end PolyN

namespace Tame

variable {B : I → Type*} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
  [∀ i, Shift (B i)] {f : ∀ i, B i}

theorem ev_norm (hf : Tame P f) : ∀ᶠ C : ℕ in atTop, ∀ i, ‖f i‖ ≤ (P i : ℝ) ^ C := by
  obtain ⟨C, hC⟩ := hf.norm_le
  exact eventually_atTop.2 ⟨C, fun C' h i => by exact_mod_cast (hC i).trans (P.pow_le h i)⟩

theorem ev_anorm (hf : Tame P f) : ∀ᶠ C : ℕ in atTop, ∀ i,
    anorm (P i ^ C)⁻¹ (f i) ≤ ((P i ^ C : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := hf.eventually
  exact eventually_atTop.2 ⟨C, hC⟩

theorem ev_near (hf : Tame P f) (k : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ i,
    BoussinesqPlaneBlowup.near (P i ^ C)⁻¹ (f i) (f i) ≤ (((P i ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := hf.near k
  exact eventually_atTop.2 ⟨C, hC⟩

end Tame

/-- `|T|²` at a time and a label. -/
noncomputable def WaveData.Tsq {τ : ℝ} (W : WaveData τ) (t : Time τ) (x : Lab) : ℝ :=
  (W.pn 0 + ev (d0 (W.t 0)) t x) ^ 2 + (W.pn 1 + ev (d0 (W.t 1)) t x) ^ 2

theorem nnnorm_waveDir_le {N : ℝ≥0} (hN : 1 ≤ N) {n : Fin 2 → ℝ} (hn : ∀ j, |n j| ≤ 1) (j : Fin 2) :
    ‖waveDir N n j‖₊ ≤ N := by
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ∀ k, |(N : ℝ) * n k| ≤ N := fun k => by
    rw [abs_mul, abs_of_nonneg N.coe_nonneg]
    exact mul_le_of_le_one_right N.coe_nonneg (hn k)
  fin_cases j
  · change max |(1 : ℝ)| (max |(0 : ℝ)| |(N : ℝ) * n 0|) ≤ _
    rw [abs_one, abs_zero]
    exact max_le hN' (max_le N.coe_nonneg (h1 0))
  · change max |(0 : ℝ)| (max |(1 : ℝ)| |(N : ℝ) * n 1|) ≤ _
    rw [abs_one, abs_zero]
    exact max_le N.coe_nonneg (max_le hN' (h1 1))

/-- One stage for a single wave, with explicit constants. -/
theorem WaveData.Good.exists_flow {τ : ℝ} {hτ : 0 < τ} (h1 : τ ≤ 1) {W : WaveData τ} (h : W.Good hτ)
    {B K Q δ N sc X₃ X₄ : ℝ≥0} {μ ν : ℝ} (hN : (N : ℝ) = W.N) (hN1 : 1 ≤ N) (hb : W.Bounds B)
    (hm : 2 ≤ W.m) (hf : FormLe lab W.f W.ξ μ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : μ + 2 * ν ≤ 1 / 4)
    (hQ : ∀ t x, ev W.q t x * W.Tsq t x ≤ ν)
    (hB : ∀ t x, |ev W.q t x| * W.Tsq t x ≤ ν * (W.m - 1))
    (hK : K = 124 * (20 * B ^ 2) ^ 17) (hK1 : 1 ≤ K) (hδ : δ * (1344 * K * B) = 1) (hQ1 : 1 ≤ Q)
    (g1 : ∀ k, anorm Q⁻¹ (W.gE k) ≤ Q) (g2 : ∀ k, anorm Q⁻¹ (W.R k) ≤ Q)
    (n1 : ∀ i j, near Q⁻¹ (grad W.D W.ξ' i j) (grad W.D W.ξ' i j) ≤ ((δ / 2 : ℝ≥0) : ℝ≥0∞))
    (n2 : ∀ k j, near Q⁻¹ (dir (W.D j) (force W.f' W.ξ' k)) (dir (W.D j) (force W.f' W.ξ' k)) ≤
      ((δ / 2 : ℝ≥0) : ℝ≥0∞))
    (hsc : sc = stepConst K B) (hX₃ : X₃ = 2 * (sc * (16 * Q) ^ 3 * (4 * Q))) (hX₄ : X₄ = 2 * Q * X₃)
    (s1 : 256 * (28 * sc ^ 2 * (16 * Q) ^ 7) * (4 * Q) ≤ N)
    (s2 : 4 * (sc * (16 * Q) ^ 4) * (4 * Q) * (1344 * K * B) ≤ N)
    (s3 : 4 * (80000 * B ^ 7 + 80 * (20 * B ^ 2) ^ 3 * X₄) ≤ N) (s4 : 160 * (B ^ 2 * X₄) ≤ N) :
    ∃ η : Fin 2 → Jet τ, (∀ k, IsSmooth (η k)) ∧ (∀ k, η k ∈ nullJets hτ) ∧
      (∀ k, anorm (Q⁻¹ / 2) (η k) ≤ ((N⁻¹ ^ 2 * X₃ : ℝ≥0) : ℝ≥0∞)) ∧
      jacE W.D (W.ξ' + η) = 0 ∧ curlT W.D (presE W.D W.f' (W.ξ' + η) 0) = 0 ∧
      FormLe W.D W.f' (W.ξ' + η)
        (μ + 2 * ν + W.A * (80000 * B ^ 7 + 80 * (20 * B ^ 2) ^ 3 * X₄ : ℝ≥0)) := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  have hB1 : 1 ≤ B := by exact_mod_cast hb.one_le
  have hB1' : (1 : ℝ) ≤ B := hb.one_le
  have hA : W.A = ((N⁻¹ : ℝ≥0) : ℝ) := by rw [NNReal.coe_inv, hN]; rfl
  have hAN : N⁻¹ * N = 1 := inv_mul_cancel₀ hN0.ne'
  have small : ∀ {X : ℝ≥0}, X ≤ N → N⁻¹ * X ≤ 1 := fun hX => by
    calc _ ≤ N⁻¹ * N := by gcongr
      _ = 1 := hAN
  have hW5 := small s3
  have hD : ∀ j, ‖W.D j‖₊ ≤ N := fun j => by
    have h2 := nnnorm_waveDir_le hN1 h.abs_n_le j
    rw [hN] at h2
    exact h2
  -- the starting state
  have b5 : 80 * (B : ℝ) ^ 3 * W.A ≤ 1 := by
    have h2 : N⁻¹ * (80 * B ^ 3) ≤ 1 := small (le_trans (by
      calc 80 * B ^ 3 ≤ 4 * (80000 * B ^ 7) := by
            calc 80 * B ^ 3 ≤ 320000 * B ^ 7 := by gcongr <;> norm_num
              _ = _ := by ring
        _ ≤ 4 * (80000 * B ^ 7 + 80 * (20 * B ^ 2) ^ 3 * X₄) := by gcongr; exact le_self_add) s3)
    rw [hA]
    have h3 : ((N⁻¹ * (80 * B ^ 3) : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h2
    rw [NNReal.coe_mul] at h3
    push_cast at h3 ⊢
    linarith
  obtain ⟨form1, flow1⟩ := h.start_form hb hm hf hμ hν (by linarith) hQ hB b5
  have hμ₁ : μ + 2 * ν + 80000 * (B : ℝ) ^ 7 * W.A ≤ 1 / 2 := by
    have h2 : N⁻¹ * (4 * (80000 * B ^ 7)) ≤ 1 := small (le_trans (by
      gcongr; exact le_self_add) s3)
    have h3 : ((N⁻¹ * (4 * (80000 * B ^ 7)) : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h2
    rw [NNReal.coe_mul, ← hA] at h3
    push_cast at h3
    linarith
  obtain ⟨e, he, heK⟩ := exists_inverse h1 h.smooth_ξ' h.real_ξ' hB1 hb.grad' hb.force' hμ₁ form1 flow1
  rw [← hK] at heK
  -- the Newton iteration
  have hρ : 0 < Q⁻¹ := inv_pos.2 hQ0
  have hdiv : 16 / Q⁻¹ = 16 * Q := div_inv_eq_mul _ _
  have hδ1 : δ ≤ 1 := by
    have h2 : 1 ≤ 1344 * K * B := by
      calc (1 : ℝ≥0) = 1 * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr; norm_num
    calc δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * (1344 * K * B) := by gcongr
      _ = 1 := hδ
  set ε : ℝ≥0 := N⁻¹ ^ 2 * (4 * Q) with hε
  have hA2 : ‖W.A ^ 2‖ₑ = ((N⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hA, ← NNReal.coe_pow, enorm_eq_nnnorm, NNReal.nnnorm_eq]
  have herr : NState.err Q⁻¹ ⟨W.ξ', fun i => W.A ^ 2 • W.gE i, fun i => W.A ^ 2 • W.R i⟩ ≤ ε := by
    have t1 : ∀ k, anorm Q⁻¹ (W.A ^ 2 • W.gE k) ≤ ((N⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) * Q := fun k => by
      refine (anorm_smul_le _ _ (h.smooth_gE k)).trans ?_
      rw [hA2]
      gcongr
      exact g1 k
    have t2 : ∀ k, anorm Q⁻¹ (W.A ^ 2 • W.R k) ≤ ((N⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) * Q := fun k => by
      refine (anorm_smul_le _ _ (h.smooth_R k)).trans ?_
      rw [hA2]
      gcongr
      exact g2 k
    unfold NState.err
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    refine (add_le_add (add_le_add (t1 0) (t1 1)) (add_le_add (t2 0) (t2 1))).trans (le_of_eq ?_)
    rw [hε, ENNReal.coe_mul, ENNReal.coe_mul]
    push_cast
    ring
  have k1 : N * N⁻¹ ^ 2 = N⁻¹ := by rw [sq, ← mul_assoc, mul_comm N, hAN, one_mul]
  have hε1 : 256 * (28 * N * stepConst K B ^ 2 * (16 / Q⁻¹) ^ 7) * ε ≤ 1 := by
    rw [hdiv, ← hsc]
    calc _ = (N * N⁻¹ ^ 2) * (256 * (28 * sc ^ 2 * (16 * Q) ^ 7) * (4 * Q)) := by rw [hε]; ring
      _ ≤ 1 := by rw [k1]; exact small s1
  have hε2 : 4 * (N * stepConst K B * (16 / Q⁻¹) ^ 4) * ε ≤ δ := by
    rw [hdiv, ← hsc]
    calc _ = (N * N⁻¹ ^ 2) * (4 * (sc * (16 * Q) ^ 4) * (4 * Q)) * (δ * (1344 * K * B)) := by
          rw [hε, hδ]; ring
      _ = N⁻¹ * (4 * (sc * (16 * Q) ^ 4) * (4 * Q) * (1344 * K * B)) * δ := by rw [k1]; ring
      _ ≤ 1 * δ := by gcongr; exact small s2
      _ = δ := one_mul δ
  obtain ⟨η, ηs, ηn, ηb, ηj, ηc⟩ := exists_exact (hτ := hτ) (d := W.D) h1 h.smooth_f' h.valid e he heK
    hK1 hB1 hδ1 (by rw [← hδ]; exact le_of_eq (by ring)) (fun i j => hb.grad' i j)
    (fun i j => hb.force' j i) hρ (inv_le_one_of_one_le₀ hQ1) hD herr hε1 hε2 n1 (fun i j => n2 j i)
  have ηb' : ∀ k, anorm (Q⁻¹ / 2) (η k) ≤ ((N⁻¹ ^ 2 * X₃ : ℝ≥0) : ℝ≥0∞) := fun k => by
    refine (ηb k).trans (le_of_eq ?_)
    rw [hdiv, ← hsc, hX₃, hε]
    congr 1
    ring
  refine ⟨η, ηs, ηn, ηb', ηj, ηc, ?_⟩
  -- the pressure Hessian of the exact flow
  have hη : ∀ k j, ‖dir (W.D j) (η k)‖ ≤ W.A * X₄ := by
    intro k j
    have h2 : 0 < Q⁻¹ / 2 := by positivity
    have h3 := (enorm_le_anorm 0 (dir (W.D j) (η k))).trans
      ((anorm_dir_le h2 (by rw [zero_add]) (ηs k) (W.D j)).trans (mul_le_mul_right (ηb' k) _))
    have h4 : (‖W.D j‖₊ / (Q⁻¹ / 2)) * (N⁻¹ ^ 2 * X₃) ≤ N⁻¹ * X₄ := by
      calc _ ≤ (N / (Q⁻¹ / 2)) * (N⁻¹ ^ 2 * X₃) := by gcongr; exact hD j
        _ = (N * N⁻¹ ^ 2) * (2 * Q * X₃) := by
          rw [div_div_eq_mul_div, div_inv_eq_mul]; ring
        _ = _ := by rw [k1, hX₄]
    rw [← ENNReal.coe_mul, enorm_eq_nnnorm, ENNReal.coe_le_coe] at h3
    have h5 := h3.trans h4
    rw [← NNReal.coe_le_coe] at h5
    push_cast at h5
    rw [hA]
    push_cast
    exact h5
  have hη' : ∀ i, IsSmooth ((W.ξ' + η) i) := fun i => (h.smooth_ξ' i).add (ηs i)
  have hA0 := h.A_pos.le
  have hpert := form1.perturb (d' := W.D) (f' := W.f') (ξ' := W.ξ' + η) (ε := W.A * X₄) flow1
    (by positivity) (by linarith) (by nlinarith [one_le_pow₀ hB1' (n := 2)]) (by positivity) ?_ ?_ ?_ ?_ ?_
  · refine fun t x v => (hpert.1 t x v).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity))
    push_cast
    ring
  · have h2 := small s4
    have h3 : ((N⁻¹ * (160 * (B ^ 2 * X₄)) : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h2
    rw [NNReal.coe_mul, ← hA] at h3
    push_cast at h3
    linarith
  · intro i j t x
    refine (abs_ev_d0_le (hb.grad' i j) t x).trans ?_
    nlinarith [one_le_pow₀ hB1' (n := 2)]
  · intro i j t x
    refine ((abs_ev_le _ t x).trans (hb.force' i j)).trans ?_
    nlinarith [one_le_pow₀ hB1' (n := 2)]
  · intro i j t x
    rw [grad_add h.smooth_ξ' ηs, d0_add, ev_add, add_sub_cancel_left]
    exact abs_ev_d0_le (hη i j) t x
  · intro i j t x
    have h2 : dir (W.D j) (force W.f' (W.ξ' + η) i) =
        dir (W.D j) (force W.f' W.ξ' i) - d2 (dir (W.D j) (η i)) := by
      rw [force_add, dir_sub (isSmooth_force h.smooth_f' h.smooth_ξ' i) (ηs i).d2, dir_d2 (ηs i)]
    rw [h2, ev_sub, sub_sub_cancel_left, abs_neg]
    exact (abs_ev_le _ t x).trans ((norm_d2_le _).trans (hη i j))

variable {hτ : ∀ i, 0 < τ i} {W : ∀ i, WaveData (τ i)}

/-- All fields of a tame wave are bounded by one power of the size. -/
theorem TameWave.ev_bounds (h : TameWave P W) (hW : ∀ i, (W i).Good (hτ i)) :
    ∀ᶠ a : ℕ in atTop, ∀ i, (W i).Bounds ((P i : ℝ) ^ a) := by
  have e1 := eventually_all.2 fun k => eventually_all.2 fun j => (h.grad k j).ev_norm
  have e2 := eventually_all.2 fun k => eventually_all.2 fun j => (h.G k j).ev_norm
  have e3 := h.c.ev_norm
  have e4 := eventually_all.2 fun k => (h.V k).ev_norm
  have e5 := eventually_all.2 fun k => (h.e k).ev_norm
  have e6 := eventually_all.2 fun j => eventually_all.2 fun k => (h.Z j k).ev_norm
  have e7 := eventually_all.2 fun k => eventually_all.2 fun j => (h.H k j).ev_norm
  have e8 := eventually_all.2 fun k => eventually_all.2 fun j => (h.grad' hW k j).ev_norm
  have e9 := eventually_all.2 fun k => eventually_all.2 fun j => (h.dir_force' hW k j).ev_norm
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with a h1 h2 h3 h4 h5 h6 h7 h8 h9 i
  exact ⟨by exact_mod_cast P.one_le_pow a i, fun k j => h1 k j i, fun k j => h2 k j i, h3 i,
    fun k => h4 k i, fun k => h5 k i, fun j k => h6 j k i, fun k j => h7 k j i, fun k j => h8 k j i,
    fun k j => h9 k j i⟩

/-- **One stage.** An exact flow close to the state with the explicit wave. -/
theorem exists_wave_flow (h1 : ∀ i, τ i ≤ 1) (hW : ∀ i, (W i).Good (hτ i)) (h : TameWave P W)
    {μ ν : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i) (hμν : ∀ i, μ i + 2 * ν i ≤ 1 / 4)
    (hf : ∀ i, FormLe lab (W i).f (W i).ξ (μ i))
    (hQ : ∀ i t x, ev (W i).q t x * (W i).Tsq t x ≤ ν i)
    (hB : ∀ i t x, |ev (W i).q t x| * (W i).Tsq t x ≤ ν i * ((W i).m - 1)) :
    ∃ C : ℕ, ∀ i, (P i : ℝ) ^ C ≤ (W i).N → ∃ η : Fin 2 → Jet (τ i), (∀ k, IsSmooth (η k)) ∧
      (∀ k, η k ∈ nullJets (hτ i)) ∧
      (∀ k, anorm (P i ^ C)⁻¹ (η k) ≤ ENNReal.ofReal ((W i).A ^ 2 * (P i : ℝ) ^ C)) ∧
      jacE (W i).D ((W i).ξ' + η) = 0 ∧
      curlT (W i).D (presE (W i).D (W i).f' ((W i).ξ' + η) 0) = 0 ∧
      FormLe (W i).D (W i).f' ((W i).ξ' + η) (μ i + 2 * ν i + (W i).A * (P i : ℝ) ^ C) := by
  obtain ⟨a, ha⟩ := (h.ev_bounds hW).exists
  set B : I → ℝ≥0 := fun i => P i ^ a with hBdef
  set K : I → ℝ≥0 := fun i => 124 * (20 * B i ^ 2) ^ 17 with hKdef
  have pB : PolyN P B := PolyN.size_pow a
  have pK : PolyN P K := (PolyN.const 124).mul (((PolyN.const 20).mul (pB.pow 2)).pow 17)
  obtain ⟨k, hk⟩ := (PolyN.const (P := P) 2).mul (((PolyN.const 1344).mul pK).mul pB)
  have hB1 : ∀ i, 1 ≤ B i := P.one_le_pow a
  have hK1 : ∀ i, 1 ≤ K i := fun i => by
    have h2 : (1 : ℝ≥0) ≤ 20 * B i ^ 2 := by
      calc (1 : ℝ≥0) ≤ 20 * 1 := by norm_num
        _ ≤ _ := by gcongr; exact one_le_pow₀ (hB1 i)
    calc (1 : ℝ≥0) ≤ 124 * 1 := by norm_num
      _ ≤ 124 * (20 * B i ^ 2) ^ 17 := by gcongr; exact one_le_pow₀ h2
  -- the radius
  have r1 := eventually_all.2 fun k => (h.gE k).ev_anorm
  have r2 := eventually_all.2 fun k => (h.R k).ev_anorm
  have r3 := eventually_all.2 fun l => eventually_all.2 fun j => (h.grad' hW l j).ev_near k
  have r4 := eventually_all.2 fun l => eventually_all.2 fun j => (h.dir_force' hW l j).ev_near k
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := (r1.and (r2.and (r3.and r4))).exists
  set sc : I → ℝ≥0 := fun i => stepConst (K i) (B i) with hsc
  have psc : PolyN P sc := (((PolyN.const 26568).mul pK).mul (PolyN.const (sobConst + 1))).mul (pB.pow 3)
  have pr : PolyN P fun i => P i ^ r := PolyN.size_pow r
  have p16 : ∀ n : ℕ, PolyN P fun i => (16 * P i ^ r) ^ n := fun n => ((PolyN.const 16).mul pr).pow n
  have p4 : PolyN P fun i => 4 * P i ^ r := (PolyN.const 4).mul pr
  -- the constants
  set X₁ : I → ℝ≥0 := fun i => 256 * (28 * sc i ^ 2 * (16 * P i ^ r) ^ 7) * (4 * P i ^ r) with hX₁
  set X₂ : I → ℝ≥0 := fun i => 4 * (sc i * (16 * P i ^ r) ^ 4) * (4 * P i ^ r) * (1344 * K i * B i) with hX₂
  set X₃ : I → ℝ≥0 := fun i => 2 * (sc i * (16 * P i ^ r) ^ 3 * (4 * P i ^ r)) with hX₃
  set X₄ : I → ℝ≥0 := fun i => 2 * P i ^ r * X₃ i with hX₄
  set X₅ : I → ℝ≥0 := fun i => 80000 * B i ^ 7 + 80 * (20 * B i ^ 2) ^ 3 * X₄ i with hX₅
  have pX₁ : PolyN P X₁ := ((PolyN.const 256).mul (((PolyN.const 28).mul (psc.pow 2)).mul (p16 7))).mul p4
  have pX₂ : PolyN P X₂ := (((PolyN.const 4).mul (psc.mul (p16 4))).mul p4).mul
    (((PolyN.const 1344).mul pK).mul pB)
  have pX₃ : PolyN P X₃ := (PolyN.const 2).mul ((psc.mul (p16 3)).mul p4)
  have pX₄ : PolyN P X₄ := ((PolyN.const 2).mul pr).mul pX₃
  have pX₅ : PolyN P X₅ := ((PolyN.const 80000).mul (pB.pow 7)).add
    (((PolyN.const 80).mul (((PolyN.const 20).mul (pB.pow 2)).pow 3)).mul pX₄)
  obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := (pX₁.ev.and (pX₂.ev.and (pX₃.ev.and
    (((PolyN.const (P := P) 4).mul pX₅).ev.and (((PolyN.const (P := P) 2).mul pr).ev.and
      ((PolyN.const (P := P) 160).mul ((pB.pow 2).mul pX₄)).ev))))).exists
  refine ⟨C, fun i hNi => ?_⟩
  set N : ℝ≥0 := ⟨(W i).N, (hW i).N_pos.le⟩ with hNdef
  have hN : (N : ℝ) = (W i).N := rfl
  have hPN : P i ^ C ≤ N := by rw [← NNReal.coe_le_coe]; push_cast; exact hNi
  have hA : (W i).A = ((N⁻¹ : ℝ≥0) : ℝ) := by rw [NNReal.coe_inv, hN]; rfl
  have hδ0 : 1344 * K i * B i ≠ 0 := (mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (hK1 i)))
    (lt_of_lt_of_le one_pos (hB1 i))).ne'
  have hnear : (P i ^ k)⁻¹ ≤ (1344 * K i * B i)⁻¹ / 2 := by
    have h2 := inv_anti₀ (mul_pos two_pos (pos_iff_ne_zero.2 hδ0)) (hk i)
    refine h2.trans (le_of_eq ?_)
    rw [mul_inv, div_eq_inv_mul]
  obtain ⟨η, ηs, ηn, ηb, ηj, ηc, ηf⟩ := (hW i).exists_flow (h1 i) (B := B i) (K := K i) (Q := P i ^ r)
    (δ := (1344 * K i * B i)⁻¹) (N := N) (sc := sc i) (X₃ := X₃ i) (X₄ := X₄ i) hN (h.one_le_N i)
    (by have := ha i; rw [hBdef]; push_cast; exact this) (h.two_le_m i) (hf i) (hμ i) (hν i) (hμν i)
    (hQ i) (hB i) rfl (hK1 i) (inv_mul_cancel₀ hδ0) (P.one_le_pow r i) (fun k => hr1 k i)
    (fun k => hr2 k i) (fun l j => (hr3 l j i).trans (by exact_mod_cast hnear))
    (fun l j => (hr4 l j i).trans (by exact_mod_cast hnear)) rfl rfl rfl ((c1 i).trans hPN)
    ((c2 i).trans hPN) ((c4 i).trans hPN) ((c6 i).trans hPN)
  refine ⟨η, ηs, ηn, fun l => ?_, ηj, ηc, fun t x v => (ηf t x v).trans ?_⟩
  · have h2 : (P i ^ C)⁻¹ ≤ (P i ^ r)⁻¹ / 2 := by
      have h3 := inv_anti₀ (mul_pos two_pos (pow_pos (P.pos i) r)) (c5 i)
      refine h3.trans (le_of_eq ?_)
      rw [mul_inv, div_eq_inv_mul]
    refine (anorm_mono h2 _).trans ((ηb l).trans ?_)
    rw [hA, ← NNReal.coe_pow, ← NNReal.coe_pow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    exact_mod_cast mul_le_mul_right (c3 i) _
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : (80000 * B i ^ 7 + 80 * (20 * B i ^ 2) ^ 3 * X₄ i : ℝ≥0) ≤ P i ^ C :=
      le_trans (le_mul_of_one_le_left zero_le (by norm_num)) (c4 i)
    have h3 : ((80000 * B i ^ 7 + 80 * (20 * B i ^ 2) ^ 3 * X₄ i : ℝ≥0) : ℝ) ≤ (P i : ℝ) ^ C := by
      exact_mod_cast h2
    have h4 := (hW i).A_pos.le
    gcongr

end TruthMines.BoussinesqPlaneBlowup
