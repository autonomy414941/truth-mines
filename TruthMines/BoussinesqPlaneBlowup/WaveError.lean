import TruthMines.BoussinesqPlaneBlowup.WaveStart

/-!
# The errors of the explicit wave

The flow with an added wave solves the equations up to an explicit field of size `N⁻²`, and its area
defect is the divergence of an explicit field of size `N⁻²`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

theorem smul_pmul (c : ℝ) (p : BCLab) (f : TF τ) : (c • p) ⊙ f = c • (p ⊙ f) := by
  rw [map_smul, smul_apply]

namespace WaveData

variable (W : WaveData τ)

/-- `N²` times the field whose divergence is the area defect. -/
noncomputable def R (i : Fin 2) : Jet τ :=
  (2⁻¹ : ℝ) • (if i = 0 then
    W.n 1 • pmulJ τ W.p₂ (pmulJ τ W.p₀ (jmul τ (W.V 1) (W.S 0) - jmul τ (W.V 0) (W.S 1))) +
      (jmul τ (W.Z 1 1) (W.U 0) - jmul τ (W.Z 1 0) (W.U 1)) else
    W.n 0 • pmulJ τ W.p₂ (pmulJ τ W.p₀ (jmul τ (W.V 0) (W.S 1) - jmul τ (W.V 1) (W.S 0))) +
      (jmul τ (W.Z 0 0) (W.U 1) - jmul τ (W.Z 0 1) (W.U 0)))

/-- `N` times the change of the pressure force, with the opposite sign. -/
noncomputable def eU (k : Fin 2) : TF τ := W.p₁ ⊙ W.e k + W.A • (W.p₀ ⊙ d2 (W.S k))

/-- `N²` times the error in the equation. -/
noncomputable def gE (i : Fin 2) : TF τ :=
  W.p₀ ⊙ (d2 (W.S i) + (d0 (grad lab W.ξ 0 i) ⋆ d2 (W.S 0) + d0 (grad lab W.ξ 1 i) ⋆ d2 (W.S 1))) +
    W.n i • (W.p₂ ⊙ (W.p₀ ⊙ (d0 (W.V 0) ⋆ d2 (W.S 0) + d0 (W.V 1) ⋆ d2 (W.S 1)))) +
    (d0 (W.Z i 0) ⋆ W.eU 0 + d0 (W.Z i 1) ⋆ W.eU 1) +
    W.p₀ ⊙ (W.G 0 i ⋆ d0 (W.S 0) + W.G 1 i ⋆ d0 (W.S 1)) +
    (W.p₀ ⊙ dir (lab i) W.q - (2⁻¹ : ℝ) • (W.p₁ ⊙ (W.p₁ ⊙ dir (lab i) W.q₂)))

/-- The change of the derivatives of the pressure force beyond the main term, times `N`. -/
noncomputable def H (k j : Fin 2) : TF τ := W.p₁ ⊙ dir (lab j) (W.σ k) - d2 (W.Z j k)

variable {W} {hτ : 0 < τ} (h : W.Good hτ)
include h

namespace Good

theorem smooth_R (i : Fin 2) : IsSmooth (W.R i) := by
  unfold R
  have h1 : ∀ k l, IsSmooth (jmul τ (W.V k) (W.S l)) := fun k l => (h.smooth_V k).jmul (h.smooth_S l)
  have h2 : ∀ k l o, IsSmooth (jmul τ (W.Z k l) (W.U o)) := fun k l o =>
    (h.smooth_Z k l).jmul (h.smooth_U o)
  split_ifs
  · exact (((smooth_p₂.pmulJ (smooth_p₀.pmulJ ((h1 _ _).sub (h1 _ _)))).smul _).add
      ((h2 _ _ _).sub (h2 _ _ _))).smul _
  · exact (((smooth_p₂.pmulJ (smooth_p₀.pmulJ ((h1 _ _).sub (h1 _ _)))).smul _).add
      ((h2 _ _ _).sub (h2 _ _ _))).smul _

/-- The area defect of the explicit wave. -/
theorem newR_eq (i : Fin 2) : newR W.D 0 W.w W.Y i = W.A ^ 2 • W.R i := by
  have h0 : divJ W.D (0 : Fin 2 → Jet τ) = 0 := by
    change dir (W.D 0) (0 : Jet τ) + dir (W.D 1) (0 : Jet τ) = 0
    rw [dir_zero, dir_zero, add_zero]
  have hg : ∀ i j, dir (W.D j) (W.Y i) = W.n j • pmulJ τ W.p₂ (W.V i) + W.A • W.Z j i := h.grad_Y
  unfold newR R
  rw [h0, map_zero, zero_apply, zero_add, smul_comm (W.A ^ 2)]
  congr 1
  fin_cases i
  · simp only [Fin.zero_eta, reduceIte, hg]
    unfold Y U
    refine Jet.ext ?_ ?_ ?_ <;> refine TF.ext fun t x => ?_ <;>
      · simp only [d0_add, d1_add, d2_add, d0_sub, d1_sub, d2_sub, d0_smul, d1_smul, d2_smul, d0_jmul,
          d1_jmul, d2_jmul, d0_pmulJ, d1_pmulJ, d2_pmulJ, ev_add, ev_sub, ev_smul, ev_mul, ev_pmul]
        ring
  · simp only [Fin.mk_one, one_ne_zero, reduceIte, hg]
    unfold Y U
    refine Jet.ext ?_ ?_ ?_ <;> refine TF.ext fun t x => ?_ <;>
      · simp only [d0_add, d1_add, d2_add, d0_sub, d1_sub, d2_sub, d0_smul, d1_smul, d2_smul, d0_jmul,
          d1_jmul, d2_jmul, d0_pmulJ, d1_pmulJ, d2_pmulJ, ev_add, ev_sub, ev_smul, ev_mul, ev_pmul]
        ring

theorem null_R (i : Fin 2) : W.A ^ 2 • W.R i ∈ nullJets hτ := by
  rw [← h.newR_eq i, newR]
  have h0 : divJ W.D (0 : Fin 2 → Jet τ) = 0 := by
    change dir (W.D 0) (0 : Jet τ) + dir (W.D 1) (0 : Jet τ) = 0
    rw [dir_zero, dir_zero, add_zero]
  have h1 : ∀ k l o, jmul τ (dir (W.D k) (W.Y l)) (W.Y o) ∈ nullJets hτ := fun k l o =>
    jmul_mem_nullJets (dir_mem_realJets (h.smooth_Y l) (h.null_Y l).1 _) (h.null_Y o)
  rw [h0, map_zero, zero_apply, zero_add]
  refine (nullJets hτ).smul_mem _ ?_
  split_ifs
  exacts [(nullJets hτ).sub_mem (h1 _ _ _) (h1 _ _ _), (nullJets hτ).sub_mem (h1 _ _ _) (h1 _ _ _)]

/-- The new state has a small area defect. -/
theorem jacE_ξ' : jacE W.D W.ξ' = d0 (divJ W.D fun i => W.A ^ 2 • W.R i) := by
  have h1 : ∀ i, IsSmooth ((0 : Fin 2 → Jet τ) i) := fun _ => isSmooth_zero
  have h0 : divJ W.D (0 : Fin 2 → Jet τ) = 0 := by
    change dir (W.D 0) (0 : Jet τ) + dir (W.D 1) (0 : Jet τ) = 0
    rw [dir_zero, dir_zero, add_zero]
  have h2 : jacE W.D W.ξ = d0 (divJ W.D (0 : Fin 2 → Jet τ)) := by
    rw [h0, map_zero, ← h.jac]
    simp only [jacE, h.grad_D]
  have h3 := jacE_step h.smooth_ξ h1 h.smooth_w h2 (by rw [h.div_w, h0, neg_zero])
  have h4 : actF W.D W.ξ W.w = W.Y := funext h.actF_w
  rw [h4] at h3
  have h5 : newR W.D 0 W.w W.Y = fun i => W.A ^ 2 • W.R i := funext h.newR_eq
  rw [ξ', h3, h5]

omit h in
theorem force_ξ' (k : Fin 2) : force W.f' W.ξ' k = force W.f W.ξ k - W.A • W.eU k := by
  have h1 : d2 (W.ξ' k) = d2 (W.ξ k) + d2 (W.Y k) := d2_add _ _
  unfold force
  rw [h1]
  unfold f' Y U eU e
  refine TF.ext fun t x => ?_
  simp only [d2_add, d2_smul, d2_pmulJ, ev_add, ev_sub, ev_smul, ev_pmul]
  ring

theorem E_add_q (i : Fin 2) : W.E i + W.n i • W.q = 0 := by
  have h1 := h.unit
  refine TF.ext fun t x => ?_
  have h2 := congrArg (fun a => ev a t x) h.amp
  simp only [ev_add, ev_smul, ev_zero, pn, reduceIte, one_ne_zero] at h2
  unfold q
  fin_cases i
  · simp only [Fin.zero_eta, ev_add, ev_smul, ev_neg, ev_zero]
    linear_combination (-ev (W.E 0) t x) * h1 - W.n 1 * h2
  · simp only [Fin.mk_one, ev_add, ev_smul, ev_neg, ev_zero]
    linear_combination (-ev (W.E 1) t x) * h1 + W.n 0 * h2

/-- The equation at the new state: the pressure force plus the error is a gradient. -/
theorem presE_ξ' (i : Fin 2) : presE W.D W.f' W.ξ' (fun i => W.A ^ 2 • W.gE i) i =
    presE lab W.f W.ξ 0 i + dir (W.D i) ((force W.f W.ξ 0 ⋆ d0 (W.Y 0) + force W.f W.ξ 1 ⋆ d0 (W.Y 1)) +
      W.A • (W.A • (W.p₀ ⊙ W.q)) - (2⁻¹ : ℝ) • ((W.A • (W.p₁ ⊙ (W.A • (W.p₁ ⊙ W.q₂)))))) := by
  have hN := h.A_mul_N
  have hf := h.smooth_force
  have hY := fun k => (h.smooth_Y k).d0
  have sq₁ : IsSmooth (W.p₀ ⊙ W.q) := smooth_p₀.pmul h.smooth_q
  have sq₂ : IsSmooth (W.p₁ ⊙ W.q₂) := smooth_p₁.pmul h.smooth_q₂
  have e1 : ∀ k, dir (W.D i) (force W.f W.ξ k ⋆ d0 (W.Y k)) =
      W.G k i ⋆ d0 (W.Y k) + force W.f W.ξ k ⋆ d0 (W.n i • pmulJ τ W.p₂ (W.V k) + W.A • W.Z i k) := by
    intro k
    rw [dir_tmul (hf k) (hY k), dir_D_flat (h.flat_force k), dir_d0 (h.smooth_Y k)]
    congr 3
    exact h.grad_Y k i
  have e2 : dir (W.D i) (W.A • (W.A • (W.p₀ ⊙ W.q))) =
      W.A • ((W.A * (W.N * W.n i)) • (W.p₁ ⊙ W.q) + W.A • (W.p₀ ⊙ dir (lab i) W.q)) := by
    rw [dir_smul _ (sq₁.smul _), dir_smul _ sq₁, dir_pmulT smooth_p₀ h.smooth_q, dir_D_p₀,
      dir_D_flat h.flat_q, smul_add, map_smul, smul_apply, smul_smul]
  have e3 : dir (W.D i) (W.A • (W.p₁ ⊙ (W.A • (W.p₁ ⊙ W.q₂)))) =
      W.A • ((W.N * W.n i) • (W.p₂ ⊙ (W.A • (W.p₁ ⊙ W.q₂))) + W.p₁ ⊙ (W.A •
        ((W.N * W.n i) • (W.p₂ ⊙ W.q₂) + W.p₁ ⊙ dir (lab i) W.q₂))) := by
    rw [dir_smul _ (smooth_p₁.pmul (sq₂.smul _)), dir_pmulT smooth_p₁ (sq₂.smul _), dir_smul _ sq₂,
      dir_pmulT smooth_p₁ h.smooth_q₂, dir_D_p₁, dir_D_flat h.flat_q₂, smul_pmul, smul_pmul]
  have s1 := (hf 0).tmul (hY 0)
  have s2 := (hf 1).tmul (hY 1)
  rw [dir_sub ((s1.add s2).add ((sq₁.smul _).smul _)) (((smooth_p₁.pmul (sq₂.smul _)).smul _).smul _),
    dir_add (s1.add s2) ((sq₁.smul _).smul _), dir_add s1 s2,
    dir_smul _ ((smooth_p₁.pmul (sq₂.smul _)).smul _), e1, e1, e2, e3]
  unfold presE
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h.grad_ξ', h.grad_ξ', force_ξ', force_ξ', force_ξ']
  refine TF.ext fun t x => ?_
  have hE := congrArg (fun a => ev a t x) (h.E_add_q i)
  have h2 : ev W.q₂ t x = ev (d0 (W.V 0)) t x * ev (W.e 0) t x + ev (d0 (W.V 1)) t x * ev (W.e 1) t x := by
    rw [q₂, ev_add, ev_mul, ev_mul]
  simp only [E, ev_add, ev_smul, ev_mul, ev_zero] at hE
  simp only [gE, eU, Y, U, d0_add, d0_smul, d0_pmulJ, ev_add, ev_sub, ev_smul, ev_mul, ev_pmul, Pi.zero_apply,
    ev_zero]
  rw [h2]
  set A := W.A
  set N := W.N
  linear_combination (-(A * W.p₁ x)) * hE + (A * W.n i * W.p₁ x * W.p₂ x *
    (ev (d0 (W.V 0)) t x * ev (W.e 0) t x + ev (d0 (W.V 1)) t x * ev (W.e 1) t x) -
    A * W.n i * W.p₁ x * ev W.q t x) * hN

theorem flat_presE (i : Fin 2) : Flat (presE lab W.f W.ξ 0 i) := by
  have h1 := fun k => flat_tmul (h.flat_F k i) (h.flat_force k)
  have h2 : Flat (∑ k, d0 (grad lab W.ξ k i) ⋆ force W.f W.ξ k) := by
    rw [Fin.sum_univ_two]; exact (h1 0).add (h1 1)
  intro s
  rw [presE, Pi.zero_apply, add_zero]
  exact ((h.flat_force i).add h2) s

theorem smooth_gE (i : Fin 2) : IsSmooth (W.gE i) := by
  have hF := fun k => (h.smooth_grad k i).d0
  have hS := fun k => (h.smooth_S k).d2
  have hS' := fun k => (h.smooth_S k).d0
  have hV := fun k => (h.smooth_V k).d0
  have hU : ∀ k, IsSmooth (W.eU k) := fun k =>
    (smooth_p₁.pmul (h.smooth_e k)).add ((smooth_p₀.pmul (hS k)).smul _)
  have h1 := smooth_p₀.pmul ((hS i).add (((hF 0).tmul (hS 0)).add ((hF 1).tmul (hS 1)))) (p := W.p₀)
  have h2 := (smooth_p₂.pmul (smooth_p₀.pmul (((hV 0).tmul (hS 0)).add ((hV 1).tmul (hS 1)))
    (p := W.p₀)) (p := W.p₂)).smul (W.n i)
  have h3 := ((h.smooth_Z i 0).d0.tmul (hU 0)).add ((h.smooth_Z i 1).d0.tmul (hU 1))
  have h4 := smooth_p₀.pmul (((h.smooth_G 0 i).tmul (hS' 0)).add ((h.smooth_G 1 i).tmul (hS' 1)))
    (p := W.p₀)
  have h5 := (smooth_p₀.pmul (h.smooth_q.dir (lab i)) (p := W.p₀)).sub
    ((smooth_p₁.pmul (smooth_p₁.pmul (h.smooth_q₂.dir (lab i)) (p := W.p₁)) (p := W.p₁)).smul 2⁻¹)
  exact (((h1.add h2).add h3).add h4).add h5

theorem curl_ξ' : curlT W.D (presE W.D W.f' W.ξ' fun i => W.A ^ 2 • W.gE i) = 0 := by
  have hf := h.smooth_force
  have hY := fun k => (h.smooth_Y k).d0
  set φ : TF τ := (force W.f W.ξ 0 ⋆ d0 (W.Y 0) + force W.f W.ξ 1 ⋆ d0 (W.Y 1)) +
      W.A • (W.A • (W.p₀ ⊙ W.q)) - (2⁻¹ : ℝ) • ((W.A • (W.p₁ ⊙ (W.A • (W.p₁ ⊙ W.q₂))))) with hφ
  have sφ : IsSmooth φ := ((((hf 0).tmul (hY 0)).add ((hf 1).tmul (hY 1))).add
    (((smooth_p₀.pmul h.smooth_q).smul _).smul _)).sub
      (((smooth_p₁.pmul ((smooth_p₁.pmul h.smooth_q₂).smul _)).smul _).smul _)
  have h1 : (presE W.D W.f' W.ξ' fun i => W.A ^ 2 • W.gE i) =
      fun i => presE lab W.f W.ξ 0 i + dir (W.D i) φ := funext h.presE_ξ'
  have h2 : ∀ i, IsSmooth (presE lab W.f W.ξ 0 i) :=
    isSmooth_presE h.smooth_f h.smooth_ξ fun _ => isSmooth_zero
  have h3 := h.curl
  rw [h1]
  unfold curlT at h3 ⊢
  rw [dir_add (h2 1) (sφ.dir _), dir_add (h2 0) (sφ.dir _), dir_D_flat (h.flat_presE 1),
    dir_D_flat (h.flat_presE 0), dir_comm sφ (W.D 0) (W.D 1), add_sub_add_right_eq_sub, h3]

/-- The explicit wave gives a valid starting state for the Newton iteration. -/
theorem valid : NState.Valid hτ W.D W.f'
    ⟨W.ξ', fun i => W.A ^ 2 • W.gE i, fun i => W.A ^ 2 • W.R i⟩ where
  smooth_ξ := h.smooth_ξ'
  real_ξ := h.real_ξ'
  smooth_g i := (h.smooth_gE i).smul _
  smooth_r i := (h.smooth_R i).smul _
  null_r := h.null_R
  curl := h.curl_ξ'
  det := h.jacE_ξ'

/-- The derivatives of the pressure force after the wave is added. -/
theorem dir_force' (k j : Fin 2) : dir (W.D j) (force W.f' W.ξ' k) =
    W.G k j - W.n j • (W.p₂ ⊙ W.e k) + W.A • W.H k j := by
  have h1 : force W.f' W.ξ' k = (force W.f W.ξ k + W.A • (W.p₁ ⊙ W.σ k)) - d2 (W.Y k) := by
    have h2 : d2 (W.ξ' k) = d2 (W.ξ k) + d2 (W.Y k) := d2_add _ _
    unfold force f'
    rw [h2]; abel
  have sσ : IsSmooth (W.p₁ ⊙ W.σ k) := smooth_p₁.pmul (h.smooth_σ k)
  have h3 : dir (W.D j) (d2 (W.Y k)) = d2 (W.n j • pmulJ τ W.p₂ (W.V k) + W.A • W.Z j k) := by
    rw [dir_d2 (h.smooth_Y k)]; exact congrArg d2 (h.grad_Y k j)
  have hN := h.A_mul_N
  rw [h1, dir_sub ((h.smooth_force k).add (sσ.smul _)) (h.smooth_Y k).d2, h3,
    dir_add (h.smooth_force k) (sσ.smul _), dir_D_flat (h.flat_force k), dir_smul _ sσ,
    dir_pmulT smooth_p₁ (h.smooth_σ k), dir_D_p₁, dir_D_flat (h.flat_σ k), smul_pmul]
  unfold G H e
  refine TF.ext fun t x => ?_
  simp only [d2_add, d2_smul, d2_pmulJ, ev_add, ev_sub, ev_smul, ev_pmul]
  linear_combination (W.n j * W.p₂ x * ev (W.σ k) t x) * hN

/-- The matrix `Fᵀ DG` is symmetric. -/
theorem symm_GF : W.G 1 0 + (d0 (grad lab W.ξ 0 1) ⋆ W.G 0 0 + d0 (grad lab W.ξ 1 1) ⋆ W.G 1 0) =
    W.G 0 1 + (d0 (grad lab W.ξ 0 0) ⋆ W.G 0 1 + d0 (grad lab W.ξ 1 0) ⋆ W.G 1 1) := by
  have hf := h.smooth_force
  have hF := fun k i => (h.smooth_grad k i).d0
  have hc : ∀ k, dir (lab 0) (d0 (grad lab W.ξ k 1)) = dir (lab 1) (d0 (grad lab W.ξ k 0)) := fun k => by
    rw [dir_d0 (h.smooth_grad k 1), dir_d0 (h.smooth_grad k 0)]
    exact congrArg d0 (dir_comm (h.smooth_ξ k) _ _)
  have h1 : ∀ i j, dir (lab j) (presE lab W.f W.ξ 0 i) = W.G i j +
      ((dir (lab j) (d0 (grad lab W.ξ 0 i)) ⋆ force W.f W.ξ 0 + d0 (grad lab W.ξ 0 i) ⋆ W.G 0 j) +
        (dir (lab j) (d0 (grad lab W.ξ 1 i)) ⋆ force W.f W.ξ 1 + d0 (grad lab W.ξ 1 i) ⋆ W.G 1 j)) := by
    intro i j
    rw [presE, Pi.zero_apply, add_zero, Fin.sum_univ_two,
      dir_add (hf i) (((hF 0 i).tmul (hf 0)).add ((hF 1 i).tmul (hf 1))),
      dir_add ((hF 0 i).tmul (hf 0)) ((hF 1 i).tmul (hf 1)), dir_tmul (hF 0 i) (hf 0),
      dir_tmul (hF 1 i) (hf 1)]
    rfl
  have h2 := h.curl
  rw [curlT, h1, h1, hc, hc, sub_eq_zero] at h2
  refine TF.ext fun t x => ?_
  have h3 := congrArg (fun a => ev a t x) h2
  simp only [ev_add, ev_mul] at h3 ⊢
  linear_combination h3

end Good

end WaveData

end TruthMines.BoussinesqPlaneBlowup
