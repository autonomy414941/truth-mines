import TruthMines.BoussinesqPlaneBlowup.ImproveContext

/-!
# From the radial expression and the cross product to the pair itself

If the radial expression and the cross product of a pair of jets, with all derivatives up to order
`k`, are small relative to a weight, then so is the pair, with the same number of derivatives.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup.Improve

variable {B : ℕ → ℕ} {m₁ K : ℕ}

/-- The exponent for the coefficients of the vector problem. -/
def expM (B : ℕ → ℕ) : ℕ := B 0 + B 1 + 2

namespace Ctx

variable (c : Ctx B m₁ K)

theorem two_le_M : 2 ≤ c.P ^ expM B := by
  have h1 : c.P ^ 1 ≤ c.P ^ expM B :=
    pow_le_pow_right₀ (by linarith [c.two_le]) (by unfold expM; omega)
  rw [pow_one] at h1
  exact c.two_le.trans h1

theorem abs_t_le (i : Fin 2) (t : Time c.τ) (z : UnitAddCircle) :
    (|ev (d0 (c.t i)) t (c.a.1, c.a.2, z)| ≤ c.P ^ (B 1 + 1) ∧
      |ev (d1 (c.t i)) t (c.a.1, c.a.2, z)| ≤ c.P ^ (B 1 + 1)) ∧
      |ev (d2 (c.t i)) t (c.a.1, c.a.2, z)| ≤ c.P ^ (B 1 + 1) := by
  have h := c.supt 0 i
  obtain ⟨b0, h0, h0'⟩ := h.h0.2 [] le_rfl
  obtain ⟨b1, h1, h1'⟩ := h.h1.2 [] le_rfl
  obtain ⟨b2, h2, h2'⟩ := h.h2.2 [] le_rfl
  exact ⟨⟨(h0' t z).trans (h0 t t.2), (h1' t z).trans (h1 t t.2)⟩, (h2' t z).trans (h2 t t.2)⟩

/-- The curve `T = n^⊥ + ∂_⊥ ξ` at one phase. -/
theorem curve (z : UnitAddCircle) : ImproveCurve c.τ (c.P ^ expM B) c.V
    (fun t => -c.n 1 + line c.hτ (c.a.1, c.a.2, z) (d0 (c.t 0)) t)
    (line c.hτ (c.a.1, c.a.2, z) (d1 (c.t 0))) (line c.hτ (c.a.1, c.a.2, z) (d2 (c.t 0)))
    (fun t => c.n 0 + line c.hτ (c.a.1, c.a.2, z) (d0 (c.t 1)) t)
    (line c.hτ (c.a.1, c.a.2, z) (d1 (c.t 1))) (line c.hτ (c.a.1, c.a.2, z) (d2 (c.t 1)))
    (line c.hτ (c.a.1, c.a.2, z) c.β) := by
  have hP : 1 ≤ c.P := by linarith [c.two_le]
  have hr : ∀ i, c.t i ∈ realJets c.hτ := fun i => dir_mem_realJets (c.smooth_ξ i) (c.real i) _
  have h1 : c.P ^ (B 1 + 1) ≤ c.P ^ expM B := pow_le_pow_right₀ hP (by unfold expM; omega)
  have h2 : 1 + c.P ^ (B 1 + 1) ≤ c.P ^ expM B := by
    have h3 : c.P ^ (B 1 + 1 + 1) ≤ c.P ^ expM B := pow_le_pow_right₀ hP (by unfold expM; omega)
    have h4 : 1 ≤ c.P ^ (B 1 + 1) := one_le_pow₀ hP
    rw [pow_succ] at h3
    nlinarith [c.two_le]
  have hβ : ∀ t : Time c.τ, |ev c.β t (c.a.1, c.a.2, z)| ≤ c.P ^ (B 1 + 1) := fun t => by
    obtain ⟨b, h0, h0'⟩ := (c.supβ 0).2 [] le_rfl
    exact (h0' t z).trans (h0 t t.2)
  exact
    { dp := fun t ht => (line_deriv _ (hr 0) t ht).const_add _
      dp1 := line_deriv' _ (hr 0)
      dq := fun t ht => (line_deriv _ (hr 1) t ht).const_add _
      dq1 := line_deriv' _ (hr 1)
      cp2 := (continuous_line _ _ _).continuousOn
      cq2 := (continuous_line _ _ _).continuousOn
      bp := fun t ht => by
        rw [line_of_mem c.hτ _ _ ht]
        exact (improve_abs_add (by rw [abs_neg]; exact c.n1) (c.abs_t_le 0 ⟨t, ht⟩ z).1.1).trans h2
      bp1 := fun t ht => by
        rw [line_of_mem c.hτ _ _ ht]; exact (c.abs_t_le 0 ⟨t, ht⟩ z).1.2.trans h1
      bp2 := fun t ht => by
        rw [line_of_mem c.hτ _ _ ht]; exact (c.abs_t_le 0 ⟨t, ht⟩ z).2.trans h1
      bq := fun t ht => by
        rw [line_of_mem c.hτ _ _ ht]
        exact (improve_abs_add c.n0 (c.abs_t_le 1 ⟨t, ht⟩ z).1.1).trans h2
      bq1 := fun t ht => by
        rw [line_of_mem c.hτ _ _ ht]; exact (c.abs_t_le 1 ⟨t, ht⟩ z).1.2.trans h1
      bq2 := fun t ht => by
        rw [line_of_mem c.hτ _ _ ht]; exact (c.abs_t_le 1 ⟨t, ht⟩ z).2.trans h1
      bβ := fun t ht => by
        rw [line_of_mem c.hτ _ _ ht]; exact (hβ ⟨t, ht⟩).trans h1
      low := fun t ht => by
        rw [line_of_mem c.hτ _ _ ht, line_of_mem c.hτ _ _ ht]
        refine (c.low ⟨t, ht⟩ z).trans ?_
        have h5 : c.P ^ B 0 ≤ c.P ^ expM B := pow_le_pow_right₀ hP (by unfold expM; omega)
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
      pot := fun t ht => by
        have ht' := Ico_subset_Icc_self ht
        simp only [line_of_mem c.hτ _ _ ht']
        have h6 := c.pot ⟨t, ht'⟩ z ht.2
        have h7 : ev c.β ⟨t, ht'⟩ (c.a.1, c.a.2, z) =
            -ev (dir (perp c.n) c.ϑ) ⟨t, ht'⟩ (c.a.1, c.a.2, z) := ev_neg _ _ _
        rw [h7]
        exact h6 }

end Ctx

/-- The case without derivatives. -/
theorem step_zero (C : ℕ) (c : Ctx B m₁ K) (m : ℕ) {u : Fin 2 → Jet c.τ}
    (hs : ∀ i, IsSmooth (u i)) (hu : ∀ i, u i ∈ nullJets c.hτ)
    (hR : Upto (c.F m) c.P c.a 0 C (rad c.n c.t c.β u))
    (hh : UptoJ (c.S m) (c.F m) c.P c.a 0 C (crossJ c.n c.t u)) (i : Fin 2) :
    UptoJ (c.S m) (c.F m) c.P c.a 0 (34 * expM B + C + 2) (u i) := by
  have hP0 : 0 < c.P := by linarith [c.two_le]
  have hP : 1 ≤ c.P := by linarith [c.two_le]
  have hG := c.G_nonneg
  obtain ⟨w1, w2, hw⟩ := c.weight m
  obtain ⟨b, ⟨ψ₁, c₁, p₁, d₁, e₁⟩, hb⟩ := hR.2 [] le_rfl
  obtain ⟨b₀, f₀, hb₀⟩ := hh.h0.2 [] le_rfl
  obtain ⟨b₁, f₁, hb₁⟩ := hh.h1.2 [] le_rfl
  obtain ⟨b₂, ⟨ψ₂, c₂, p₂, d₂, e₂⟩, hb₂⟩ := hh.h2.2 [] le_rfl
  set X := 2 * c.P ^ C * c.G with hX
  set ψ : ℝ → ℝ := fun t => ψ₁ t + ψ₂ t with hψ
  have cψ : Continuous ψ := c₁.add c₂
  have pψ : ∀ t, 0 ≤ ψ t := fun t => add_nonneg (p₁ t) (p₂ t)
  have hX0 : 0 ≤ X := by positivity
  have iψ : ∫ t in (0 : ℝ)..c.τ, ψ t ≤ X := by
    rw [hψ, intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _)]
    calc _ ≤ c.P ^ C * c.G + c.P ^ C * c.G := add_le_add e₁ e₂
      _ = X := by rw [hX]; ring
  set M := c.P ^ expM B with hM
  have hM2 : 2 ≤ M := c.two_le_M
  have hΛM : c.Λ ≤ M := c.Λ_le.trans (pow_le_pow_right₀ hP (by unfold expM; omega))
  have key : ∀ z : UnitAddCircle, ∀ t ∈ Icc 0 c.τ, _ := fun z =>
    improve_vector (X := X) (ψ := ψ) (w := c.W m) c.time_le c.hτ hM2 hw c.one_le_Λ hΛM (c.curve z)
      (line_deriv _ (hu 0).1) (line_deriv' _ (hu 0).1) (line_deriv _ (hu 1).1)
      (line_deriv' _ (hu 1).1) (continuous_line _ _ _).continuousOn
      (continuous_line _ _ _).continuousOn (line_initial _ (hu 0)) (line_final _ (hu 0))
      (line_initial _ (hu 1)) (line_final _ (hu 1)) cψ pψ iψ
      (fun t ht => by
        have h1 := (hb₀ ⟨t, ht⟩ z).trans (f₀ t ht)
        have h2 : c.P ^ C * (c.G * c.W m t) ≤ X * c.W m t := by
          have := c.W_pos m ht
          rw [hX]
          nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hP0.le C) hG) this.le]
        refine (le_of_eq (congrArg abs ?_)).trans (h1.trans h2)
        simp only [line_of_mem c.hτ _ _ ht, dirs_nil, crossJ, aJ, d0_sub, d0_add, d0_smul, d0_jmul,
          ev_sub, ev_add, ev_smul, ev_mul]
        ring)
      (fun t ht => by
        have h1 := (hb₁ ⟨t, ht⟩ z).trans (f₁ t ht)
        have h2 : c.P ^ C * (c.G * c.W m t) ≤ X * c.W m t := by
          have := c.W_pos m ht
          rw [hX]
          nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hP0.le C) hG) this.le]
        refine (le_of_eq (congrArg abs ?_)).trans (h1.trans h2)
        simp only [line_of_mem c.hτ _ _ ht, dirs_nil, crossJ, aJ, d1_sub, d1_add, d1_smul, d1_jmul,
          ev_sub, ev_add, ev_smul, ev_mul]
        ring)
      (fun t ht => by
        have h1 := (hb₂ ⟨t, ht⟩ z).trans (d₂ t ht)
        have h2 : ψ₂ t * c.W m t ≤ ψ t * c.W m t := by
          have := c.W_pos m ht
          have h3 := p₁ t
          simp only [hψ]
          nlinarith
        refine (le_of_eq (congrArg abs ?_)).trans (h1.trans h2)
        simp only [line_of_mem c.hτ _ _ ht, dirs_nil, crossJ, aJ, d2_sub, d2_add, d2_smul, d2_jmul,
          ev_sub, ev_add, ev_smul, ev_mul]
        ring)
      (fun t ht => by
        have h1 := (hb ⟨t, ht⟩ z).trans (d₁ t ht)
        have h2 : ψ₁ t * c.W m t ≤ ψ t * c.W m t := by
          have := c.W_pos m ht
          have h3 := p₂ t
          simp only [hψ]
          nlinarith
        refine (le_of_eq (congrArg abs ?_)).trans (h1.trans h2)
        simp only [line_of_mem c.hτ _ _ ht, dirs_nil, rad, aT, ev_sub, ev_add, ev_smul, ev_mul]
        ring)
  have hMX : M ^ 34 * X ≤ c.P ^ (34 * expM B + C + 2) * c.G := by
    have e : M ^ 34 * X = c.P ^ (34 * expM B + C) * 2 * c.G := by
      rw [hM, hX, pow_add, mul_comm 34, pow_mul]; ring
    rw [e, pow_add _ _ 2]
    have : (2 : ℝ) ≤ c.P ^ 2 := by nlinarith [c.two_le]
    gcongr
  have hMX2 : M ^ 34 * (X + X) ≤ c.P ^ (34 * expM B + C + 2) * c.G := by
    have e : M ^ 34 * (X + X) = c.P ^ (34 * expM B + C) * 4 * c.G := by
      rw [hM, hX, pow_add, mul_comm 34, pow_mul]; ring
    rw [e, pow_add _ _ 2]
    have : (4 : ℝ) ≤ c.P ^ 2 := by nlinarith [c.two_le]
    gcongr
  have fin0 : ∀ g : TF c.τ, IsSmooth g → (∀ z : UnitAddCircle, ∀ t (ht : t ∈ Icc 0 c.τ),
      |line c.hτ (c.a.1, c.a.2, z) g t| ≤ M ^ 34 * X * c.W m t) →
      Upto (c.S m) c.P c.a 0 (34 * expM B + C + 2) g := fun g hg h => ⟨hg, fun w hw => by
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    refine ⟨fun t => M ^ 34 * X * c.W m t, fun t ht => ?_, fun t z => ?_⟩
    · exact (mul_le_mul_of_nonneg_right hMX (c.W_pos m ht).le).trans (le_of_eq (mul_assoc _ _ _))
    · have := h z t t.2
      rwa [line_of_mem c.hτ _ _ t.2] at this⟩
  have fin2 : ∀ g : TF c.τ, IsSmooth g → (∀ z : UnitAddCircle, ∀ t (ht : t ∈ Icc 0 c.τ),
      |line c.hτ (c.a.1, c.a.2, z) g t| ≤ M ^ 34 * (ψ t + X) * c.W m t) →
      Upto (c.F m) c.P c.a 0 (34 * expM B + C + 2) g := fun g hg h => ⟨hg, fun w hw => by
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    refine ⟨fun t => M ^ 34 * (ψ t + X) * c.W m t, ⟨fun t => M ^ 34 * (ψ t + X),
      by fun_prop, fun t => ?_, fun t _ => le_rfl, ?_⟩, fun t z => ?_⟩
    · have := pψ t
      positivity
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (cψ.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      refine le_trans ?_ hMX2
      have : c.τ * X ≤ 1 * X := by gcongr; exact c.time_le
      gcongr
      linarith
    · have := h z t t.2
      rwa [line_of_mem c.hτ _ _ t.2] at this⟩
  fin_cases i
  · exact ⟨hs 0, fin0 _ (hs 0).d0 fun z t ht => (key z t ht).1.1,
      fin0 _ (hs 0).d1 fun z t ht => (key z t ht).2.1.1,
      fin2 _ (hs 0).d2 fun z t ht => (key z t ht).2.2.1⟩
  · exact ⟨hs 1, fin0 _ (hs 1).d0 fun z t ht => (key z t ht).1.2,
      fin0 _ (hs 1).d1 fun z t ht => (key z t ht).2.1.2,
      fin2 _ (hs 1).d2 fun z t ht => (key z t ht).2.2.2⟩

/-- The derivative of the radial expression. -/
theorem dir_rad {τ : ℝ} {n : Fin 2 → ℝ} {t u : Fin 2 → Jet τ} {β : TF τ} (ht : ∀ i, IsSmooth (t i))
    (hu : ∀ i, IsSmooth (u i)) (hβ : IsSmooth β) (e : Shifts) :
    rad n t β (fun i => dir e (u i)) = dir e (rad n t β u) -
      (d0 (dir e (t 0)) ⋆ d2 (u 0) + d0 (dir e (t 1)) ⋆ d2 (u 1) -
        (d2 (dir e (t 0)) ⋆ d0 (u 0) + d2 (dir e (t 1)) ⋆ d0 (u 1)) - dir e β ⋆ d0 (u 1)) := by
  have hA : ∀ c i, IsSmooth (aT c (d0 (t i)) (d2 (u i))) := fun c i =>
    ((hu i).d2.smul c).add ((ht i).d0.tmul (hu i).d2)
  have hB : ∀ i, IsSmooth (d2 (t i) ⋆ d0 (u i)) := fun i => (ht i).d2.tmul (hu i).d0
  have hdA : ∀ c i, dir e (aT c (d0 (t i)) (d2 (u i))) = c • d2 (dir e (u i)) +
      (d0 (dir e (t i)) ⋆ d2 (u i) + d0 (t i) ⋆ d2 (dir e (u i))) := fun c i => by
    rw [aT, dir_add ((hu i).d2.smul c) ((ht i).d0.tmul (hu i).d2), dir_smul c (hu i).d2,
      dir_tmul (ht i).d0 (hu i).d2, dir_d2 (hu i), dir_d0 (ht i)]
  have hdB : ∀ i, dir e (d2 (t i) ⋆ d0 (u i)) =
      d2 (dir e (t i)) ⋆ d0 (u i) + d2 (t i) ⋆ d0 (dir e (u i)) := fun i => by
    rw [dir_tmul (ht i).d2 (hu i).d0, dir_d2 (ht i), dir_d0 (hu i)]
  have h : dir e (rad n t β u) = (-n 1) • d2 (dir e (u 0)) +
        (d0 (dir e (t 0)) ⋆ d2 (u 0) + d0 (t 0) ⋆ d2 (dir e (u 0))) +
        (n 0 • d2 (dir e (u 1)) + (d0 (dir e (t 1)) ⋆ d2 (u 1) + d0 (t 1) ⋆ d2 (dir e (u 1)))) -
      (d2 (dir e (t 0)) ⋆ d0 (u 0) + d2 (t 0) ⋆ d0 (dir e (u 0)) +
        (d2 (dir e (t 1)) ⋆ d0 (u 1) + d2 (t 1) ⋆ d0 (dir e (u 1)))) -
      (dir e β ⋆ d0 (u 1) + β ⋆ d0 (dir e (u 1))) := by
    rw [rad, dir_sub (((hA _ 0).add (hA _ 1)).sub ((hB 0).add (hB 1))) (hβ.tmul (hu 1).d0),
      dir_sub ((hA _ 0).add (hA _ 1)) ((hB 0).add (hB 1)), dir_add (hA _ 0) (hA _ 1),
      dir_add (hB 0) (hB 1), hdA, hdA, hdB, hdB, dir_tmul hβ (hu 1).d0, dir_d0 (hu 1)]
  rw [h]
  refine TF.ext fun s x => ?_
  simp only [rad, aT, ev_add, ev_sub, ev_smul, ev_mul]
  ring

/-- The derivative of the cross product. -/
theorem dir_crossJ {τ : ℝ} {n : Fin 2 → ℝ} {t u : Fin 2 → Jet τ} (ht : ∀ i, IsSmooth (t i))
    (hu : ∀ i, IsSmooth (u i)) (e : Shifts) :
    crossJ n t (fun i => dir e (u i)) = dir e (crossJ n t u) -
      (jmul τ (dir e (t 0)) (u 1) - jmul τ (dir e (t 1)) (u 0)) := by
  have hA : ∀ c i j, IsSmooth (aJ c (t i) (u j)) := fun c i j =>
    ((hu j).smul c).add ((ht i).jmul (hu j))
  have hdA : ∀ c i j, dir e (aJ c (t i) (u j)) = c • dir e (u j) +
      (jmul τ (dir e (t i)) (u j) + jmul τ (t i) (dir e (u j))) := fun c i j => by
    rw [aJ, dir_add ((hu j).smul c) ((ht i).jmul (hu j)), dir_smul c (hu j), dir_jmul (ht i) (hu j)]
  rw [crossJ, crossJ, dir_sub (hA _ 0 1) (hA _ 1 0), hdA, hdA, aJ, aJ]
  abel

/-- Commuting a derivative with the two expressions costs only lower order terms. -/
theorem step_commute (k C : ℕ) : ∃ E : ℕ, ∀ (c : Ctx B m₁ K) (m : ℕ) (u : Fin 2 → Jet c.τ),
    (∀ i, IsSmooth (u i)) → (∀ i, UptoJ (c.S m) (c.F m) c.P c.a k C (u i)) →
    Upto (c.F m) c.P c.a (k + 1) C (rad c.n c.t c.β u) →
    UptoJ (c.S m) (c.F m) c.P c.a (k + 1) C (crossJ c.n c.t u) → ∀ j : Fin 3,
    Upto (c.F m) c.P c.a k E (rad c.n c.t c.β fun i => dir (ax j) (u i)) ∧
      UptoJ (c.S m) (c.F m) c.P c.a k E (crossJ c.n c.t fun i => dir (ax j) (u i)) := by
  apply Exists.intro
  intro c m u hs hu hR hh j
  have hP := c.two_le
  have sS := c.scaleS m
  have sF := c.scaleF m
  have hE := c.S_F m
  have ht : ∀ i, UptoJ (supS c.τ) (supS c.τ) c.P c.a k (B (k + 1 + 1) + 1) (dir (ax j) (c.t i)) :=
    fun i => (c.supt (k + 1) i).dir_ax j
  have h1 := ((hR.dir_ax j).sub sF hP ((((((ht 0).h0.tmul sF hP (hu 0).h2).add sF hP
    ((ht 1).h0.tmul sF hP (hu 1).h2))).sub sF hP ((((ht 0).h2.tmul sS hP (hu 0).h0).add sS hP
    ((ht 1).h2.tmul sS hP (hu 1).h0)).scale hE hP)).sub sF hP
    ((((c.supβ (k + 1)).dir_ax j).tmul sS hP (hu 1).h0).scale hE hP)))
  have h2 := (hh.dir_ax j).sub sS sF hP (((ht 0).jmul sS sF hE hP (hu 1)).sub sS sF hP
    ((ht 1).jmul sS sF hE hP (hu 0)))
  rw [dir_rad c.smooth_t hs c.smooth_β, dir_crossJ c.smooth_t hs]
  exact ⟨h1.mono sF hP le_rfl (Nat.le_add_right _ _),
    h2.mono sS sF hP le_rfl (Nat.le_add_left _ _)⟩

/-- **The pair is controlled by its radial expression and its cross product.** -/
theorem step (k : ℕ) : ∀ C : ℕ, ∃ E : ℕ, ∀ (c : Ctx B m₁ K) (m : ℕ) (u : Fin 2 → Jet c.τ),
    (∀ i, IsSmooth (u i)) → (∀ i, u i ∈ nullJets c.hτ) →
    Upto (c.F m) c.P c.a k C (rad c.n c.t c.β u) →
    UptoJ (c.S m) (c.F m) c.P c.a k C (crossJ c.n c.t u) →
    ∀ i, UptoJ (c.S m) (c.F m) c.P c.a k E (u i) := by
  induction k with
  | zero => exact fun C => ⟨_, fun c m u hs hu hR hh i => step_zero C c m hs hu hR hh i⟩
  | succ k ih =>
    intro C
    obtain ⟨E₁, h₁⟩ := ih C
    obtain ⟨E₂, h₂⟩ := step_commute (B := B) (m₁ := m₁) (K := K) k (E₁ + C)
    obtain ⟨E₃, h₃⟩ := ih E₂
    refine ⟨E₁ + E₃, fun c m u hs hu hR hh i => ?_⟩
    have hP := c.two_le
    have sS := c.scaleS m
    have sF := c.scaleF m
    have g₁ := h₁ c m u hs hu (hR.mono sF hP (Nat.le_succ k) le_rfl)
      (hh.mono sS sF hP (Nat.le_succ k) le_rfl)
    have g₂ := h₂ c m u hs (fun i => (g₁ i).mono sS sF hP le_rfl (Nat.le_add_right _ _))
      (hR.mono sF hP le_rfl (Nat.le_add_left _ _)) (hh.mono sS sF hP le_rfl (Nat.le_add_left _ _))
    exact ((g₁ i).mono sS sF hP (Nat.zero_le _) le_rfl).succ_of sS sF hP fun j =>
      h₃ c m _ (fun i => (hs i).dir _) (fun i => dir_mem_nullJets (hs i) (hu i) _) (g₂ j).1
        (g₂ j).2 i

end TruthMines.BoussinesqPlaneBlowup.Improve
