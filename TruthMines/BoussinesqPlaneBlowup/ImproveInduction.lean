import TruthMines.BoussinesqPlaneBlowup.ImproveStep

/-!
# The oscillation gains powers of the frequency

If the oscillation of the wave is small relative to the weight of index `m`, then the two identities
for its radial expression and its cross product give the same with the weight of index `m + 1`, at
the cost of one derivative.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup.Improve

variable {B : ℕ → ℕ} {m₁ K : ℕ}

namespace Ctx

variable (c : Ctx B m₁ K)

theorem gainS (m : ℕ) : ∀ X b, 0 ≤ X → c.S m X b → c.S (m + 1) X fun t => c.N⁻¹ * b t :=
  fun X b hX h t ht => by
    have h1 := mul_le_mul_of_nonneg_left (h t ht) (inv_pos.mpr c.N_pos).le
    have h2 := mul_le_mul_of_nonneg_left (c.gain m t ht) (mul_nonneg hX c.G_nonneg)
    calc _ ≤ c.N⁻¹ * (X * (c.G * c.W m t)) := h1
      _ = X * c.G * (c.N⁻¹ * c.W m t) := by ring
      _ ≤ X * c.G * c.W (m + 1) t := h2
      _ = _ := by ring

theorem gainF (m : ℕ) : ∀ X b, 0 ≤ X → c.F m X b → c.F (m + 1) X fun t => c.N⁻¹ * b t := by
  rintro X b - ⟨ψ, h1, h2, h3, h4⟩
  refine ⟨ψ, h1, h2, fun t ht => ?_, h4⟩
  have h5 := mul_le_mul_of_nonneg_left (h3 t ht) (inv_pos.mpr c.N_pos).le
  have h6 := mul_le_mul_of_nonneg_left (c.gain m t ht) (h2 t)
  calc _ ≤ c.N⁻¹ * (ψ t * c.W m t) := h5
    _ = ψ t * (c.N⁻¹ * c.W m t) := by ring
    _ ≤ _ := h6

theorem forceS_f {m : ℕ} (hm : m ≤ m₁) {k : ℕ} (hk : k ≤ K) (i : Fin 2) :
    Upto (c.S m) c.P c.a k 1 (c.f i) :=
  ⟨c.smooth_f i, fun w hw => ⟨fun t => c.P ^ 1 * (c.G * c.W m t), fun _ _ => le_rfl,
    c.force m hm w (hw.trans hk) i⟩⟩

theorem supZ (k : ℕ) (i : Fin 2) : UptoJ (supS c.τ) (supS c.τ) c.P c.a k (B (k + 1)) (c.Z i) :=
  (c.supξ (k + 1) i).dir_ax 2

/-- The oscillation is small of order `N⁻¹`. -/
theorem supNZ (k : ℕ) (i : Fin 2) :
    UptoJ (supS c.τ) (supS c.τ) c.P c.a k (B k) (c.N • c.Z i) :=
  UptoJ.of_norm ((c.smooth_Z i).smul _) fun w hw => by
    rw [dirs_smul _ (c.smooth_Z i), norm_smul, Real.norm_of_nonneg c.N_pos.le]
    exact c.bound_Z k w hw i

theorem supNosct (k : ℕ) (i : Fin 2) :
    UptoJ (supS c.τ) (supS c.τ) c.P c.a k (B (k + 1) + 1) (c.N • oscJ (c.t i)) := by
  have h1 : c.N • oscJ (c.t i) = c.N • c.t i - zmeanJ c.τ (c.N • c.t i) := by
    rw [oscJ, map_smul, smul_sub]
  have h2 : dir (ax 2) (c.N • c.t i) = dir (perp c.n) (c.N • c.Z i) := by
    rw [dir_smul _ (c.smooth_t i), dir_smul _ (c.smooth_Z i), t, dir_comm (c.smooth_ξ i)]; rfl
  rw [h1]
  refine UptoJ.osc ((c.smooth_t i).smul _) ?_
  rw [h2]
  exact (c.supNZ (k + 1) i).dir_perp (isScale_supS _) (isScale_supS _) c.two_le c.n0 c.n1

theorem supNoscd2 (k : ℕ) (i : Fin 2) :
    Upto (supS c.τ) c.P c.a k (B k) (c.N • osc (d2 (c.ξ i))) := by
  have h1 : c.N • osc (d2 (c.ξ i)) = d2 (c.N • c.ξ i) - zmean c.τ (d2 (c.N • c.ξ i)) := by
    rw [osc, d2_smul, map_smul, smul_sub]
  have hs : IsSmooth (c.N • c.ξ i) := (c.smooth_ξ i).smul _
  rw [h1]
  refine Upto.osc hs.d2 ?_
  rw [dir_d2 hs, dir_smul _ (c.smooth_ξ i)]
  exact (c.supNZ k i).h2

end Ctx

/-- The cross product with the oscillation gains a factor `N⁻¹`. -/
theorem crossJ_gain (k C : ℕ) : ∃ E : ℕ, ∀ (c : Ctx B m₁ K) (m : ℕ),
    (∀ i, UptoJ (c.S m) (c.F m) c.P c.a (k + 1) C (c.Z i)) →
    UptoJ (c.S (m + 1)) (c.F (m + 1)) c.P c.a k E (crossJ c.n c.t c.Z) := by
  apply Exists.intro
  intro c m hZ
  have hP := c.two_le
  have sS := c.scaleS m
  have sF := c.scaleF m
  have hE := c.S_F m
  have sS' := c.scaleS (m + 1)
  have sF' := c.scaleF (m + 1)
  have hξ : ∀ i j, UptoJ (supS c.τ) (supS c.τ) c.P c.a k (B (k + 1)) (dir (ax j) (c.ξ i)) :=
    fun i j => (c.supξ (k + 1) i).dir_ax j
  have hdZ : ∀ i j, UptoJ (c.S m) (c.F m) c.P c.a k C (dir (ax j) (c.Z i)) := fun i j =>
    (hZ i).dir_ax j
  have hprod : ∀ i j i' j', UptoJ (c.S m) (c.F m) c.P c.a k (B (k + 1) + C + k + 3)
      (jmul c.τ (dir (ax j) (c.ξ i)) (dir (ax j') (c.Z i'))) := fun i j i' j' =>
    (hξ i j).jmul sS sF hE hP (hdZ i' j')
  have h1 := (((hdZ 0 0).add_same sS sF hP (hdZ 1 1)).add sS sF hP
    ((hprod 1 1 0 0).add_same sS sF hP (hprod 0 0 1 1))).sub sS sF hP
    ((hprod 1 0 0 1).add_same sS sF hP (hprod 0 1 1 0))
  have hsm : IsSmooth (slowJac c.ξ) := by
    have hd : ∀ i e, IsSmooth (dir e (c.ξ i)) := fun i e => (c.smooth_ξ i).dir e
    exact (((hd _ _).add (hd _ _)).add ((hd _ _).jmul (hd _ _))).sub ((hd _ _).jmul (hd _ _))
  have h2 := UptoJ.congr (dir_slowJac c.smooth_ξ).symm h1
  have h3 := (UptoJ.osc hsm h2).gain c.N_pos hP (c.gainS m) (c.gainF m)
  have hN : c.N ≠ 0 := c.N_pos.ne'
  have h4 : ∀ i j, UptoJ (c.S (m + 1)) (c.F (m + 1)) c.P c.a k (B (k + 1) + 1 + C + k + 3)
      (jmul c.τ (oscJ (c.t i)) (c.Z j)) := fun i j => by
    have h5 := ((c.supNosct k i).jmul sS sF hE hP
      ((hZ j).mono sS sF hP (Nat.le_succ k) le_rfl)).gain c.N_pos hP (c.gainS m) (c.gainF m)
    have h6 : c.N⁻¹ • jmul c.τ (c.N • oscJ (c.t i)) (c.Z j) = jmul c.τ (oscJ (c.t i)) (c.Z j) := by
      rw [map_smul, smul_apply, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rwa [h6] at h5
  have h7 := h3.add sS' sF' hP ((h4 0 1).sub sS' sF' hP (h4 1 0)).zmean
  exact UptoJ.congr (crossJ_split c.N_pos c.smooth_ξ c.real c.jac).symm h7

/-- The radial expression of the oscillation gains a factor `N⁻¹`, up to the artificial force. -/
theorem rad_gain (k C : ℕ) (hk : k + 2 ≤ K) : ∃ E : ℕ, ∀ (c : Ctx B m₁ K) (m : ℕ), m + 1 ≤ m₁ →
    (∀ i, UptoJ (c.S m) (c.F m) c.P c.a (k + 1) C (c.Z i)) →
    Upto (c.F (m + 1)) c.P c.a k E (rad c.n c.t c.β c.Z) := by
  apply Exists.intro
  intro c m hm hZ
  have hP := c.two_le
  have sU := isScale_supS c.τ
  have sS := c.scaleS m
  have sF := c.scaleF m
  have hE := c.S_F m
  have sS' := c.scaleS (m + 1)
  have sF' := c.scaleF (m + 1)
  have hE' := c.S_F (m + 1)
  have hN : c.N ≠ 0 := c.N_pos.ne'
  have hφ := isSmooth_totalForce c.smooth_ϑ c.smooth_f
  set G := force (totalForce c.ϑ c.f) c.ξ with hG
  have sG : ∀ i, IsSmooth (G i) := isSmooth_force hφ c.smooth_ξ
  -- the artificial force
  have hf : ∀ i, Upto (c.S (m + 1)) c.P c.a (k + 1) 1 (c.f i) := c.forceS_f hm (by omega)
  have hf₂ : ∀ i, Upto (c.S m) c.P c.a (k + 1 + 1) 1 (c.f i) := c.forceS_f (by omega) hk
  have a1 := (((c.supt k 0).h0.aT sS' hP (by rw [abs_neg]; exact c.n1) ((hf 0).dir_ax 2)).add_same
    sS' hP ((c.supt k 1).h0.aT sS' hP c.n0 ((hf 1).dir_ax 2))).sub sS' hP
    (((c.supZ k 0).h0.tmul sS' hP ((hf 0).dir_perp sS' hP c.n0 c.n1)).add_same sS' hP
      ((c.supZ k 1).h0.tmul sS' hP ((hf 1).dir_perp sS' hP c.n0 c.n1)))
  have a2 := a1.scale hE' hP
  -- the derivative of the acceleration
  have g0 : ∀ i, Upto (supS c.τ) c.P c.a (k + 1) _ (totalForce c.ϑ c.f i) := fun i =>
    Upto.of_norm (C := B (k + 1) + B (k + 1) + 1) (hφ i) fun w hw => by
      have h1 := c.bound_ϑ (k + 1) w hw
      have h2 := c.bound_f (k + 1) w hw i
      have h3 : ‖dirs w (if i = 1 then c.ϑ else 0)‖ ≤ c.P ^ B (k + 1) := by
        split_ifs
        · exact h1
        · have : dirs w (0 : TF c.τ) = 0 := by
            have := dirs_smul (0 : ℝ) c.smooth_ϑ w
            rwa [zero_smul, zero_smul] at this
          rw [this, norm_zero]; exact pow_nonneg (by linarith) _
      have h4 : IsSmooth (if i = 1 then c.ϑ else 0) := by
        split_ifs
        exacts [c.smooth_ϑ, isSmooth_zero]
      rw [totalForce, dirs_add h4 (c.smooth_f i)]
      refine (norm_add_le _ _).trans ((add_le_add h3 h2).trans ?_)
      have h5 : c.P ^ B (k + 1) ≤ c.P ^ (B (k + 1) + B (k + 1)) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
      have h6 : 0 ≤ c.P ^ (B (k + 1) + B (k + 1)) := pow_nonneg (by linarith) _
      rw [pow_succ]; nlinarith
  have g1 : ∀ i, Upto (supS c.τ) c.P c.a (k + 1) _ (G i) := fun i =>
    (g0 i).sub sU hP (c.supξ (k + 1) i).h2
  have g2 : ∀ i j, Upto (c.F m) c.P c.a k (1 + C + 1) (dir (ax j) (dir (ax 2) (G i))) :=
    fun i j => by
      have h1 : dir (ax j) (dir (ax 2) (G i)) =
          dir (ax j) (dir (ax 2) (c.f i)) - d2 (dir (ax j) (c.Z i)) := by
        rw [hG, dir_force_phase c.smooth_ξ c.smooth_ϑ c.flat_ϑ c.smooth_f,
          show dir (ax 2) (c.ξ i) = c.Z i from rfl,
          dir_sub ((c.smooth_f i).dir _) (c.smooth_Z i).d2, dir_d2 (c.smooth_Z i)]
      rw [h1]
      exact ((((hf₂ i).dir_ax 2).dir_ax j).scale hE hP).sub sF hP ((hZ i).dir_ax j).h2
  -- the curl in the labels
  have p1 : ∀ i j j', Upto (c.F m) c.P c.a k _
      (dir (ax j) (G i) ⋆ d0 (dir (ax j') (c.Z i))) := fun i j j' =>
    (((g1 i).dir_ax j).tmul sS hP ((hZ i).dir_ax j').h0).scale hE hP
  have p2 : ∀ i j j', Upto (c.F m) c.P c.a k _
      (d0 (dir (ax j) (c.ξ i)) ⋆ dir (ax j') (dir (ax 2) (G i))) := fun i j j' =>
    ((c.supξ (k + 1) i).dir_ax j).h0.tmul sF hP (g2 i j')
  have p3 : ∀ i j j', Upto (c.F m) c.P c.a k _
      (dir (ax j) (G i) ⋆ d0 (dir (ax j') (c.Z i)) +
        d0 (dir (ax j') (c.ξ i)) ⋆ dir (ax j) (dir (ax 2) (G i))) := fun i j j' =>
    (p1 i j j').add sF hP (p2 i j' j)
  have p4 := ((g2 0 1).sub sF hP (g2 1 0)).add sF hP
    (((p3 0 1 0).add_same sF hP (p3 1 1 0)).sub sF hP ((p3 0 0 1).add_same sF hP (p3 1 0 1)))
  have sW : IsSmooth (slowW c.ξ G) := by
    have hd : ∀ i e, IsSmooth (d0 (dir e (c.ξ i))) := fun i e => ((c.smooth_ξ i).dir e).d0
    have hg : ∀ i e, IsSmooth (dir e (G i)) := fun i e => (sG i).dir e
    have hm : ∀ i j e e', IsSmooth (d0 (dir e (c.ξ i)) ⋆ dir e' (G j)) := fun i j e e' =>
      (hd i e).tmul (hg j e')
    exact ((hg _ _).sub (hg _ _)).add (((hm _ _ _ _).add (hm _ _ _ _)).sub
      ((hm _ _ _ _).add (hm _ _ _ _)))
  have p5 := (Upto.osc sW (Upto.congr (dir_slowW c.smooth_ξ sG).symm p4)).gain c.N_pos hP
    (c.gainF m)
  -- the mean
  have q1 : ∀ i, osc (G i) ⋆ d0 (c.Z i) = d0 (c.Z i) ⋆ osc (c.f i) -
      c.N⁻¹ • ((c.N • osc (d2 (c.ξ i))) ⋆ d0 (c.Z i)) := fun i => by
    have h1 : osc (G i) = osc (c.f i) - osc (d2 (c.ξ i)) := by
      have h2 : zmean c.τ (if i = 1 then c.ϑ else 0) = if i = 1 then c.ϑ else 0 := by
        split_ifs
        exacts [zmean_of_flat c.flat_ϑ, map_zero _]
      rw [hG, osc, osc, osc, force, totalForce, map_sub, map_add, h2]
      abel
    have h3 : c.N⁻¹ • ((c.N • osc (d2 (c.ξ i))) ⋆ d0 (c.Z i)) =
        osc (d2 (c.ξ i)) ⋆ d0 (c.Z i) := by
      rw [map_smul, smul_apply, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [h3, h1, tmul_comm (d0 (c.Z i))]
    refine TF.ext fun t x => ?_
    simp only [ev_sub, ev_mul]; ring
  have q2 : ∀ i, Upto (c.S (m + 1)) c.P c.a (k + 1) _ (osc (G i) ⋆ d0 (c.Z i)) := fun i =>
    Upto.congr (q1 i).symm (((c.supZ (k + 1) i).h0.tmul sS' hP
      ((hf i).sub sS' hP (hf i).zmean)).sub sS' hP
      (((c.supNoscd2 (k + 1) i).tmul sS hP (hZ i).h0).gain c.N_pos hP (c.gainS m)))
  have q3 := ((((q2 0).add_same sS' hP (q2 1)).dir_perp sS' hP c.n0 c.n1).zmean).scale hE' hP
  exact Upto.congr (rad_split c.N_pos c.smooth_ξ c.smooth_ϑ c.flat_ϑ c.smooth_f c.curl).symm
    ((a2.sub sF' hP p5).add sF' hP q3)

/-- Derivatives of a jet that vanishes at both ends vanish at both ends. -/
theorem dirs_mem_nullJets {τ : ℝ} {hτ : 0 < τ} {x : Jet τ} (hs : IsSmooth x) (hx : x ∈ nullJets hτ)
    (w : List (Fin 3)) : dirs w x ∈ nullJets hτ := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact dir_mem_nullJets (hs.dirs w) ih _

/-- A jet that vanishes at both ends is controlled by its second derivative. -/
theorem null_bound {τ G : ℝ} {hτ : 0 < τ} (hτ1 : τ ≤ 1) {x : Jet τ} (hx : x ∈ nullJets hτ) {y : Lab}
    {ψ : ℝ → ℝ} (cψ : Continuous ψ) (h : ∀ t : Time τ, |ev (d2 x) t y| ≤ ψ t)
    (hG : ∫ t in (0 : ℝ)..τ, ψ t ≤ G) (t : Time τ) :
    |ev (d0 x) t y| ≤ G ∧ |ev (d1 x) t y| ≤ G := by
  have h0 : mapTime τ (evalAt y) (d0 x).toC (initialTime hτ) = 0 := by
    change evalAt y (atTime (initialTime hτ) (d0 x)) = 0
    rw [hx.2.1, map_zero]
  have h1 : mapTime τ (evalAt y) (d0 x).toC (finalTime hτ) = 0 := by
    change evalAt y (atTime (finalTime hτ) (d0 x)) = 0
    rw [hx.2.2, map_zero]
  have e0 := hx.1.1.map (evalAt y)
  have e1 := hx.1.2.map (evalAt y)
  have hI : ∫ s in (0 : ℝ)..τ, ‖line hτ y (d2 x) s‖ ≤ G := by
    refine le_trans (intervalIntegral.integral_mono_on hτ.le
      ((continuous_line hτ y _).norm.intervalIntegrable _ _) (cψ.intervalIntegrable _ _)
      fun s hs => ?_) hG
    rw [line_of_mem hτ y _ hs]; exact h ⟨s, hs⟩
  have b1 : ∀ t : Time τ, |ev (d1 x) t y| ≤ G := fun t =>
    (norm_deriv_le_integral e0 e1 h0 h1 t).trans hI
  refine ⟨(norm_le_integral_deriv e0 h0 t).trans ?_, b1 t⟩
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (b1 t)
  calc _ ≤ ∫ _ in (0 : ℝ)..τ, G := by
        refine intervalIntegral.integral_mono_on hτ.le
          ((continuous_line hτ y _).norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun s hs => ?_
        change ‖line hτ y (d1 x) s‖ ≤ G
        rw [line_of_mem hτ y _ hs]; exact b1 ⟨s, hs⟩
    _ = τ * G := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ ≤ 1 * G := by gcongr
    _ = G := one_mul G

/-- The start of the induction: no power of the frequency is gained. -/
theorem start_case {k : ℕ} (hk : k + 2 ≤ K) (c : Ctx B m₁ K) (i : Fin 2) :
    UptoJ (c.S 0) (c.F 0) c.P c.a k 1 (c.Z i) := by
  have hP := c.two_le
  have hG := c.G_nonneg
  have hs := c.smooth_Z i
  have key : ∀ w : List (Fin 3), w.length ≤ k → ∀ (t : Time c.τ) (z : UnitAddCircle),
      |ev (d0 (dirs w (c.Z i))) t (c.a.1, c.a.2, z)| ≤ c.P ^ 1 * (c.G * c.W 0 t) ∧
        |ev (d1 (dirs w (c.Z i))) t (c.a.1, c.a.2, z)| ≤ c.P ^ 1 * (c.G * c.W 0 t) := by
    intro w hw t z
    obtain ⟨ψ, h1, h2, h3, h4⟩ := c.start w (by omega) i
    have h5 := null_bound c.time_le (dirs_mem_nullJets hs (c.null i) w) h1 (fun t => h3 t z) h4 t
    have h6 : c.G ≤ c.P ^ 1 * (c.G * c.W 0 t) := by
      have h7 := c.base t t.2
      have h8 : 1 ≤ c.P * c.W 0 t := by nlinarith
      calc c.G = c.G * 1 := (mul_one _).symm
        _ ≤ c.G * (c.P * c.W 0 t) := by gcongr
        _ = _ := by ring
    exact ⟨h5.1.trans h6, h5.2.trans h6⟩
  refine ⟨hs, ⟨hs.d0, fun w hw => ?_⟩, ⟨hs.d1, fun w hw => ?_⟩, ⟨hs.d2, fun w hw => ?_⟩⟩
  · refine ⟨fun t => c.P ^ 1 * (c.G * c.W 0 t), fun _ _ => le_rfl, fun t z => ?_⟩
    rw [dirs_map d0 d0_shift hs]; exact (key w hw t z).1
  · refine ⟨fun t => c.P ^ 1 * (c.G * c.W 0 t), fun _ _ => le_rfl, fun t z => ?_⟩
    rw [dirs_map d1 d1_shift hs]; exact (key w hw t z).2
  · obtain ⟨ψ, h1, h2, h3, h4⟩ := c.start w (by omega) i
    refine ⟨ψ, ⟨fun t => 2 * ψ t, continuous_const.mul h1, fun t => by linarith [h2 t],
      fun t ht => ?_, ?_⟩, fun t z => ?_⟩
    · have h5 := c.base t ht
      nlinarith [h2 t]
    · rw [intervalIntegral.integral_const_mul, pow_one]
      nlinarith
    · rw [dirs_map d2 d2_shift hs]; exact h3 t z

/-- **The oscillation is small relative to every weight.** -/
theorem all_gains (m : ℕ) : ∀ k : ℕ, m ≤ m₁ → k + m + 2 ≤ K → ∃ E : ℕ,
    ∀ (c : Ctx B m₁ K) (i : Fin 2), UptoJ (c.S m) (c.F m) c.P c.a k E (c.Z i) := by
  induction m with
  | zero => exact fun k _ hk => ⟨1, fun c i => start_case (by omega) c i⟩
  | succ m ih =>
    intro k hm hk
    obtain ⟨C, hC⟩ := ih (k + 1) (by omega) (by omega)
    obtain ⟨E₁, h₁⟩ := crossJ_gain (B := B) (m₁ := m₁) (K := K) k C
    obtain ⟨E₂, h₂⟩ := rad_gain (B := B) (m₁ := m₁) (K := K) k C (by omega)
    obtain ⟨E₃, h₃⟩ := step (B := B) (m₁ := m₁) (K := K) k (E₁ + E₂)
    refine ⟨E₃, fun c i => h₃ c (m + 1) c.Z c.smooth_Z c.null ?_ ?_ i⟩
    · exact (h₂ c m hm (hC c)).mono (c.scaleF _) c.two_le le_rfl (Nat.le_add_left _ _)
    · exact (h₁ c m (hC c)).mono (c.scaleS _) (c.scaleF _) c.two_le le_rfl (Nat.le_add_right _ _)

end TruthMines.BoussinesqPlaneBlowup.Improve
