import TruthMines.BoussinesqPlaneBlowup.ImproveIdentity
import TruthMines.BoussinesqPlaneBlowup.ImproveVector

/-!
# The situation at one label

A `Ctx` collects a flow, all its a priori bounds, a label, a family of weights at this label and the
size of the artificial force relative to these weights. Bounds for the radial expression and the
cross product of a pair of jets give bounds for the pair, without loss of derivatives.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup.Improve

/-- The data of the problem at one label. -/
structure Ctx (B : ℕ → ℕ) (m₁ K : ℕ) where
  /-- length of the time interval -/
  τ : ℝ
  hτ : 0 < τ
  /-- frequency -/
  N : ℝ
  /-- size of the a priori bounds -/
  P : ℝ
  /-- label covector of the wave -/
  n : Fin 2 → ℝ
  /-- buoyancy -/
  ϑ : TF τ
  /-- artificial force -/
  f : Fin 2 → TF τ
  /-- displacement -/
  ξ : Fin 2 → Jet τ
  /-- the label -/
  a : ℝ × ℝ
  /-- bound for the logarithmic slope of the weights -/
  Λ : ℝ
  /-- lower bound for the potential -/
  V : ℝ → ℝ
  /-- the weights -/
  W : ℕ → ℝ → ℝ
  /-- value of the majorant at the label -/
  G : ℝ
  time_le : τ ≤ 1
  N_pos : 0 < N
  two_le : 2 ≤ P
  n0 : |n 0| ≤ 1
  n1 : |n 1| ≤ 1
  smooth_ϑ : IsSmooth ϑ
  flat_ϑ : Flat ϑ
  smooth_f : ∀ i, IsSmooth (f i)
  smooth_ξ : ∀ i, IsSmooth (ξ i)
  real : ∀ i, ξ i ∈ realJets hτ
  null : ∀ i, dir (ax 2) (ξ i) ∈ nullJets hτ
  jac : jacE (waveDir N n) ξ = 0
  curl : curlT (waveDir N n) (presE (waveDir N n) (totalForce ϑ f) ξ 0) = 0
  bound_ξ : ∀ k w, w.length ≤ k → ∀ i, ‖dirs w (ξ i)‖ ≤ P ^ B k
  bound_ϑ : ∀ k w, w.length ≤ k → ‖dirs w ϑ‖ ≤ P ^ B k
  bound_f : ∀ k w, w.length ≤ k → ∀ i, ‖dirs w (f i)‖ ≤ P ^ B k
  bound_Z : ∀ k w, w.length ≤ k → ∀ i, N * ‖dirs w (dir (ax 2) (ξ i))‖ ≤ P ^ B k
  low : ∀ (t : Time τ) (z : UnitAddCircle), 1 ≤ P ^ B 0 *
    ((-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a.1, a.2, z)) ^ 2 +
      (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z)) ^ 2)
  pot : ∀ (t : Time τ) (z : UnitAddCircle), (t : ℝ) < τ → V t *
    ((-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a.1, a.2, z)) ^ 2 +
      (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z)) ^ 2) ≤
    (-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a.1, a.2, z)) *
        ev (d2 (dir (perp n) (ξ 0))) t (a.1, a.2, z) +
      (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z)) *
        ev (d2 (dir (perp n) (ξ 1))) t (a.1, a.2, z) +
      -ev (dir (perp n) ϑ) t (a.1, a.2, z) *
        (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z))
  one_le_Λ : 1 ≤ Λ
  Λ_le : Λ ≤ P ^ B 0
  weight : ∀ m, ∃ w1 w2, ImproveWeight τ Λ V (W m) w1 w2
  gain : ∀ m, ∀ t ∈ Icc 0 τ, N⁻¹ * W m t ≤ W (m + 1) t
  base : ∀ t ∈ Icc 0 τ, 1 / 2 ≤ W 0 t
  G_nonneg : 0 ≤ G
  start : ∀ w, w.length + 2 ≤ K → ∀ i, ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, 0 ≤ ψ t) ∧
    (∀ (t : Time τ) (z : UnitAddCircle),
      |ev (d2 (dirs w (dir (ax 2) (ξ i)))) t (a.1, a.2, z)| ≤ ψ t) ∧ ∫ t in (0 : ℝ)..τ, ψ t ≤ G
  force : ∀ m, m ≤ m₁ → ∀ w, w.length ≤ K → ∀ i (t : Time τ) (z : UnitAddCircle),
    |ev (dirs w (f i)) t (a.1, a.2, z)| ≤ P ^ 1 * (G * W m t)

namespace Ctx

variable {B : ℕ → ℕ} {m₁ K : ℕ} (c : Ctx B m₁ K)

/-- The derivative of the displacement across the wave. -/
noncomputable def t (i : Fin 2) : Jet c.τ := dir (perp c.n) (c.ξ i)

/-- The derivative of the displacement in the phase. -/
noncomputable def Z (i : Fin 2) : Jet c.τ := dir (ax 2) (c.ξ i)

/-- Minus the derivative of the buoyancy across the wave. -/
noncomputable def β : TF c.τ := -dir (perp c.n) c.ϑ

/-- Bounds by the weight of index `m`. -/
def S (m : ℕ) : ℝ → (ℝ → ℝ) → Prop := weightS c.τ c.G (c.W m)

/-- Bounds by the weight of index `m` in the mean over time. -/
def F (m : ℕ) : ℝ → (ℝ → ℝ) → Prop := forceS c.τ c.G (c.W m)

theorem W_pos (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 c.τ) : 0 < c.W m t := by
  obtain ⟨w1, w2, h⟩ := c.weight m
  exact h.pos t ht

theorem scaleS (m : ℕ) : IsScale (c.S m) :=
  isScale_weightS c.G_nonneg fun _ ht => (c.W_pos m ht).le

theorem scaleF (m : ℕ) : IsScale (c.F m) := isScale_forceS c.G_nonneg

theorem S_F (m : ℕ) : ∀ X b, 0 ≤ X → c.S m X b → c.F m X b := fun _ _ hX h =>
  weightS_forceS c.time_le c.G_nonneg hX h

theorem supξ (k : ℕ) (i : Fin 2) : UptoJ (supS c.τ) (supS c.τ) c.P c.a k (B k) (c.ξ i) :=
  UptoJ.of_norm (c.smooth_ξ i) fun w hw => c.bound_ξ k w hw i

theorem supt (k : ℕ) (i : Fin 2) :
    UptoJ (supS c.τ) (supS c.τ) c.P c.a k (B (k + 1) + 1) (c.t i) :=
  (c.supξ (k + 1) i).dir_perp (isScale_supS _) (isScale_supS _) c.two_le c.n0 c.n1

theorem supβ (k : ℕ) : Upto (supS c.τ) c.P c.a k (B (k + 1) + 1) c.β :=
  (Upto.dir_perp (isScale_supS _) c.two_le c.n0 c.n1 (Upto.of_norm c.smooth_ϑ fun w hw =>
    c.bound_ϑ (k + 1) w hw)).neg (isScale_supS _) c.two_le

theorem smooth_t (i : Fin 2) : IsSmooth (c.t i) := (c.smooth_ξ i).dir _
theorem smooth_Z (i : Fin 2) : IsSmooth (c.Z i) := (c.smooth_ξ i).dir _
theorem smooth_β : IsSmooth c.β := (c.smooth_ϑ.dir _).neg

end Ctx

section Line

variable {τ : ℝ} (hτ : 0 < τ) (x : Lab)

/-- Evaluation of a field at a label as a bounded functional. -/
noncomputable def evalAt (x : Lab) : WaveField →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp WaveField.bc

/-- The values of a time-dependent field at a label as a function of time on the real line. -/
noncomputable def line (f : TF τ) : ℝ → ℝ := lift hτ (mapTime τ (evalAt x) f.toC)

theorem continuous_line (f : TF τ) : Continuous (line hτ x f) := continuous_lift hτ _

theorem line_of_mem (f : TF τ) {t : ℝ} (ht : t ∈ Icc 0 τ) : line hτ x f t = ev f ⟨t, ht⟩ x :=
  lift_of_mem hτ _ ht

variable {hτ}

theorem line_deriv {j : Jet τ} (hj : j ∈ realJets hτ) (t : ℝ) (ht : t ∈ Icc 0 τ) :
    HasDerivWithinAt (line hτ x (d0 j)) (line hτ x (d1 j) t) (Icc 0 τ) t :=
  hj.1.map (evalAt x) t ht

theorem line_deriv' {j : Jet τ} (hj : j ∈ realJets hτ) (t : ℝ) (ht : t ∈ Icc 0 τ) :
    HasDerivWithinAt (line hτ x (d1 j)) (line hτ x (d2 j) t) (Icc 0 τ) t :=
  hj.2.map (evalAt x) t ht

theorem line_initial {j : Jet τ} (hj : j ∈ nullJets hτ) : line hτ x (d0 j) 0 = 0 := by
  rw [line_of_mem hτ x _ (left_mem_Icc.mpr hτ.le)]
  have h : atTime (⟨0, left_mem_Icc.mpr hτ.le⟩ : Time τ) (d0 j) = 0 := hj.2.1
  rw [ev, h, map_zero]; rfl

theorem line_final {j : Jet τ} (hj : j ∈ nullJets hτ) : line hτ x (d0 j) τ = 0 := by
  rw [line_of_mem hτ x _ (right_mem_Icc.mpr hτ.le)]
  have h : atTime (⟨τ, right_mem_Icc.mpr hτ.le⟩ : Time τ) (d0 j) = 0 := hj.2.2
  rw [ev, h, map_zero]; rfl

end Line

end TruthMines.BoussinesqPlaneBlowup.Improve
