import TruthMines.BoussinesqPlaneBlowup.WaveError

/-!
# Polynomial bounds for the explicit wave

If the base flow, the forces and the amplitude of a family of waves are tame, then all quantities in the
construction of the wave are tame, uniformly in the frequency.
-/

set_option autoImplicit false

open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {I : Type*} {P : Scale I} {τ : I → ℝ}

/-- A family of waves with tame data. -/
structure TameWave (P : Scale I) (W : ∀ i, WaveData (τ i)) : Prop where
  ξ : ∀ k, Tame P fun i => (W i).ξ k
  f : ∀ k, Tame P fun i => (W i).f k
  σ : ∀ k, Tame P fun i => (W i).σ k
  c : Tame P fun i => (W i).c
  unit : ∀ i, (W i).n 0 ^ 2 + (W i).n 1 ^ 2 = 1
  one_le_N : ∀ i, 1 ≤ (W i).N
  two_le_m : ∀ i, 2 ≤ (W i).m
  m_le : ∃ D : ℕ, ∀ i, ((W i).m : ℝ≥0) ≤ P i ^ D

namespace TameWave

variable {W : ∀ i, WaveData (τ i)} (h : TameWave P W)
include h

theorem p₀ : Tame P fun i => (W i).p₀ := h.m_le.elim fun _ hD => tame_fejer₀ h.two_le_m hD
theorem p₁ : Tame P fun i => (W i).p₁ := h.m_le.elim fun _ hD => tame_fejer₁ h.two_le_m hD
theorem p₂ : Tame P fun i => (W i).p₂ := h.m_le.elim fun _ hD => tame_fejer₂ h.two_le_m hD

theorem abs_n_le (i : I) (j : Fin 2) : |(W i).n j| ≤ 1 := by
  have h1 := h.unit i
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  fin_cases j
  · simp only [Fin.zero_eta]; nlinarith [sq_nonneg ((W i).n 1)]
  · simp only [Fin.mk_one]; nlinarith [sq_nonneg ((W i).n 0)]

theorem n (j : Fin 2) : Poly P fun i => (W i).n j := Poly.of_abs_le_one fun i => h.abs_n_le i j

theorem pn (j : Fin 2) : Poly P fun i => (W i).pn j := by
  refine Poly.of_abs_le_one fun i => ?_
  unfold WaveData.pn
  split_ifs
  · rw [abs_neg]; exact h.abs_n_le i 1
  · exact h.abs_n_le i 0

theorem abs_A_le (i : I) : |(W i).A| ≤ 1 := by
  rw [WaveData.A, abs_of_pos (inv_pos.2 (by linarith [h.one_le_N i]))]
  exact inv_le_one_of_one_le₀ (h.one_le_N i)

theorem A : Poly P fun i => (W i).A := Poly.of_abs_le_one h.abs_A_le

omit h in
theorem lab_dir {B : I → Type*} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    [∀ i, Shift (B i)] {f : ∀ i, B i} (hf : Tame P f) (j : Fin 2) :
    Tame P fun i => dir (lab j) (f i) := hf.dir_ax j.castSucc

theorem grad (k j : Fin 2) : Tame P fun i => grad lab (W i).ξ k j := lab_dir (h.ξ k) j

theorem t (k : Fin 2) : Tame P fun i => (W i).t k :=
  ((h.grad k 0).smul (h.pn 0)).add ((h.grad k 1).smul (h.pn 1))

theorem V (k : Fin 2) : Tame P fun i => (W i).V k := (h.c.smul (h.pn k)).add ((h.t k).jmul h.c)

theorem gp (k : Fin 2) : Tame P fun i => (W i).gp k := by
  unfold WaveData.gp
  split_ifs
  exacts [(lab_dir h.c 1).neg, lab_dir h.c 0]

theorem S (k : Fin 2) : Tame P fun i => (W i).S k :=
  (h.gp k).add (((h.grad k 0).jmul (h.gp 0)).add ((h.grad k 1).jmul (h.gp 1)))

theorem U (k : Fin 2) : Tame P fun i => (W i).U k :=
  (h.p₁.pmulJ (h.V k)).add ((h.p₀.pmulJ (h.S k)).smul h.A)

theorem Z (j k : Fin 2) : Tame P fun i => (W i).Z j k :=
  (h.p₁.pmulJ ((lab_dir (h.V k) j).add ((h.S k).smul (h.n j)))).add
    ((h.p₀.pmulJ (lab_dir (h.S k) j)).smul h.A)

theorem e (k : Fin 2) : Tame P fun i => (W i).e k := (h.V k).d2.sub (h.σ k)

theorem force (k : Fin 2) : Tame P fun i => force (W i).f (W i).ξ k := (h.f k).sub (h.ξ k).d2

theorem G (k j : Fin 2) : Tame P fun i => (W i).G k j := lab_dir (h.force k) j

theorem E (k : Fin 2) : Tame P fun i => (W i).E k :=
  ((h.e k).add (((h.grad 0 k).d0.tmul (h.e 0)).add ((h.grad 1 k).d0.tmul (h.e 1)))).add
    (((h.G 0 k).tmul (h.V 0).d0).add ((h.G 1 k).tmul (h.V 1).d0))

theorem q : Tame P fun i => (W i).q := (((h.E 0).smul (h.n 0)).add ((h.E 1).smul (h.n 1))).neg

theorem q₂ : Tame P fun i => (W i).q₂ := ((h.V 0).d0.tmul (h.e 0)).add ((h.V 1).d0.tmul (h.e 1))

theorem eU (k : Fin 2) : Tame P fun i => (W i).eU k :=
  (h.p₁.pmul (h.e k)).add ((h.p₀.pmul (h.S k).d2).smul h.A)

theorem gE (k : Fin 2) : Tame P fun i => (W i).gE k :=
  ((((h.p₀.pmul ((h.S k).d2.add (((h.grad 0 k).d0.tmul (h.S 0).d2).add
    ((h.grad 1 k).d0.tmul (h.S 1).d2)))).add
      ((h.p₂.pmul (h.p₀.pmul (((h.V 0).d0.tmul (h.S 0).d2).add ((h.V 1).d0.tmul (h.S 1).d2)))).smul
        (h.n k))).add
      (((h.Z k 0).d0.tmul (h.eU 0)).add ((h.Z k 1).d0.tmul (h.eU 1)))).add
      (h.p₀.pmul (((h.G 0 k).tmul (h.S 0).d0).add ((h.G 1 k).tmul (h.S 1).d0)))).add
    ((h.p₀.pmul (lab_dir h.q k)).sub
      ((h.p₁.pmul (h.p₁.pmul (lab_dir h.q₂ k))).const_smul 2⁻¹))

theorem R (k : Fin 2) : Tame P fun i => (W i).R k := by
  have h1 : ∀ a b, Tame P fun i => jmul (τ i) ((W i).V a) ((W i).S b) := fun a b =>
    (h.V a).jmul (h.S b)
  have h2 : ∀ a b o, Tame P fun i => jmul (τ i) ((W i).Z a b) ((W i).U o) := fun a b o =>
    (h.Z a b).jmul (h.U o)
  unfold WaveData.R
  split_ifs
  · exact (((h.p₂.pmulJ (h.p₀.pmulJ ((h1 1 0).sub (h1 0 1)))).smul (h.n 1)).add
      ((h2 1 1 0).sub (h2 1 0 1))).const_smul _
  · exact (((h.p₂.pmulJ (h.p₀.pmulJ ((h1 0 1).sub (h1 1 0)))).smul (h.n 0)).add
      ((h2 0 0 1).sub (h2 0 1 0))).const_smul _

theorem H (k j : Fin 2) : Tame P fun i => (W i).H k j :=
  (h.p₁.pmul (lab_dir (h.σ k) j)).sub (h.Z j k).d2

/-- The gradient of the new displacement is tame, although it contains a factor `N`. -/
theorem grad' {hτ : ∀ i, 0 < τ i} (hW : ∀ i, (W i).Good (hτ i)) (k j : Fin 2) :
    Tame P fun i => BoussinesqPlaneBlowup.grad (W i).D (W i).ξ' k j :=
  ((h.grad k j).add (((h.p₂.pmulJ (h.V k)).smul (h.n j)).add ((h.Z j k).smul h.A))).congr
    fun i => (hW i).grad_ξ' k j

/-- The derivatives of the new pressure force are tame. -/
theorem dir_force' {hτ : ∀ i, 0 < τ i} (hW : ∀ i, (W i).Good (hτ i)) (k j : Fin 2) :
    Tame P fun i => dir ((W i).D j) (BoussinesqPlaneBlowup.force (W i).f' (W i).ξ' k) :=
  (((h.G k j).sub ((h.p₂.pmul (h.e k)).smul (h.n j))).add ((h.H k j).smul h.A)).congr
    fun i => (hW i).dir_force' k j

end TameWave

end TruthMines.BoussinesqPlaneBlowup
