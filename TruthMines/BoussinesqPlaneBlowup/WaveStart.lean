import TruthMines.BoussinesqPlaneBlowup.Fejer
import TruthMines.BoussinesqPlaneBlowup.NewtonStep

/-!
# The explicit wave

A wave with unit label covector `n`, frequency `N`, amplitude `c(t, a)` and profile `ψ` is added to a flow
`ξ` that depends on the labels only. The displacement is `N⁻¹ ψ c T + N⁻² Ψ F ∇^⊥ c` with `T = F n^⊥` and
`Ψ' = ψ`. If `c` solves the amplitude equation, the new state is an approximate solution with explicit errors
of size `N⁻²`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

section Parts

theorem d1_add (a b : Jet τ) : d1 (a + b) = d1 a + d1 b := map_add d1 a b
theorem d1_smul (c : ℝ) (a : Jet τ) : d1 (c • a) = c • d1 a := map_smul d1 c a
theorem d2_smul (c : ℝ) (a : Jet τ) : d2 (c • a) = c • d2 a := map_smul d2 c a
theorem d1_sub (a b : Jet τ) : d1 (a - b) = d1 a - d1 b := map_sub d1 a b
theorem d2_sub (a b : Jet τ) : d2 (a - b) = d2 a - d2 b := map_sub d2 a b
theorem d0_neg (a : Jet τ) : d0 (-a) = -d0 a := map_neg d0 a
theorem d1_neg (a : Jet τ) : d1 (-a) = -d1 a := map_neg d1 a
theorem d2_neg (a : Jet τ) : d2 (-a) = -d2 a := map_neg d2 a
theorem d0_zero : d0 (0 : Jet τ) = 0 := map_zero d0
theorem d1_zero : d1 (0 : Jet τ) = 0 := map_zero d1
theorem d2_zero : d2 (0 : Jet τ) = 0 := map_zero d2

end Parts

/-- The label directions. -/
def lab (j : Fin 2) : Shifts := ax j.castSucc

theorem lab_zero : lab 0 = ax 0 := rfl
theorem lab_one : lab 1 = ax 1 := rfl

theorem dir_waveDir' {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] (N : ℝ)
    (n : Fin 2 → ℝ) (j : Fin 2) (x : B) :
    dir (waveDir N n j) x = dir (lab j) x + (N * n j) • dir (ax 2) x := dir_waveDir N n j x

/-- The data of a wave on a flow that depends on the labels only. -/
structure WaveData (τ : ℝ) where
  /-- The unit label covector. -/
  n : Fin 2 → ℝ
  /-- The frequency. -/
  N : ℝ
  /-- The degree of the profile. -/
  m : ℕ
  /-- The displacement of the base flow. -/
  ξ : Fin 2 → Jet τ
  /-- The force of the base flow. -/
  f : Fin 2 → TF τ
  /-- The force that is added with the wave profile. -/
  σ : Fin 2 → TF τ
  /-- The amplitude. -/
  c : Jet τ

namespace WaveData

variable (W : WaveData τ)

/-- The profile, its derivative and its antiderivative. -/
noncomputable abbrev p₀ : BCLab := fejer₀ W.m
@[inherit_doc p₀] noncomputable abbrev p₁ : BCLab := fejer₁ W.m
@[inherit_doc p₀] noncomputable abbrev p₂ : BCLab := fejer₂ W.m

/-- The inverse frequency. -/
noncomputable def A : ℝ := W.N⁻¹

/-- The directions `∇_a + N n ∂_z`. -/
def D : Fin 2 → Shifts := waveDir W.N W.n

/-- The components of `n^⊥`. -/
def pn (i : Fin 2) : ℝ := if i = 0 then -W.n 1 else W.n 0

/-- The components of `T = F n^⊥` minus those of `n^⊥`. -/
noncomputable def t (i : Fin 2) : Jet τ :=
  W.pn 0 • grad lab W.ξ i 0 + W.pn 1 • grad lab W.ξ i 1

/-- `c T`. -/
noncomputable def V (i : Fin 2) : Jet τ := W.pn i • W.c + jmul τ (W.t i) W.c

/-- `∇^⊥ c`. -/
noncomputable def gp (i : Fin 2) : Jet τ := if i = 0 then -dir (lab 1) W.c else dir (lab 0) W.c

/-- `F ∇^⊥ c`. -/
noncomputable def S (i : Fin 2) : Jet τ :=
  W.gp i + (jmul τ (grad lab W.ξ i 0) (W.gp 0) + jmul τ (grad lab W.ξ i 1) (W.gp 1))

/-- The displacement of the wave in the base coordinates. -/
noncomputable def w (i : Fin 2) : Jet τ :=
  if i = 0 then -dir (W.D 1) (W.A ^ 2 • pmulJ τ W.p₀ W.c) else dir (W.D 0) (W.A ^ 2 • pmulJ τ W.p₀ W.c)

/-- `N` times the displacement. -/
noncomputable def U (i : Fin 2) : Jet τ := pmulJ τ W.p₁ (W.V i) + W.A • pmulJ τ W.p₀ (W.S i)

/-- The displacement of the wave. -/
noncomputable def Y (i : Fin 2) : Jet τ := W.A • W.U i

/-- The gradient of the displacement up to the main term, times `N`. -/
noncomputable def Z (j i : Fin 2) : Jet τ :=
  pmulJ τ W.p₁ (dir (lab j) (W.V i) + W.n j • W.S i) + W.A • pmulJ τ W.p₀ (dir (lab j) (W.S i))

/-- The force after the wave is added. -/
noncomputable def f' (k : Fin 2) : TF τ := W.f k + W.A • (W.p₁ ⊙ W.σ k)

/-- The displacement of the flow after the wave is added. -/
noncomputable def ξ' : Fin 2 → Jet τ := W.ξ + W.Y

/-- `(c T)'' - σ`. -/
noncomputable def e (k : Fin 2) : TF τ := d2 (W.V k) - W.σ k

/-- The derivatives of the pressure force of the base flow. -/
noncomputable def G (k j : Fin 2) : TF τ := dir (lab j) (force W.f W.ξ k)

/-- `Fᵀ ((c T)'' + c G_{n^⊥} - σ)`. -/
noncomputable def E (i : Fin 2) : TF τ :=
  W.e i + (d0 (grad lab W.ξ 0 i) ⋆ W.e 0 + d0 (grad lab W.ξ 1 i) ⋆ W.e 1) +
    (W.G 0 i ⋆ d0 (W.V 0) + W.G 1 i ⋆ d0 (W.V 1))

/-- The first coefficient of the pressure of the wave. -/
noncomputable def q : TF τ := -(W.n 0 • W.E 0 + W.n 1 • W.E 1)

/-- The second coefficient of the pressure of the wave. -/
noncomputable def q₂ : TF τ := d0 (W.V 0) ⋆ W.e 0 + d0 (W.V 1) ⋆ W.e 1

/-- Regularity of the data, and the amplitude equation. -/
structure Good (hτ : 0 < τ) : Prop where
  unit : W.n 0 ^ 2 + W.n 1 ^ 2 = 1
  N_pos : 0 < W.N
  smooth_ξ : ∀ i, IsSmooth (W.ξ i)
  flat_ξ : ∀ i, Flat (W.ξ i)
  real_ξ : ∀ i, W.ξ i ∈ realJets hτ
  smooth_f : ∀ i, IsSmooth (W.f i)
  flat_f : ∀ i, Flat (W.f i)
  smooth_σ : ∀ i, IsSmooth (W.σ i)
  flat_σ : ∀ i, Flat (W.σ i)
  smooth_c : IsSmooth W.c
  flat_c : Flat W.c
  null_c : W.c ∈ nullJets hτ
  jac : jacE lab W.ξ = 0
  curl : curlT lab (presE lab W.f W.ξ 0) = 0
  amp : W.pn 0 • W.E 0 + W.pn 1 • W.E 1 = 0

variable {W} {hτ : 0 < τ} (h : W.Good hτ)
include h

namespace Good

omit h in
theorem smooth_p₀ : IsSmooth W.p₀ := isSmooth_fejer₀ _
omit h in
theorem smooth_p₁ : IsSmooth W.p₁ := isSmooth_fejer₁ _
omit h in
theorem smooth_p₂ : IsSmooth W.p₂ := isSmooth_fejer₂ _

omit h in
theorem dir_lab_p (j : Fin 2) :
    dir (lab j) W.p₀ = 0 ∧ dir (lab j) W.p₁ = 0 ∧ dir (lab j) W.p₂ = 0 :=
  dir_trig_zero (by fin_cases j <;> rfl) _

omit h in
theorem dir_D_p₀ (j : Fin 2) : dir (W.D j) W.p₀ = (W.N * W.n j) • W.p₁ := by
  rw [D, dir_waveDir', (dir_lab_p j).1, zero_add, dir_fejer₀]

omit h in
theorem dir_D_p₁ (j : Fin 2) : dir (W.D j) W.p₁ = (W.N * W.n j) • W.p₂ := by
  rw [D, dir_waveDir', (dir_lab_p j).2.1, zero_add, dir_fejer₁]

omit h in
theorem dir_D_flat {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] {x : B}
    (hx : Flat x) (j : Fin 2) : dir (W.D j) x = dir (lab j) x := hx.dir_waveDir _ _ _

theorem A_mul_N : W.A * W.N = 1 := inv_mul_cancel₀ h.N_pos.ne'

theorem smooth_grad (i j : Fin 2) : IsSmooth (grad lab W.ξ i j) := (h.smooth_ξ i).dir _
theorem flat_grad (i j : Fin 2) : Flat (grad lab W.ξ i j) := (h.flat_ξ i).dir (h.smooth_ξ i) _

theorem smooth_t (i : Fin 2) : IsSmooth (W.t i) :=
  ((h.smooth_grad i 0).smul _).add ((h.smooth_grad i 1).smul _)

theorem flat_t (i : Fin 2) : Flat (W.t i) := ((h.flat_grad i 0).smul _).add ((h.flat_grad i 1).smul _)

omit h in
theorem flat_jmul {a b : Jet τ} (ha : Flat a) (hb : Flat b) : Flat (jmul τ a b) := fun s => by
  rw [← jmul_shift, ha s, hb s]

omit h in
theorem flat_tmul {a b : TF τ} (ha : Flat a) (hb : Flat b) : Flat (a ⋆ b) := fun s => by
  rw [← tmul_shift, ha s, hb s]

theorem smooth_V (i : Fin 2) : IsSmooth (W.V i) :=
  (h.smooth_c.smul _).add ((h.smooth_t i).jmul h.smooth_c)

theorem flat_V (i : Fin 2) : Flat (W.V i) := (h.flat_c.smul _).add (flat_jmul (h.flat_t i) h.flat_c)

theorem smooth_gp (i : Fin 2) : IsSmooth (W.gp i) := by
  unfold gp; split_ifs
  exacts [(h.smooth_c.dir _).neg, h.smooth_c.dir _]

theorem flat_gp (i : Fin 2) : Flat (W.gp i) := by
  unfold gp; split_ifs
  · intro s; rw [map_neg, h.flat_c.dir h.smooth_c _ s]
  · exact h.flat_c.dir h.smooth_c _

theorem smooth_S (i : Fin 2) : IsSmooth (W.S i) :=
  (h.smooth_gp i).add (((h.smooth_grad i 0).jmul (h.smooth_gp 0)).add
    ((h.smooth_grad i 1).jmul (h.smooth_gp 1)))

theorem flat_S (i : Fin 2) : Flat (W.S i) :=
  (h.flat_gp i).add ((flat_jmul (h.flat_grad i 0) (h.flat_gp 0)).add
    (flat_jmul (h.flat_grad i 1) (h.flat_gp 1)))

theorem smooth_U (i : Fin 2) : IsSmooth (W.U i) :=
  (smooth_p₁.pmulJ (h.smooth_V i)).add ((smooth_p₀.pmulJ (h.smooth_S i)).smul _)

theorem smooth_Y (i : Fin 2) : IsSmooth (W.Y i) := (h.smooth_U i).smul _

theorem smooth_Z (j i : Fin 2) : IsSmooth (W.Z j i) :=
  (smooth_p₁.pmulJ (((h.smooth_V i).dir _).add ((h.smooth_S i).smul _))).add
    ((smooth_p₀.pmulJ ((h.smooth_S i).dir _)).smul _)

theorem smooth_ξ' (i : Fin 2) : IsSmooth (W.ξ' i) := (h.smooth_ξ i).add (h.smooth_Y i)

theorem smooth_f' (i : Fin 2) : IsSmooth (W.f' i) :=
  (h.smooth_f i).add ((smooth_p₁.pmul (h.smooth_σ i)).smul _)

theorem smooth_force (k : Fin 2) : IsSmooth (force W.f W.ξ k) := isSmooth_force h.smooth_f h.smooth_ξ k

theorem flat_force (k : Fin 2) : Flat (force W.f W.ξ k) :=
  (h.flat_f k).sub ((h.flat_ξ k).map d2 d2_shift)

theorem smooth_e (k : Fin 2) : IsSmooth (W.e k) := (h.smooth_V k).d2.sub (h.smooth_σ k)
theorem flat_e (k : Fin 2) : Flat (W.e k) := ((h.flat_V k).map d2 d2_shift).sub (h.flat_σ k)

theorem smooth_G (k j : Fin 2) : IsSmooth (W.G k j) := (h.smooth_force k).dir _
theorem flat_G (k j : Fin 2) : Flat (W.G k j) := (h.flat_force k).dir (h.smooth_force k) _

theorem smooth_E (i : Fin 2) : IsSmooth (W.E i) :=
  ((h.smooth_e i).add (((h.smooth_grad 0 i).d0.tmul (h.smooth_e 0)).add
    ((h.smooth_grad 1 i).d0.tmul (h.smooth_e 1)))).add
      (((h.smooth_G 0 i).tmul (h.smooth_V 0).d0).add ((h.smooth_G 1 i).tmul (h.smooth_V 1).d0))

theorem flat_F (i j : Fin 2) : Flat (d0 (grad lab W.ξ i j)) := (h.flat_grad i j).map d0 d0_shift
theorem flat_V₀ (i : Fin 2) : Flat (d0 (W.V i)) := (h.flat_V i).map d0 d0_shift

theorem flat_E (i : Fin 2) : Flat (W.E i) := by
  have h1 := flat_tmul (h.flat_F 0 i) (h.flat_e 0)
  have h2 := flat_tmul (h.flat_F 1 i) (h.flat_e 1)
  have h3 := flat_tmul (h.flat_G 0 i) (h.flat_V₀ 0)
  have h4 := flat_tmul (h.flat_G 1 i) (h.flat_V₀ 1)
  exact ((h.flat_e i).add (h1.add h2)).add (h3.add h4)

theorem smooth_q : IsSmooth W.q := (((h.smooth_E 0).smul _).add ((h.smooth_E 1).smul _)).neg

theorem flat_q : Flat W.q := fun s => by
  have h1 := ((h.flat_E 0).smul (W.n 0)).add ((h.flat_E 1).smul (W.n 1))
  rw [q, map_neg, h1 s]

theorem smooth_q₂ : IsSmooth W.q₂ :=
  ((h.smooth_V 0).d0.tmul (h.smooth_e 0)).add ((h.smooth_V 1).d0.tmul (h.smooth_e 1))

theorem flat_q₂ : Flat W.q₂ := by
  have h1 := flat_tmul (h.flat_V₀ 0) (h.flat_e 0)
  have h2 := flat_tmul (h.flat_V₀ 1) (h.flat_e 1)
  exact h1.add h2

/-- Derivative of a product of the profile with a field of the labels. -/
theorem dir_D_p₀J {a : Jet τ} (ha : IsSmooth a) (fa : Flat a) (j : Fin 2) :
    dir (W.D j) (W.A • pmulJ τ W.p₀ a) = W.n j • pmulJ τ W.p₁ a + W.A • pmulJ τ W.p₀ (dir (lab j) a) := by
  rw [dir_smul _ (smooth_p₀.pmulJ ha), dir_pmulJ smooth_p₀ ha, dir_D_p₀, dir_D_flat fa, smul_add,
    map_smul, smul_apply, smul_smul]
  congr 2
  rw [← mul_assoc, h.A_mul_N, one_mul]

theorem dir_D_p₁J {a : Jet τ} (ha : IsSmooth a) (fa : Flat a) (j : Fin 2) :
    dir (W.D j) (W.A • pmulJ τ W.p₁ a) = W.n j • pmulJ τ W.p₂ a + W.A • pmulJ τ W.p₁ (dir (lab j) a) := by
  rw [dir_smul _ (smooth_p₁.pmulJ ha), dir_pmulJ smooth_p₁ ha, dir_D_p₁, dir_D_flat fa, smul_add,
    map_smul, smul_apply, smul_smul]
  congr 2
  rw [← mul_assoc, h.A_mul_N, one_mul]

theorem smooth_w (i : Fin 2) : IsSmooth (W.w i) := by
  have h1 : IsSmooth (W.A ^ 2 • pmulJ τ W.p₀ W.c) := (smooth_p₀.pmulJ h.smooth_c).smul _
  unfold w; split_ifs
  exacts [(h1.dir _).neg, h1.dir _]

theorem null_w (i : Fin 2) : W.w i ∈ nullJets hτ := by
  have h1 : W.A ^ 2 • pmulJ τ W.p₀ W.c ∈ nullJets hτ :=
    (nullJets hτ).smul_mem _ (pmulJ_mem_nullJets _ h.null_c)
  have h2 : IsSmooth (W.A ^ 2 • pmulJ τ W.p₀ W.c) := (smooth_p₀.pmulJ h.smooth_c).smul _
  unfold w; split_ifs
  exacts [(nullJets hτ).neg_mem (dir_mem_nullJets h2 h1 _), dir_mem_nullJets h2 h1 _]

theorem div_w : divJ W.D W.w = 0 := by
  have h1 : IsSmooth (W.A ^ 2 • pmulJ τ W.p₀ W.c) := (smooth_p₀.pmulJ h.smooth_c).smul _
  change dir (W.D 0) (-dir (W.D 1) _) + dir (W.D 1) (dir (W.D 0) _) = 0
  rw [dir_neg (h1.dir _), dir_comm h1, neg_add_cancel]

theorem w_eq (i : Fin 2) :
    W.w i = W.A • (W.pn i • pmulJ τ W.p₁ W.c + W.A • pmulJ τ W.p₀ (W.gp i)) := by
  have h1 : ∀ j, dir (W.D j) (W.A ^ 2 • pmulJ τ W.p₀ W.c) =
      W.A • (W.n j • pmulJ τ W.p₁ W.c + W.A • pmulJ τ W.p₀ (dir (lab j) W.c)) := fun j => by
    rw [sq, mul_smul, dir_smul _ ((smooth_p₀.pmulJ h.smooth_c).smul _),
      h.dir_D_p₀J h.smooth_c h.flat_c]
  fin_cases i
  · change -dir (W.D 1) _ = W.A • (-W.n 1 • _ + W.A • pmulJ τ W.p₀ (-dir (lab 1) W.c))
    rw [h1, map_neg]
    module
  · exact h1 0

theorem grad_D (i j : Fin 2) : grad W.D W.ξ i j = grad lab W.ξ i j := dir_D_flat (h.flat_ξ i) j

/-- The displacement of the wave is the flow gradient applied to a divergence free field. -/
theorem actF_w (i : Fin 2) : actF W.D W.ξ W.w i = W.Y i := by
  rw [actF, Fin.sum_univ_two, h.grad_D, h.grad_D, h.w_eq, h.w_eq, h.w_eq]
  unfold Y U V S t
  refine Jet.ext ?_ ?_ ?_ <;> refine TF.ext fun t x => ?_ <;>
    · simp only [d0_add, d1_add, d2_add, d0_smul, d1_smul, d2_smul, d0_jmul, d1_jmul, d2_jmul, d0_pmulJ,
        d1_pmulJ, d2_pmulJ, ev_add, ev_smul, ev_mul, ev_pmul]
      ring

theorem null_Y (i : Fin 2) : W.Y i ∈ nullJets hτ := by
  rw [← h.actF_w, actF, Fin.sum_univ_two, h.grad_D, h.grad_D]
  exact (nullJets hτ).add_mem (h.null_w i) ((nullJets hτ).add_mem
    (jmul_mem_nullJets (dir_mem_realJets (h.smooth_ξ i) (h.real_ξ i) _) (h.null_w 0))
    (jmul_mem_nullJets (dir_mem_realJets (h.smooth_ξ i) (h.real_ξ i) _) (h.null_w 1)))

theorem real_ξ' (i : Fin 2) : W.ξ' i ∈ realJets hτ := (realJets hτ).add_mem (h.real_ξ i) (h.null_Y i).1

theorem grad_Y (i j : Fin 2) :
    grad W.D W.Y i j = W.n j • pmulJ τ W.p₂ (W.V i) + W.A • W.Z j i := by
  change dir (W.D j) (W.A • (pmulJ τ W.p₁ (W.V i) + W.A • pmulJ τ W.p₀ (W.S i))) = _
  rw [smul_add, dir_add ((smooth_p₁.pmulJ (h.smooth_V i)).smul _)
    (((smooth_p₀.pmulJ (h.smooth_S i)).smul _).smul _), h.dir_D_p₁J (h.smooth_V i) (h.flat_V i),
    dir_smul _ ((smooth_p₀.pmulJ (h.smooth_S i)).smul _), h.dir_D_p₀J (h.smooth_S i) (h.flat_S i)]
  unfold Z
  rw [map_add, map_smul]
  module

/-- The gradient of the new displacement. -/
theorem grad_ξ' (i j : Fin 2) : grad W.D W.ξ' i j =
    grad lab W.ξ i j + (W.n j • pmulJ τ W.p₂ (W.V i) + W.A • W.Z j i) := by
  rw [ξ', grad_add h.smooth_ξ h.smooth_Y, h.grad_D, h.grad_Y]

end Good

end WaveData

end TruthMines.BoussinesqPlaneBlowup
