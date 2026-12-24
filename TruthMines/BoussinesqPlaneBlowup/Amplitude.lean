import TruthMines.BoussinesqPlaneBlowup.WaveFlow

/-!
# The amplitude equation

The amplitude `c(t, a)` of a wave solves `T · ((c T)'' - σ) + c T · G_{n^⊥} = 0` with `c = 0` at both ends of
the time interval. For every label this is a scalar two-point problem. It is a special case of the linear
problem for flows, with the derivatives `(∂₁, 0)` instead of `(∂₁, ∂₂)`: a field with `∂₁ f = 0` vanishes, so
the projection keeps the second component only.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

section Invariance

variable {τ : ℝ}

/-- A square integrable function on the label space that does not depend on the first label vanishes. -/
theorem bc_eq_zero_of_invariant {f : WaveField} (h : ∀ (s : ℝ) (x : Lab),
    WaveField.bc f (x.1 + s, x.2) = WaveField.bc f x) : f = 0 := by
  have h1 : Integrable (fun x : Lab => WaveField.bc f x ^ 2) := by
    have h2 : MemLp (WaveField.bc f : Lab → ℝ) 2 volume :=
      (memLp_congr_ae (WaveField.l2_ae f)).1 (Lp.memLp _)
    exact (memLp_two_iff_integrable_sq (WaveField.bc f).continuous.aestronglyMeasurable).1 h2
  have h2 : ∀ᵐ y : ℝ × UnitAddCircle, Integrable fun x : ℝ => WaveField.bc f (x, y) ^ 2 :=
    h1.prod_left_ae
  have h3 : ∀ᵐ y : ℝ × UnitAddCircle, WaveField.bc f (0, y) = 0 := by
    filter_upwards [h2] with y hy
    have h4 : (fun x : ℝ => WaveField.bc f (x, y) ^ 2) = fun _ => WaveField.bc f (0, y) ^ 2 := by
      funext x
      have := h x (0, y)
      rw [show ((0 : ℝ), y).1 + x = x from zero_add x] at this
      rw [this]
    rw [h4, integrable_const_iff] at hy
    rcases hy with hy | hy
    · exact pow_eq_zero_iff two_ne_zero |>.1 hy
    · exact absurd hy.measure_univ_lt_top (by simp)
  have h4 : Continuous fun y : ℝ × UnitAddCircle => WaveField.bc f (0, y) :=
    (WaveField.bc f).continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have h5 : (fun y : ℝ × UnitAddCircle => WaveField.bc f (0, y)) = fun _ => 0 :=
    (h4.ae_eq_iff_eq volume continuous_const).1 h3
  refine WaveField.ext fun x => ?_
  have h6 := h x.1 (0, x.2)
  rw [show ((0 : ℝ), x.2).1 + x.1 = x.1 from zero_add x.1] at h6
  rw [show x = (x.1, x.2) from rfl]
  change WaveField.bc f (x.1, x.2) = WaveField.bc (0 : WaveField) (x.1, x.2)
  rw [show WaveField.bc f (x.1, x.2) = WaveField.bc f (0, x.2) from h6, congrFun h5 x.2, map_zero]
  rfl

/-- A direction with derivative zero is a period. -/
theorem shift_of_dir_eq_zero {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] {x : B}
    (hx : IsSmooth x) {e : Shifts} (h : dir e x = 0) (s : ℝ) : shift (s • e) x = x := by
  have h1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => shift (r • e) x) 0 r := fun r => by
    have := hasDerivAt_shift hx e r
    rwa [h, map_zero] at this
  have h2 := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv) s 0
  rw [h2, zero_smul, shift_zero]

theorem eq_zero_of_dir_eq_zero {f : TF τ} (hf : IsSmooth f) (h : dir (1, 0, 0) f = 0) : f = 0 :=
  TF.ext_time fun t => by
    rw [map_zero]
    refine bc_eq_zero_of_invariant fun s x => ?_
    have h1 := congrArg (fun g => ev g t x) (shift_of_dir_eq_zero hf h s)
    change ev f t (x + toLab (s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) = ev f t x at h1
    have h2 : x + toLab (s • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) = (x.1 + s, x.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change x.1 + s * 1 = _; rw [mul_one]
      · change x.2.1 + s * 0 = _; rw [mul_zero, add_zero]
      · change x.2.2 + ((s * 0 : ℝ) : UnitAddCircle) = _; rw [mul_zero, AddCircle.coe_zero, add_zero]
    rw [h2] at h1
    exact h1

theorem jet_eq_zero_of_dir_eq_zero {a : Jet τ} (ha : IsSmooth a) (h : dir (1, 0, 0) a = 0) : a = 0 := by
  refine Jet.ext ?_ ?_ ?_
  · rw [d0_zero]; exact eq_zero_of_dir_eq_zero ha.d0 (by rw [dir_d0 ha, h, d0_zero])
  · rw [d1_zero]; exact eq_zero_of_dir_eq_zero ha.d1 (by rw [dir_d1 ha, h, d1_zero])
  · rw [d2_zero]; exact eq_zero_of_dir_eq_zero ha.d2 (by rw [dir_d2 ha, h, d2_zero])

end Invariance

namespace WaveData

variable {τ : ℝ} (W : WaveData τ)

/-- The matrix that rotates `n^⊥` to `T`, minus the identity. -/
noncomputable def rot (i j : Fin 2) : Jet τ :=
  if i = j then W.pn 0 • W.t 0 + W.pn 1 • W.t 1 else
    if i = 0 then W.n 0 • W.t 0 + W.n 1 • W.t 1 else -(W.n 0 • W.t 0 + W.n 1 • W.t 1)

/-- The derivative of the pressure force in the direction `n^⊥`. -/
noncomputable def Gn (k : Fin 2) : TF τ := W.pn 0 • W.G k 0 + W.pn 1 • W.G k 1

/-- `T · G_{n^⊥}`. -/
noncomputable def tGn : TF τ :=
  (W.pn 0 • W.Gn 0 + W.pn 1 • W.Gn 1) + (d0 (W.t 0) ⋆ W.Gn 0 + d0 (W.t 1) ⋆ W.Gn 1)

/-- The zeroth order term of the amplitude problem. -/
noncomputable def ampB (i j : Fin 2) : TF τ := if i = 1 then (if j = 1 then W.tGn else 0) else 0

/-- The coefficients of the amplitude problem. -/
noncomputable def ampC : Coef τ := fun k i j =>
  if k = 0 then d0 (W.rot i j) + d0 (W.rot j i) + ∑ l, d0 (W.rot l i) ⋆ d0 (W.rot l j) else
    if k = 1 then d1 (W.rot i j) + ∑ l, d0 (W.rot l i) ⋆ d1 (W.rot l j) else
      d2 (W.rot i j) + ∑ l, d0 (W.rot l i) ⋆ d2 (W.rot l j) + W.ampB i j

/-- The right side of the amplitude problem. -/
noncomputable def ampR (i : Fin 2) : TF τ :=
  if i = 1 then (W.pn 0 • W.σ 0 + W.pn 1 • W.σ 1) + (d0 (W.t 0) ⋆ W.σ 0 + d0 (W.t 1) ⋆ W.σ 1) else 0

/-- The label directions of the amplitude problem. -/
def ampD (i : Fin 2) : Shifts := if i = 0 then (1, 0, 0) else 0

/-- The amplitude equation in the form used by the solver. -/
theorem amp_iff (hu : W.n 0 ^ 2 + W.n 1 ^ 2 = 1) : W.pn 0 • W.E 0 + W.pn 1 • W.E 1 = 0 ↔
    d2 W.c + (W.ampC 0 1 1 ⋆ d2 W.c + (2 : ℝ) • (W.ampC 1 1 1 ⋆ d1 W.c) + W.ampC 2 1 1 ⋆ d0 W.c) =
      W.ampR 1 := by
  have key : W.pn 0 • W.E 0 + W.pn 1 • W.E 1 =
      d2 W.c + (W.ampC 0 1 1 ⋆ d2 W.c + (2 : ℝ) • (W.ampC 1 1 1 ⋆ d1 W.c) + W.ampC 2 1 1 ⋆ d0 W.c) -
        W.ampR 1 := by
    have hp0 : W.pn 0 = -W.n 1 := rfl
    have hp1 : W.pn 1 = W.n 0 := rfl
    have e0 : W.rot 1 1 = W.pn 0 • W.t 0 + W.pn 1 • W.t 1 := rfl
    have e1 : W.rot 0 1 = W.n 0 • W.t 0 + W.n 1 • W.t 1 := rfl
    have t0 : ∀ k, d0 (W.t k) = W.pn 0 • d0 (grad lab W.ξ k 0) + W.pn 1 • d0 (grad lab W.ξ k 1) := fun k => by
      rw [WaveData.t, d0_add, d0_smul, d0_smul]
    refine TF.ext fun t x => ?_
    have h0 : ampC W 0 1 1 = d0 (W.rot 1 1) + d0 (W.rot 1 1) + (d0 (W.rot 0 1) ⋆ d0 (W.rot 0 1) +
      d0 (W.rot 1 1) ⋆ d0 (W.rot 1 1)) := by
        rw [← Fin.sum_univ_two (fun l => d0 (W.rot l 1) ⋆ d0 (W.rot l 1))]; rfl
    have h1 : ampC W 1 1 1 = d1 (W.rot 1 1) + (d0 (W.rot 0 1) ⋆ d1 (W.rot 0 1) +
      d0 (W.rot 1 1) ⋆ d1 (W.rot 1 1)) := by
        rw [← Fin.sum_univ_two (fun l => d0 (W.rot l 1) ⋆ d1 (W.rot l 1))]; rfl
    have h2 : ampC W 2 1 1 = d2 (W.rot 1 1) + (d0 (W.rot 0 1) ⋆ d2 (W.rot 0 1) +
      d0 (W.rot 1 1) ⋆ d2 (W.rot 1 1)) + W.tGn := by
        rw [← Fin.sum_univ_two (fun l => d0 (W.rot l 1) ⋆ d2 (W.rot l 1))]; rfl
    have h3 : W.ampR 1 = (W.pn 0 • W.σ 0 + W.pn 1 • W.σ 1) +
      (d0 (W.t 0) ⋆ W.σ 0 + d0 (W.t 1) ⋆ W.σ 1) := rfl
    rw [h0, h1, h2, h3, e0, e1]
    simp only [E, e, V, tGn, Gn, d0_add, d1_add, d2_add, d0_smul, d1_smul, d2_smul, d0_jmul, d2_jmul,
      ev_add, ev_sub, ev_smul, ev_mul]
    have s0 := congrArg (fun a => ev a t x) (t0 0)
    have s1 := congrArg (fun a => ev a t x) (t0 1)
    simp only [ev_add, ev_smul] at s0 s1
    rw [hp0, hp1] at s0 s1 ⊢
    set c0 := ev (d0 W.c) t x
    set c1 := ev (d1 W.c) t x
    set c2 := ev (d2 W.c) t x
    set a0 := ev (d0 (W.t 0)) t x
    set a1 := ev (d0 (W.t 1)) t x
    set b0 := ev (d1 (W.t 0)) t x
    set b1 := ev (d1 (W.t 1)) t x
    set f0 := ev (d2 (W.t 0)) t x
    set f1 := ev (d2 (W.t 1)) t x
    linear_combination (c2 - c2 * (a0 ^ 2 + a1 ^ 2) - 2 * c1 * (a0 * b0 + a1 * b1) -
      c0 * (a0 * f0 + a1 * f1)) * hu -
      (-W.n 1 * c2 + (f0 * c0 + 2 * (b0 * c1) + a0 * c2) - ev (W.σ 0) t x) * s0 -
      (W.n 0 * c2 + (f1 * c0 + 2 * (b1 * c1) + a1 * c2) - ev (W.σ 1) t x) * s1
  rw [key, sub_eq_zero]

end WaveData

/-- The hypotheses on the base flow and on the direction of the wave. The amplitude and the forces that are
added are not mentioned. -/
structure WaveData.Base {τ : ℝ} (W : WaveData τ) (hτ : 0 < τ) : Prop where
  unit : W.n 0 ^ 2 + W.n 1 ^ 2 = 1
  N_pos : 0 < W.N
  smooth_ξ : ∀ i, IsSmooth (W.ξ i)
  flat_ξ : ∀ i, Flat (W.ξ i)
  real_ξ : ∀ i, W.ξ i ∈ realJets hτ
  smooth_f : ∀ i, IsSmooth (W.f i)
  flat_f : ∀ i, Flat (W.f i)
  jac : jacE lab W.ξ = 0
  curl : curlT lab (presE lab W.f W.ξ 0) = 0

namespace WaveData.Base

variable {τ : ℝ} {W : WaveData τ} {hτ : 0 < τ} (h : W.Base hτ)
include h

theorem smooth_grad (i j : Fin 2) : IsSmooth (grad lab W.ξ i j) := (h.smooth_ξ i).dir _
theorem flat_grad (i j : Fin 2) : Flat (grad lab W.ξ i j) := (h.flat_ξ i).dir (h.smooth_ξ i) _
theorem real_grad (i j : Fin 2) : grad lab W.ξ i j ∈ realJets hτ :=
  dir_mem_realJets (h.smooth_ξ i) (h.real_ξ i) _

theorem flat_t (i : Fin 2) : Flat (W.t i) := ((h.flat_grad i 0).smul _).add ((h.flat_grad i 1).smul _)
theorem real_t (i : Fin 2) : W.t i ∈ realJets hτ :=
  (realJets hτ).add_mem ((realJets hτ).smul_mem _ (h.real_grad i 0))
    ((realJets hτ).smul_mem _ (h.real_grad i 1))

theorem flat_rot (i j : Fin 2) : Flat (W.rot i j) := by
  unfold WaveData.rot
  split_ifs
  · exact ((h.flat_t 0).smul _).add ((h.flat_t 1).smul _)
  · exact ((h.flat_t 0).smul _).add ((h.flat_t 1).smul _)
  · intro s; rw [map_neg, (((h.flat_t 0).smul (W.n 0)).add ((h.flat_t 1).smul (W.n 1))) s]

theorem real_rot (i j : Fin 2) : W.rot i j ∈ realJets hτ := by
  have h1 : ∀ a b : ℝ, a • W.t 0 + b • W.t 1 ∈ realJets hτ := fun a b =>
    (realJets hτ).add_mem ((realJets hτ).smul_mem _ (h.real_t 0)) ((realJets hτ).smul_mem _ (h.real_t 1))
  unfold WaveData.rot
  split_ifs
  exacts [h1 _ _, h1 _ _, (realJets hτ).neg_mem (h1 _ _)]

theorem smooth_force (k : Fin 2) : IsSmooth (force W.f W.ξ k) := (h.smooth_f k).sub (h.smooth_ξ k).d2
theorem flat_force (k : Fin 2) : Flat (force W.f W.ξ k) :=
  (h.flat_f k).sub ((h.flat_ξ k).map d2 d2_shift)
theorem flat_G (k j : Fin 2) : Flat (W.G k j) := (h.flat_force k).dir (h.smooth_force k) _
theorem flat_Gn (k : Fin 2) : Flat (W.Gn k) := ((h.flat_G k 0).smul _).add ((h.flat_G k 1).smul _)

omit h in
theorem flat_mul {a b : TF τ} (ha : Flat a) (hb : Flat b) : Flat (a ⋆ b) := fun s => by
  rw [← tmul_shift, ha s, hb s]

theorem flat_tGn : Flat W.tGn :=
  (((h.flat_Gn 0).smul _).add ((h.flat_Gn 1).smul _)).add
    ((flat_mul ((h.flat_t 0).map d0 d0_shift) (h.flat_Gn 0)).add
      (flat_mul ((h.flat_t 1).map d0 d0_shift) (h.flat_Gn 1)))

theorem flat_ampB (i j : Fin 2) : Flat (W.ampB i j) := by
  unfold WaveData.ampB
  split_ifs
  exacts [h.flat_tGn, fun s => map_zero _, fun s => map_zero _]

theorem flat_ampC (k : Fin 3) (i j : Fin 2) : Flat (W.ampC k i j) := by
  have r0 : ∀ i j, Flat (d0 (W.rot i j)) := fun i j => (h.flat_rot i j).map d0 d0_shift
  have r1 : ∀ i j, Flat (d1 (W.rot i j)) := fun i j => (h.flat_rot i j).map d1 d1_shift
  have r2 : ∀ i j, Flat (d2 (W.rot i j)) := fun i j => (h.flat_rot i j).map d2 d2_shift
  unfold WaveData.ampC
  simp only [Fin.sum_univ_two]
  split_ifs
  · exact ((r0 i j).add (r0 j i)).add ((flat_mul (r0 0 i) (r0 0 j)).add (flat_mul (r0 1 i) (r0 1 j)))
  · exact (r1 i j).add ((flat_mul (r0 0 i) (r1 0 j)).add (flat_mul (r0 1 i) (r1 1 j)))
  · exact ((r2 i j).add ((flat_mul (r0 0 i) (r2 0 j)).add (flat_mul (r0 1 i) (r2 1 j)))).add
      (h.flat_ampB i j)

theorem flat_ampR (hσ : ∀ k, Flat (W.σ k)) (i : Fin 2) : Flat (W.ampR i) := by
  unfold WaveData.ampR
  split_ifs
  · exact (((hσ 0).smul _).add ((hσ 1).smul _)).add
      ((flat_mul ((h.flat_t 0).map d0 d0_shift) (hσ 0)).add
        (flat_mul ((h.flat_t 1).map d0 d0_shift) (hσ 1)))
  · exact fun s => map_zero _

omit h in
theorem ev_t (t : Time τ) (x : Lab) (k : Fin 2) : ev (d0 (W.t k)) t x =
    ev (d0 (grad lab W.ξ k 0)) t x * W.pn 0 + ev (d0 (grad lab W.ξ k 1)) t x * W.pn 1 := by
  rw [WaveData.t, d0_add, d0_smul, d0_smul, ev_add, ev_smul, ev_smul]; ring

omit h in
theorem flowVec_pn (t : Time τ) (x : Lab) (k : Fin 2) :
    flowVec lab W.ξ t x W.pn k = W.pn k + ev (d0 (W.t k)) t x := by
  rw [ev_t, flowVec]

omit h in
theorem forceVec_pn (t : Time τ) (x : Lab) (k : Fin 2) :
    forceVec lab W.f W.ξ t x W.pn k = ev (W.Gn k) t x := by
  rw [WaveData.Gn, ev_add, ev_smul, ev_smul, forceVec, WaveData.G, WaveData.G]; ring

theorem unit_pn : W.pn 0 ^ 2 + W.pn 1 ^ 2 = 1 := by
  have h1 := h.unit
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1 : W.pn 1 = W.n 0 := rfl
  rw [hp0, hp1]; linarith

theorem sum_rot (t : Time τ) (x : Lab) (v : Fin 2 → ℝ) :
    ∑ i, (v i + ∑ j, ev (d0 (W.rot i j)) t x * v j) ^ 2 = W.Tsq t x * (v 0 ^ 2 + v 1 ^ 2) := by
  have h1 := h.unit
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1 : W.pn 1 = W.n 0 := rfl
  have e0 : W.rot 0 0 = W.pn 0 • W.t 0 + W.pn 1 • W.t 1 := rfl
  have e1 : W.rot 1 1 = W.pn 0 • W.t 0 + W.pn 1 • W.t 1 := rfl
  have e2 : W.rot 0 1 = W.n 0 • W.t 0 + W.n 1 • W.t 1 := rfl
  have e3 : W.rot 1 0 = -(W.n 0 • W.t 0 + W.n 1 • W.t 1) := rfl
  simp only [Fin.sum_univ_two, e0, e1, e2, e3, d0_add, d0_smul, d0_neg, ev_add, ev_smul, ev_neg,
    WaveData.Tsq, hp0, hp1]
  set a := ev (d0 (W.t 0)) t x
  set b := ev (d0 (W.t 1)) t x
  linear_combination ((v 0 ^ 2 + v 1 ^ 2) * (a ^ 2 + b ^ 2 - 1)) * h1

theorem one_le_Tsq {R : ℝ} (hR : FlowGe lab W.ξ R) (t : Time τ) (x : Lab) :
    1 ≤ R ^ 2 * W.Tsq t x := by
  have h1 := hR t x W.pn
  rwa [h.unit_pn, flowVec_pn, flowVec_pn] at h1

omit h in
theorem tGn_le {μ : ℝ} (hf : FormLe lab W.f W.ξ μ) (t : Time τ) (x : Lab) :
    ev W.tGn t x ≤ μ * W.Tsq t x := by
  have h1 := hf t x W.pn
  rw [flowVec_pn, flowVec_pn, forceVec_pn, forceVec_pn] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [WaveData.tGn, ev_add, ev_smul, ev_mul]
  ring

/-- The inverse for the amplitude problem. -/
theorem exists_inverse (h1 : τ ≤ 1) {R : ℝ≥0} (hR : 1 ≤ R) (b1 : ∀ i j, ‖W.rot i j‖ ≤ R)
    (b2 : ∀ k i j, ‖W.ampC k i j‖ ≤ R) (b3 : ∀ i j, ‖grad lab W.ξ i j‖ ≤ R) {μ : ℝ} (hμ : μ ≤ 1 / 2)
    (hf : FormLe lab W.f W.ξ μ) :
    ∃ e : TH τ ≃L[ℝ] TH τ, (e : TH τ →L[ℝ] TH τ) = opOf hτ ampD W.ampC ∧
      ‖(e.symm : TH τ →L[ℝ] TH τ)‖₊ ≤ 124 * (4 * R) ^ 17 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hflow := flowGe_of_jac h.jac hR' fun i j t x =>
    ((abs_ev_le _ t x).trans (norm_d0_le _)).trans (b3 i j)
  have hT0 : ∀ t x, 0 ≤ W.Tsq t x := fun t x => by unfold WaveData.Tsq; positivity
  refine exists_equiv_opOf (hτ := hτ) h1 ampD (Φ := W.rot) (Bm := W.ampB) h.real_rot (fun i j => rfl)
    (fun i j => rfl) (fun i j => rfl) ?_ ?_ ?_ ?_ ?_
  · calc (1 : ℝ≥0) ≤ 4 * 1 := by norm_num
      _ ≤ 4 * R := by gcongr
  · intro i j
    push_cast
    have := (norm_d1_le (W.rot i j)).trans (b1 i j)
    linarith
  · intro k i j
    push_cast
    have := b2 k i j
    nlinarith
  · intro t x v
    rw [h.sum_rot, ← mul_assoc]
    push_cast
    exact le_mul_of_one_le_left (by positivity) (h.one_le_Tsq hflow t x)
  · intro t x v
    rw [h.sum_rot]
    have h2 := tGn_le hf t x
    have e00 : W.ampB 0 0 = 0 := rfl
    have e01 : W.ampB 0 1 = 0 := rfl
    have e10 : W.ampB 1 0 = 0 := rfl
    have e11 : W.ampB 1 1 = W.tGn := rfl
    simp only [Fin.sum_univ_two, e00, e01, e10, e11, ev_zero, zero_mul, add_zero, zero_add]
    calc ev W.tGn t x * v 1 * v 1 = ev W.tGn t x * v 1 ^ 2 := by ring
      _ ≤ (1 / 2 * W.Tsq t x) * v 1 ^ 2 := by
          refine mul_le_mul_of_nonneg_right (h2.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hμ (hT0 t x)
      _ ≤ (1 / 2 * W.Tsq t x) * (v 0 ^ 2 + v 1 ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (hT0 t x))
          linarith [sq_nonneg (v 0)]
      _ = _ := by ring

end WaveData.Base

theorem zero_dir {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] (x : B) :
    dir 0 x = 0 := map_zero (fderiv ℝ (orb x) 0)

theorem nnnorm_lift3L_le {m : Fin 2 → ℝ} {Λ : ℝ≥0} (h1 : 1 ≤ Λ) (h : |m 0| + |m 1| ≤ Λ) :
    ‖lift3L m‖₊ ≤ Λ := by
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  have h1' : (1 : ℝ) ≤ Λ := by exact_mod_cast h1
  refine ContinuousLinearMap.opNorm_le_bound _ Λ.2 fun v => ?_
  have a1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have a2 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have a0 : ‖v‖ ≤ Λ * ‖v‖ := le_mul_of_one_le_left (norm_nonneg _) h1'
  rw [lift3L_apply]
  refine norm_prod_le_iff.2 ⟨a1.trans a0, norm_prod_le_iff.2 ⟨a2.trans a0, ?_⟩⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (m 0), Real.norm_eq_abs (m 1)]
  calc |m 0| * ‖v.1‖ + |m 1| * ‖v.2.1‖ ≤ |m 0| * ‖v‖ + |m 1| * ‖v‖ := by gcongr
    _ = (|m 0| + |m 1|) * ‖v‖ := by ring
    _ ≤ Λ * ‖v‖ := by gcongr

theorem rest_zero {τ : ℝ} {m : Fin 2 → ℝ} : rest m (0 : TF τ) = 0 := by
  rw [rest, dir_zero, map_zero, map_zero, add_zero]

theorem restJ_mem_nullJets {τ : ℝ} {m : Fin 2 → ℝ} {hτ : 0 < τ} {a : Jet τ} (hs : IsSmooth a)
    (ha : a ∈ nullJets hτ) : restJ m a ∈ nullJets hτ := by
  have h1 : ∀ t : Time τ, atTime t (d0 a) = 0 → atTime t (d0 (restJ m a)) = 0 := fun t ht => by
    refine WaveField.ext fun x => ?_
    change ev (d0 (restJ m a)) t x = _
    rw [d0_restJ hs, ev_rest hs.d0]
    change WaveField.bc (atTime t (d0 a)) _ = _
    rw [ht, map_zero]; rfl
  exact ⟨restJ_mem_realJets hs ha.1, h1 _ ha.2.1, h1 _ ha.2.2⟩

/-- Tame data of the base flow. -/
structure TameBase {I : Type*} (P : Scale I) {τ : I → ℝ} (W : ∀ i, WaveData (τ i)) : Prop where
  ξ : ∀ k, Tame P fun i => (W i).ξ k
  f : ∀ k, Tame P fun i => (W i).f k
  unit : ∀ i, (W i).n 0 ^ 2 + (W i).n 1 ^ 2 = 1

section Solve

variable {I : Type*} {P : Scale I} {τ : I → ℝ} {hτ : ∀ i, 0 < τ i} {W : ∀ i, WaveData (τ i)}

namespace TameBase

variable (h : TameBase P W)
include h

/-- A tame wave with the same base flow, used to reuse the bounds. -/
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

theorem grad (k j : Fin 2) : Tame P fun i => grad lab (W i).ξ k j := (h.ξ k).dir_ax _

theorem t (k : Fin 2) : Tame P fun i => (W i).t k :=
  ((h.grad k 0).smul (h.pn 0)).add ((h.grad k 1).smul (h.pn 1))

theorem G (k j : Fin 2) : Tame P fun i => (W i).G k j :=
  ((h.f k).sub (h.ξ k).d2).dir_ax j.castSucc

theorem Gn (k : Fin 2) : Tame P fun i => (W i).Gn k :=
  ((h.G k 0).smul (h.pn 0)).add ((h.G k 1).smul (h.pn 1))

theorem tGn : Tame P fun i => (W i).tGn :=
  (((h.Gn 0).smul (h.pn 0)).add ((h.Gn 1).smul (h.pn 1))).add
    (((h.t 0).d0.tmul (h.Gn 0)).add ((h.t 1).d0.tmul (h.Gn 1)))

theorem rot (k j : Fin 2) : Tame P fun i => (W i).rot k j := by
  unfold WaveData.rot
  split_ifs
  exacts [((h.t 0).smul (h.pn 0)).add ((h.t 1).smul (h.pn 1)),
    ((h.t 0).smul (h.n 0)).add ((h.t 1).smul (h.n 1)),
    (((h.t 0).smul (h.n 0)).add ((h.t 1).smul (h.n 1))).neg]

theorem ampB (k j : Fin 2) : Tame P fun i => (W i).ampB k j := by
  unfold WaveData.ampB
  split_ifs
  exacts [h.tGn, Tame.zero, Tame.zero]

theorem ampC (l : Fin 3) (k j : Fin 2) : Tame P fun i => (W i).ampC l k j := by
  unfold WaveData.ampC
  split_ifs
  · exact ((h.rot k j).d0.add (h.rot j k).d0).add
      (Tame.sum _ fun l _ => (h.rot l k).d0.tmul (h.rot l j).d0)
  · exact (h.rot k j).d1.add (Tame.sum _ fun l _ => (h.rot l k).d0.tmul (h.rot l j).d1)
  · exact ((h.rot k j).d2.add (Tame.sum _ fun l _ => (h.rot l k).d0.tmul (h.rot l j).d2)).add
      (h.ampB k j)

theorem ampR (hσ : ∀ k, Tame P fun i => (W i).σ k) (k : Fin 2) : Tame P fun i => (W i).ampR k := by
  unfold WaveData.ampR
  split_ifs
  exacts [(((hσ 0).smul (h.pn 0)).add ((hσ 1).smul (h.pn 1))).add
    (((h.t 0).d0.tmul (hσ 0)).add ((h.t 1).d0.tmul (hσ 1))), Tame.zero]

end TameBase

/-- The amplitude equation has a tame solution that vanishes at both ends. -/
theorem exists_amplitude (h1 : ∀ i, τ i ≤ 1) (hb : ∀ i, (W i).Base (hτ i)) (h : TameBase P W)
    (hσ : ∀ k, Tame P fun i => (W i).σ k) (fσ : ∀ i k, Flat ((W i).σ k)) {μ : I → ℝ}
    (hμ : ∀ i, μ i ≤ 1 / 2) (hf : ∀ i, FormLe lab (W i).f (W i).ξ (μ i)) :
    ∃ c : ∀ i, Jet (τ i), Tame P c ∧ ∀ i, Flat (c i) ∧ c i ∈ nullJets (hτ i) ∧
      d2 (c i) + ((W i).ampC 0 1 1 ⋆ d2 (c i) + (2 : ℝ) • ((W i).ampC 1 1 1 ⋆ d1 (c i)) +
        (W i).ampC 2 1 1 ⋆ d0 (c i)) = (W i).ampR 1 := by
  -- the inverse
  have a1 := eventually_all.2 fun k => eventually_all.2 fun j => (h.rot k j).ev_norm
  have a2 := eventually_all.2 fun l => eventually_all.2 fun k => eventually_all.2 fun j =>
    (h.ampC l k j).ev_norm
  have a3 := eventually_all.2 fun k => eventually_all.2 fun j => (h.grad k j).ev_norm
  obtain ⟨a, ha1, ha2, ha3⟩ := (a1.and (a2.and a3)).exists
  set R : I → ℝ≥0 := fun i => P i ^ a with hR
  set K : I → ℝ≥0 := fun i => 124 * (4 * R i) ^ 17 with hK
  have pR : PolyN P R := PolyN.size_pow a
  have pK : PolyN P K := (PolyN.const 124).mul (((PolyN.const 4).mul pR).pow 17)
  have hinv : ∀ i, ∃ e : TH (τ i) ≃L[ℝ] TH (τ i),
      (e : TH (τ i) →L[ℝ] TH (τ i)) = opOf (hτ i) WaveData.ampD (W i).ampC ∧
        ‖(e.symm : TH (τ i) →L[ℝ] TH (τ i))‖₊ ≤ K i := fun i =>
    (hb i).exists_inverse (h1 i) (P.one_le_pow a i) (fun k j => ha1 k j i)
      (fun l k j => ha2 l k j i) (fun k j => ha3 k j i) (hμ i)
      (hf i)
  -- the radius
  obtain ⟨k, hk⟩ := (PolyN.const (P := P) 96).mul pK
  have r1 := eventually_all.2 fun l => eventually_all.2 fun i => eventually_all.2 fun j =>
    (h.ampC l i j).ev_near k
  have r2 := eventually_all.2 fun k => (h.ampR hσ k).ev_anorm
  obtain ⟨r, hr1, hr2⟩ := (r1.and r2).exists
  have pr : PolyN P fun i => P i ^ r := PolyN.size_pow r
  have sol : ∀ i, ∃ (w : Fin 2 → Jet (τ i)) (q : Fin 2 → TF (τ i)), (∀ k, IsSmooth (w k)) ∧
      (∀ k, IsSmooth (q k)) ∧ (∀ k, w k ∈ nullJets (hτ i)) ∧
      (∀ k, d2 (w k) + ∑ j, ((W i).ampC 0 k j ⋆ d2 (w j) + (2 : ℝ) • ((W i).ampC 1 k j ⋆ d1 (w j)) +
        (W i).ampC 2 k j ⋆ d0 (w j)) + q k = (W i).ampR k) ∧
      dir (WaveData.ampD 0) (w 0) + dir (WaveData.ampD 1) (w 1) = 0 ∧
      dir (WaveData.ampD 0) (q 1) - dir (WaveData.ampD 1) (q 0) = 0 ∧
      ∀ k, anorm ((P i ^ r)⁻¹ / 4) (w k) ≤ (4 * K i * sobConst * ((P i ^ r)⁻¹ / 4)⁻¹ ^ 3 : ℝ≥0) *
        ∑ k, anorm (P i ^ r)⁻¹ ((W i).ampR k) := fun i => by
    obtain ⟨e, he, heK⟩ := hinv i
    have hpos : 0 < (P i ^ r)⁻¹ := inv_pos.2 (pow_pos (P.pos i) r)
    refine exists_field_solution (m := (W i).ampC) (m₀ := (W i).ampC) (ρ := (P i ^ r)⁻¹)
      (σ := (P i ^ r)⁻¹ / 4) (hτ i) WaveData.ampD (h1 i) (fun l k j => (h.ampC l k j).smooth i) e he heK
      (η := (P i ^ k)⁻¹) (fun l k j => hr1 l k j i) ?_ (div_pos hpos (by norm_num)) ?_ ?_
      fun k => (h.ampR hσ k).smooth i
    · have h2 := hk i
      calc 96 * K i * (P i ^ k)⁻¹ ≤ P i ^ k * (P i ^ k)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (pow_pos (P.pos i) k).ne'
    · exact (div_le_self zero_le (by norm_num)).trans (inv_le_one_of_one_le₀ (P.one_le_pow r i))
    · exact le_of_eq (by ring)
  choose w q sw sq nw eqn div curl bound using sol
  have w0 : ∀ i, w i 0 = 0 := fun i => jet_eq_zero_of_dir_eq_zero (sw i 0) (by
    have h2 := div i
    rwa [show WaveData.ampD 1 = 0 from rfl, zero_dir, add_zero] at h2)
  have q1 : ∀ i, q i 1 = 0 := fun i => eq_zero_of_dir_eq_zero (sq i 1) (by
    have h2 := curl i
    rwa [show WaveData.ampD 1 = 0 from rfl, zero_dir, sub_zero] at h2)
  have eq1 : ∀ i, d2 (w i 1) + ((W i).ampC 0 1 1 ⋆ d2 (w i 1) +
      (2 : ℝ) • ((W i).ampC 1 1 1 ⋆ d1 (w i 1)) + (W i).ampC 2 1 1 ⋆ d0 (w i 1)) = (W i).ampR 1 := fun i => by
    have h2 := eqn i 1
    rw [Fin.sum_univ_two, w0 i, q1 i] at h2
    simpa only [d0_zero, d1_zero, d2_zero, map_zero, smul_zero, add_zero, zero_add] using h2
  have tw : Tame P fun i => w i 1 := by
    have pX : PolyN P fun i => 4 * K i * sobConst * (4 * P i ^ r) ^ 3 * (2 * P i ^ r) :=
      ((((PolyN.const 4).mul pK).mul (PolyN.const sobConst)).mul (((PolyN.const 4).mul pr).pow 3)).mul
        ((PolyN.const 2).mul pr)
    obtain ⟨C, c1, c2⟩ := (pX.ev.and ((PolyN.const (P := P) 4).mul pr).ev).exists
    refine ⟨C, fun i => ⟨sw i 1, ?_⟩⟩
    have e1 : ((P i ^ r)⁻¹ / 4)⁻¹ = 4 * P i ^ r := by rw [inv_div, div_inv_eq_mul]
    have h2 : (P i ^ C)⁻¹ ≤ (P i ^ r)⁻¹ / 4 := by
      rw [← inv_inv ((P i ^ r)⁻¹ / 4), e1]
      exact inv_anti₀ (mul_pos (by norm_num) (pow_pos (P.pos i) r)) (c2 i)
    have h3 : ∑ k, anorm (P i ^ r)⁻¹ ((W i).ampR k) ≤ ((2 * P i ^ r : ℝ≥0) : ℝ≥0∞) := by
      rw [Fin.sum_univ_two, two_mul, ENNReal.coe_add]
      exact add_le_add (hr2 0 i) (hr2 1 i)
    refine (anorm_mono h2 _).trans ((bound i 1).trans ((mul_le_mul_right h3 _).trans ?_))
    rw [e1, ← ENNReal.coe_mul]
    exact_mod_cast c1 i
  -- the restriction to phase zero
  refine ⟨fun i => restJ 0 (w i 1), ?_, fun i => ⟨flat_restJ _, restJ_mem_nullJets (sw i 1) (nw i 1), ?_⟩⟩
  · obtain ⟨C, hC⟩ := (tw.ev_anorm.and (tw.dir_ax 2).ev_anorm).exists
    refine ⟨C + 1, fun i => ⟨isSmooth_restJ (sw i 1), ?_⟩⟩
    refine (anorm_restJ_le (Λ := 1) ?_ _ (sw i 1)).trans ?_
    · exact nnnorm_lift3L_le le_rfl (by simp)
    · rw [one_mul]
      have h2 : (P i ^ (C + 1))⁻¹ ≤ (P i ^ C)⁻¹ := P.inv_pow_le (Nat.le_succ C) i
      refine (add_le_add ((anorm_mono h2 _).trans (hC.1 i)) ((anorm_mono h2 _).trans (hC.2 i))).trans ?_
      rw [← two_mul]
      exact_mod_cast P.two_mul_pow_le C i
  · have s0 := (sw i 1).d0
    have s1 := (sw i 1).d1
    have s2 := (sw i 1).d2
    have c0 := (h.ampC 0 1 1).smooth i
    have c1 := (h.ampC 1 1 1).smooth i
    have c2 := (h.ampC 2 1 1).smooth i
    have h2 := congrArg (rest (0 : Fin 2 → ℝ)) (eq1 i)
    rw [rest_of_flat ((h.ampR hσ 1).smooth i) ((hb i).flat_ampR (fσ i) 1)] at h2
    rw [← h2]
    refine TF.ext fun t x => ?_
    rw [ev_rest (s2.add (((c0.tmul s2).add ((c1.tmul s1).smul 2)).add (c2.tmul s0)))]
    simp only [d0_restJ (sw i 1), d1_restJ (sw i 1), d2_restJ (sw i 1), ev_add, ev_mul, ev_smul,
      ev_rest s0, ev_rest s1, ev_rest s2, ev_flat ((hb i).flat_ampC _ 1 1)]

end Solve

end TruthMines.BoussinesqPlaneBlowup
