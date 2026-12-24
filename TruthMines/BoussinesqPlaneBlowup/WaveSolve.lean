import TruthMines.BoussinesqPlaneBlowup.FlowInverse
import TruthMines.BoussinesqPlaneBlowup.NewtonLimit
import TruthMines.BoussinesqPlaneBlowup.WaveForm
import TruthMines.BoussinesqPlaneBlowup.WaveTame

/-!
# Solvability at the state with the explicit wave

The bounds of the pressure Hessian and of the flow gradient at the new state, with explicit constants,
and the inverse of the linearized equations there.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

/-- Bounds for all fields that enter the new state. -/
structure WaveData.Bounds (W : WaveData τ) (B : ℝ) : Prop where
  one_le : 1 ≤ B
  grad : ∀ i j, ‖grad lab W.ξ i j‖ ≤ B
  G : ∀ i j, ‖W.G i j‖ ≤ B
  c : ‖W.c‖ ≤ B
  V : ∀ k, ‖W.V k‖ ≤ B
  e : ∀ k, ‖W.e k‖ ≤ B
  Z : ∀ j k, ‖W.Z j k‖ ≤ B
  H : ∀ k j, ‖W.H k j‖ ≤ B
  grad' : ∀ i j, ‖BoussinesqPlaneBlowup.grad W.D W.ξ' i j‖ ≤ B
  force' : ∀ k j, ‖dir (W.D j) (force W.f' W.ξ' k)‖ ≤ B

theorem abs_ev_d0_le {a : Jet τ} {B : ℝ} (h : ‖a‖ ≤ B) (t : Time τ) (x : Lab) : |ev (d0 a) t x| ≤ B :=
  (abs_ev_le _ t x).trans ((norm_d0_le a).trans h)

theorem abs_two_le {a b C : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ C) (hb : |b| ≤ C) (v : Fin 2 → ℝ) :
    |a * v 0 + b * v 1| ≤ 2 * C * ‖vec v‖ := by
  have hv := abs_le_norm_vec v
  calc _ ≤ |a * v 0| + |b * v 1| := abs_add_le _ _
    _ = |a| * |v 0| + |b| * |v 1| := by rw [abs_mul, abs_mul]
    _ ≤ C * ‖vec v‖ + C * ‖vec v‖ := by gcongr; exacts [hv 0, hv 1]
    _ = _ := by ring

namespace WaveData.Good

variable {W : WaveData τ} {hτ : 0 < τ} (h : W.Good hτ)
include h

theorem abs_n_le (j : Fin 2) : |W.n j| ≤ 1 := by
  have h1 := h.unit
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  fin_cases j
  · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (W.n 1)]
  · simp only [Fin.mk_one]; nlinarith [sq_nonneg (W.n 0)]

theorem A_pos : 0 < W.A := inv_pos.2 h.N_pos

/-- The two bounds at the new state. -/
theorem start_form {μ ν B : ℝ} (hb : W.Bounds B) (hm : 2 ≤ W.m) (hf : FormLe lab W.f W.ξ μ)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : μ + 2 * ν ≤ 1)
    (hQ : ∀ t x, ev W.q t x * ((W.pn 0 + ev (d0 (W.t 0)) t x) ^ 2 +
      (W.pn 1 + ev (d0 (W.t 1)) t x) ^ 2) ≤ ν)
    (hB : ∀ t x, |ev W.q t x| * ((W.pn 0 + ev (d0 (W.t 0)) t x) ^ 2 +
      (W.pn 1 + ev (d0 (W.t 1)) t x) ^ 2) ≤ ν * (W.m - 1))
    (hs : 80 * B ^ 3 * W.A ≤ 1) :
    FormLe W.D W.f' W.ξ' (μ + 2 * ν + 80000 * B ^ 7 * W.A) ∧ FlowGe W.D W.ξ' (20 * B ^ 2) := by
  have hB1 := hb.one_le
  have hB0 : 0 ≤ B := by linarith
  have hA := h.A_pos.le
  have hm' : (2 : ℝ) ≤ W.m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < W.m - 1 := by linarith
  have hp1 := abs_fejer₂_le hm
  have hF := flowGe_of_jac h.jac hB1 fun i j => abs_ev_d0_le (hb.grad i j)
  have key : ∀ t x (v : Fin 2 → ℝ),
      ⟪vec (forceVec W.D W.f' W.ξ' t x v), vec (flowVec W.D W.ξ' t x v)⟫ ≤
        (μ + 2 * ν + 20 * (10 * B ^ 2) ^ 3 * (4 * B * W.A)) * ‖vec (flowVec W.D W.ξ' t x v)‖ ^ 2 ∧
      ‖vec v‖ ≤ 2 * (10 * B ^ 2) * ‖vec (flowVec W.D W.ξ' t x v)‖ := by
    intro t x v
    set s := W.n 0 * v 0 + W.n 1 * v 1 with hsdef
    set y : Fin 2 → ℝ := fun k => flowVec lab W.ξ t x v k + s * W.p₂ x * ev (d0 (W.V k)) t x with hy
    set g : Fin 2 → ℝ := fun k => forceVec lab W.f W.ξ t x v k - s * W.p₂ x * ev (W.e k) t x with hg
    set r₁ : Fin 2 → ℝ := fun k =>
      W.A * (ev (d0 (W.Z 0 k)) t x * v 0 + ev (d0 (W.Z 1 k)) t x * v 1) with hr₁
    set r₂ : Fin 2 → ℝ := fun k => W.A * (ev (W.H k 0) t x * v 0 + ev (W.H k 1) t x * v 1) with hr₂
    have s1 : flowVec W.D W.ξ' t x v = y + r₁ := by
      funext k
      simp only [flowVec, h.grad_ξ', hy, hr₁, Pi.add_apply, d0_add, d0_smul, d0_pmulJ, ev_add, ev_smul,
        ev_pmul, hsdef]
      ring
    have s2 : forceVec W.D W.f' W.ξ' t x v = g + r₂ := by
      funext k
      simp only [forceVec, h.dir_force', hg, hr₂, Pi.add_apply, ev_add, ev_sub, ev_smul, ev_pmul, hsdef, G]
      ring
    have h0 : 0 ≤ ‖vec v‖ := norm_nonneg _
    have hv := abs_le_norm_vec v
    have hBsq : B ≤ B ^ 2 := by nlinarith
    have hBv : B * ‖vec v‖ ≤ B ^ 2 * ‖vec v‖ := by gcongr
    have hBv0 : 0 ≤ B * ‖vec v‖ := by positivity
    have hsb : |s * W.p₂ x| ≤ 2 * ‖vec v‖ := by
      rw [abs_mul]
      calc _ ≤ (2 * 1 * ‖vec v‖) * 1 := by
            gcongr
            exacts [abs_two_le zero_le_one (h.abs_n_le 0) (h.abs_n_le 1) v, hp1 x]
        _ = _ := by ring
    have hsX : ∀ {X : ℝ}, |X| ≤ B → |s * W.p₂ x * X| ≤ 2 * B * ‖vec v‖ := fun hX => by
      rw [abs_mul]
      calc _ ≤ (2 * ‖vec v‖) * B := by gcongr
        _ = _ := by ring
    have hC : ∀ t x, |ev (d0 W.c) t x| ≤ B := fun t x => abs_ev_d0_le hb.c t x
    have hlow := h.flow_main hF (by positivity) hC hp1 t x v (y := y) fun k => rfl
    rw [s1, s2, vec_add, vec_add]
    refine form_perturb h0 (by positivity) hμν (by nlinarith) (by positivity) (by nlinarith) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [inner_vec, norm_vec_sq]
      have h2 := h.form_main hf hν (inv_nonneg.2 hm1.le) (fejer₂_ge hm) hp1 hQ hB t x v (y := y) (g := g)
        (fun k => rfl) fun k => rfl
      have e1 : ((W.m : ℝ) - 1)⁻¹ * (ν * (W.m - 1)) = ν := by field_simp
      rw [e1] at h2
      exact h2.trans (le_of_eq (by ring))
    · refine hlow.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      nlinarith
    · refine (norm_vec_le (C := 4 * B * ‖vec v‖) (by positivity) fun k => ?_).trans (by linarith)
      have e1 : |forceVec lab W.f W.ξ t x v k| ≤ 2 * B * ‖vec v‖ :=
        abs_two_le hB0 ((abs_ev_le _ t x).trans (hb.G k 0)) ((abs_ev_le _ t x).trans (hb.G k 1)) v
      have e2 := hsX ((abs_ev_le (W.e k) t x).trans (hb.e k))
      exact (abs_sub _ _).trans (by linarith)
    · refine (norm_vec_le (C := 5 * B * ‖vec v‖) (by positivity) fun k => ?_).trans (by linarith)
      have e1 : |flowVec lab W.ξ t x v k| ≤ ‖vec v‖ + 2 * B * ‖vec v‖ :=
        (abs_add_le _ _).trans (add_le_add (hv k)
          (abs_two_le hB0 (abs_ev_d0_le (hb.grad k 0) t x) (abs_ev_d0_le (hb.grad k 1) t x) v))
      have e2 := hsX (abs_ev_d0_le (hb.V k) t x)
      refine (abs_add_le _ _).trans ?_
      nlinarith
    · refine (norm_vec_le (C := 2 * B * W.A * ‖vec v‖) (by positivity) fun k => ?_).trans (by linarith)
      rw [hr₁, abs_mul, abs_of_nonneg hA]
      calc _ ≤ W.A * (2 * B * ‖vec v‖) := by
            gcongr
            exact abs_two_le hB0 (abs_ev_d0_le (hb.Z 0 k) t x) (abs_ev_d0_le (hb.Z 1 k) t x) v
        _ = _ := by ring
    · refine (norm_vec_le (C := 2 * B * W.A * ‖vec v‖) (by positivity) fun k => ?_).trans (by linarith)
      rw [hr₂, abs_mul, abs_of_nonneg hA]
      calc _ ≤ W.A * (2 * B * ‖vec v‖) := by
            gcongr
            exact abs_two_le hB0 ((abs_ev_le _ t x).trans (hb.H k 0)) ((abs_ev_le _ t x).trans (hb.H k 1)) v
        _ = _ := by ring
  refine ⟨fun t x v => ?_, fun t x v => ?_⟩
  · have h1 := (key t x v).1
    rw [inner_vec, norm_vec_sq] at h1
    exact h1.trans (le_of_eq (by ring))
  · have h1 := (key t x v).2
    rw [← norm_vec_sq, ← norm_vec_sq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans (le_of_eq (by ring))) 2

end WaveData.Good

/-- The inverse of the linearized equations at a state with a pressure Hessian of size at most `1/2`. -/
theorem exists_inverse {hτ : 0 < τ} (h1 : τ ≤ 1) {d : Fin 2 → Shifts} {f : Fin 2 → TF τ}
    {ξ : Fin 2 → Jet τ} (hs : ∀ i, IsSmooth (ξ i)) (hr : ∀ i, ξ i ∈ realJets hτ) {B : ℝ≥0} (hB : 1 ≤ B)
    (b1 : ∀ i j, ‖grad d ξ i j‖ ≤ B) (b2 : ∀ k j, ‖dir (d j) (force f ξ k)‖ ≤ B) {μ : ℝ}
    (hμ : μ ≤ 1 / 2) (hform : FormLe d f ξ μ) (hflow : FlowGe d ξ (20 * B ^ 2)) :
    ∃ e : TH τ ≃L[ℝ] TH τ, (e : TH τ →L[ℝ] TH τ) = opOf hτ d (coef d f ξ) ∧
      ‖(e.symm : TH τ →L[ℝ] TH τ)‖₊ ≤ 124 * (20 * B ^ 2) ^ 17 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have n0 : ∀ i j, ‖d0 (grad d ξ i j)‖ ≤ B := fun i j => (norm_d0_le _).trans (b1 i j)
  have n1 : ∀ i j, ‖d1 (grad d ξ i j)‖ ≤ B := fun i j => (norm_d1_le _).trans (b1 i j)
  have n2 : ∀ i j, ‖d2 (grad d ξ i j)‖ ≤ B := fun i j => (norm_d2_le _).trans (b1 i j)
  have nm : ∀ {a b : TF τ}, ‖a‖ ≤ B → ‖b‖ ≤ B → ‖a ⋆ b‖ ≤ (B : ℝ) * B := fun ha hb =>
    (norm_tmul_apply_le _ _).trans (by gcongr)
  have hcoef : ∀ k i j, ‖coef d f ξ k i j‖ ≤ 6 * (B : ℝ) ^ 2 := by
    intro k i j
    have hBB : (B : ℝ) ≤ B * B := by nlinarith
    unfold coef
    simp only [Fin.sum_univ_two]
    split_ifs
    · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
      linarith [n0 i j, n0 j i, nm (n0 0 i) (n0 0 j), nm (n0 1 i) (n0 1 j)]
    · refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
      linarith [n1 i j, nm (n0 0 i) (n1 0 j), nm (n0 1 i) (n1 1 j), sq_nonneg (B : ℝ)]
    · refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
        (norm_add_le _ _))) ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _)))).trans ?_)
      linarith [n2 i j, nm (n0 0 i) (n2 0 j), nm (n0 1 i) (n2 1 j), b2 j i, nm (b2 0 i) (n0 0 j),
        nm (b2 1 i) (n0 1 j)]
  refine exists_equiv_opOf (hτ := hτ) h1 d (Φ := grad d ξ)
    (Bm := fun i j => dir (d i) (force f ξ j) + ∑ l, dir (d i) (force f ξ l) ⋆ d0 (grad d ξ l j))
    (fun i j => dir_mem_realJets (hs i) (hr i) _) (fun i j => rfl) (fun i j => rfl) (fun i j => rfl)
    ?_ ?_ ?_ ?_ ?_
  · calc (1 : ℝ≥0) ≤ 20 * 1 := by norm_num
      _ ≤ 20 * B ^ 2 := by gcongr; exact one_le_pow₀ hB
  · intro i j
    push_cast
    have := n1 i j
    nlinarith
  · intro k i j
    push_cast
    have := hcoef k i j
    have h2 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    nlinarith
  · intro t x v
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    push_cast
    exact hflow t x v
  · intro t x v
    have h2 := hform t x v
    have h3 : 0 ≤ flowVec d ξ t x v 0 ^ 2 + flowVec d ξ t x v 1 ^ 2 := by positivity
    simp only [Fin.sum_univ_two, ev_add, ev_mul]
    refine le_trans (le_of_eq ?_) (h2.trans ((mul_le_mul_of_nonneg_right hμ h3).trans (le_of_eq ?_)))
    · simp only [forceVec, flowVec]; ring
    · simp only [flowVec]

end TruthMines.BoussinesqPlaneBlowup
