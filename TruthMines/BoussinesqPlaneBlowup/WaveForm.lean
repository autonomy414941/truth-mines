import TruthMines.BoussinesqPlaneBlowup.WaveError

/-!
# The pressure Hessian after a wave is added

`FormLe d f ξ μ` says that the form `(DG v) · (F v)` is at most `μ |F v|²`. In a steady frame this is the
condition that the pressure Hessian `Π` is at most `μ`. The explicit wave raises this bound only by the
positive part of `Q = q |T|²`, by a small multiple of `|Q|`, and by terms of size `1/N`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

/-- The vector `F v` at a time and a label, with `F = 1 + Dξ`. -/
noncomputable def flowVec (d : Fin 2 → Shifts) (ξ : Fin 2 → Jet τ) (t : Time τ) (x : Lab)
    (v : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  v k + (ev (d0 (grad d ξ k 0)) t x * v 0 + ev (d0 (grad d ξ k 1)) t x * v 1)

/-- The vector `DG v` at a time and a label, with `G` the pressure force. -/
noncomputable def forceVec (d : Fin 2 → Shifts) (f : Fin 2 → TF τ) (ξ : Fin 2 → Jet τ) (t : Time τ)
    (x : Lab) (v : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  ev (dir (d 0) (force f ξ k)) t x * v 0 + ev (dir (d 1) (force f ξ k)) t x * v 1

/-- The pressure Hessian is at most `μ`. -/
def FormLe (d : Fin 2 → Shifts) (f : Fin 2 → TF τ) (ξ : Fin 2 → Jet τ) (μ : ℝ) : Prop :=
  ∀ t x (v : Fin 2 → ℝ), forceVec d f ξ t x v 0 * flowVec d ξ t x v 0 +
      forceVec d f ξ t x v 1 * flowVec d ξ t x v 1 ≤
    μ * (flowVec d ξ t x v 0 ^ 2 + flowVec d ξ t x v 1 ^ 2)

/-- The flow gradient is bounded from below. -/
def FlowGe (d : Fin 2 → Shifts) (ξ : Fin 2 → Jet τ) (R : ℝ) : Prop :=
  ∀ t x (v : Fin 2 → ℝ), v 0 ^ 2 + v 1 ^ 2 ≤
    R ^ 2 * (flowVec d ξ t x v 0 ^ 2 + flowVec d ξ t x v 1 ^ 2)

/-- Stability of the two bounds under perturbations of the matrices, for one vector. All sizes are
measured by the length `a` of the label vector. -/
theorem form_perturb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y₀ h₀ r₁ r₂ : E}
    {a μ R ε : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hs : 2 * R * ε ≤ 1) (h1 : ⟪h₀, y₀⟫ ≤ μ * ‖y₀‖ ^ 2) (h2 : a ≤ R * ‖y₀‖) (h3 : ‖h₀‖ ≤ R * a)
    (h4 : ‖y₀‖ ≤ R * a) (h5 : ‖r₁‖ ≤ ε * a) (h6 : ‖r₂‖ ≤ ε * a) :
    ⟪h₀ + r₂, y₀ + r₁⟫ ≤ (μ + 20 * R ^ 3 * ε) * ‖y₀ + r₁‖ ^ 2 ∧ a ≤ 2 * R * ‖y₀ + r₁‖ := by
  set Y := ‖y₀ + r₁‖ with hY
  have hY0 : 0 ≤ Y := norm_nonneg _
  have h7 : ‖y₀‖ ≤ Y + ε * a := by
    have : y₀ = (y₀ + r₁) - r₁ := by abel
    calc ‖y₀‖ = ‖(y₀ + r₁) - r₁‖ := by rw [← this]
      _ ≤ Y + ‖r₁‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  have h8 : a ≤ 2 * R * Y := by
    have : R * ‖y₀‖ ≤ R * (Y + ε * a) := by gcongr
    nlinarith
  refine ⟨?_, h8⟩
  have hR0 : 0 ≤ R := by linarith
  have h9 : ⟪h₀ + r₂, y₀ + r₁⟫ ≤ μ * ‖y₀‖ ^ 2 + (2 * R * ε + ε ^ 2) * a ^ 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    have e1 : ⟪h₀, r₁⟫ ≤ (R * a) * (ε * a) := (real_inner_le_norm _ _).trans (by gcongr)
    have e2 : ⟪r₂, y₀⟫ ≤ (ε * a) * (R * a) := (real_inner_le_norm _ _).trans (by gcongr)
    have e3 : ⟪r₂, r₁⟫ ≤ (ε * a) * (ε * a) := (real_inner_le_norm _ _).trans (by gcongr)
    nlinarith
  have h10 : ‖y₀‖ ^ 2 ≤ Y ^ 2 + 6 * R * ε * Y ^ 2 := by
    have e1 : ε * a ≤ 2 * R * ε * Y := by nlinarith
    have e2 : ‖y₀‖ ≤ Y * (1 + 2 * R * ε) := by linarith
    have e3 : ‖y₀‖ ^ 2 ≤ (Y * (1 + 2 * R * ε)) ^ 2 := by gcongr
    have e4 : (1 + 2 * R * ε) ^ 2 ≤ 1 + 6 * R * ε := by
      have : 0 ≤ 2 * R * ε := by positivity
      nlinarith
    calc _ ≤ _ := e3
      _ = Y ^ 2 * (1 + 2 * R * ε) ^ 2 := by ring
      _ ≤ Y ^ 2 * (1 + 6 * R * ε) := by gcongr
      _ = _ := by ring
  have h11 : a ^ 2 ≤ 4 * R ^ 2 * Y ^ 2 := by
    calc a ^ 2 ≤ (2 * R * Y) ^ 2 := by gcongr
      _ = _ := by ring
  have h12 : 2 * R * ε + ε ^ 2 ≤ 3 * R * ε := by
    have : ε ≤ R := by nlinarith
    nlinarith
  calc _ ≤ _ := h9
    _ ≤ μ * (Y ^ 2 + 6 * R * ε * Y ^ 2) + 3 * R * ε * (4 * R ^ 2 * Y ^ 2) := by gcongr
    _ = (μ + μ * (6 * R * ε) + 12 * R ^ 3 * ε) * Y ^ 2 := by ring
    _ ≤ (μ + 20 * R ^ 3 * ε) * Y ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg Y)
      have e1 : μ * (6 * R * ε) ≤ 1 * (6 * R * ε) := by gcongr
      have e2 : R * ε ≤ R ^ 3 * ε := by
        gcongr
        calc R = R ^ 1 := (pow_one R).symm
          _ ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
      nlinarith [mul_nonneg hR0 hε]

/-- A pair of numbers as a vector of the Euclidean plane. -/
noncomputable def vec (v : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v

theorem norm_vec_sq (v : Fin 2 → ℝ) : ‖vec v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

theorem inner_vec (v w : Fin 2 → ℝ) : ⟪vec v, vec w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp only [vec, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

theorem vec_add (v w : Fin 2 → ℝ) : vec (v + w) = vec v + vec w := rfl

theorem norm_vec_le {v : Fin 2 → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |v i| ≤ C) : ‖vec v‖ ≤ 2 * C := by
  have h1 : ∀ i, v i ^ 2 ≤ C ^ 2 := fun i => sq_le_sq.2 (by rw [abs_of_nonneg hC]; exact h i)
  have h2 := norm_vec_sq v
  nlinarith [h1 0, h1 1, norm_nonneg (vec v)]

theorem abs_le_norm_vec (v : Fin 2 → ℝ) (i : Fin 2) : |v i| ≤ ‖vec v‖ := PiLp.norm_apply_le (vec v) i

/-- Stability of `FormLe` and `FlowGe` under small changes of the matrices. -/
theorem FormLe.perturb {d d' : Fin 2 → Shifts} {f f' : Fin 2 → TF τ} {ξ ξ' : Fin 2 → Jet τ}
    {μ R ε : ℝ} (h : FormLe d f ξ μ) (hF : FlowGe d ξ R) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hR : 4 ≤ R)
    (hε : 0 ≤ ε) (hs : 8 * R * ε ≤ 1)
    (b1 : ∀ i j t x, |ev (d0 (grad d ξ i j)) t x| ≤ R / 8)
    (b2 : ∀ i j t x, |ev (dir (d j) (force f ξ i)) t x| ≤ R / 8)
    (e1 : ∀ i j t x, |ev (d0 (grad d' ξ' i j)) t x - ev (d0 (grad d ξ i j)) t x| ≤ ε)
    (e2 : ∀ i j t x, |ev (dir (d' j) (force f' ξ' i)) t x - ev (dir (d j) (force f ξ i)) t x| ≤ ε) :
    FormLe d' f' ξ' (μ + 80 * R ^ 3 * ε) ∧ FlowGe d' ξ' (2 * R) := by
  have key : ∀ t x (v : Fin 2 → ℝ),
      ⟪vec (forceVec d' f' ξ' t x v), vec (flowVec d' ξ' t x v)⟫ ≤
        (μ + 20 * R ^ 3 * (4 * ε)) * ‖vec (flowVec d' ξ' t x v)‖ ^ 2 ∧
      ‖vec v‖ ≤ 2 * R * ‖vec (flowVec d' ξ' t x v)‖ := by
    intro t x v
    set r₁ : Fin 2 → ℝ := fun k => flowVec d' ξ' t x v k - flowVec d ξ t x v k with hr₁
    set r₂ : Fin 2 → ℝ := fun k => forceVec d' f' ξ' t x v k - forceVec d f ξ t x v k with hr₂
    have s1 : flowVec d' ξ' t x v = flowVec d ξ t x v + r₁ := by
      funext k; simp only [hr₁, Pi.add_apply]; ring
    have s2 : forceVec d' f' ξ' t x v = forceVec d f ξ t x v + r₂ := by
      funext k; simp only [hr₂, Pi.add_apply]; ring
    have hv := abs_le_norm_vec v
    have h0 : 0 ≤ ‖vec v‖ := norm_nonneg _
    have two : ∀ {a b C : ℝ}, 0 ≤ C → |a| ≤ C → |b| ≤ C → |a * v 0 + b * v 1| ≤ 2 * C * ‖vec v‖ := by
      intro a b C hC ha hb
      calc _ ≤ |a * v 0| + |b * v 1| := abs_add_le _ _
        _ = |a| * |v 0| + |b| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ C * ‖vec v‖ + C * ‖vec v‖ := by gcongr; exacts [hv 0, hv 1]
        _ = _ := by ring
    rw [s1, s2, vec_add, vec_add]
    refine form_perturb h0 hμ hμ1 (by linarith) (by positivity) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [inner_vec, norm_vec_sq]; exact h t x v
    · have h1 := hF t x v
      rw [← norm_vec_sq, ← norm_vec_sq, ← mul_pow] at h1
      exact le_of_sq_le_sq h1 (by positivity)
    · refine (norm_vec_le (C := 2 * (R / 8) * ‖vec v‖) (by positivity) fun k =>
        two (by positivity) (b2 k 0 t x) (b2 k 1 t x)).trans ?_
      nlinarith
    · refine (norm_vec_le (C := ‖vec v‖ + 2 * (R / 8) * ‖vec v‖) (by positivity) fun k => ?_).trans ?_
      · exact (abs_add_le _ _).trans (add_le_add (hv k) (two (by positivity) (b1 k 0 t x) (b1 k 1 t x)))
      · nlinarith
    · refine (norm_vec_le (C := 2 * ε * ‖vec v‖) (by positivity) fun k => ?_).trans (by linarith)
      have : r₁ k = (ev (d0 (grad d' ξ' k 0)) t x - ev (d0 (grad d ξ k 0)) t x) * v 0 +
          (ev (d0 (grad d' ξ' k 1)) t x - ev (d0 (grad d ξ k 1)) t x) * v 1 := by
        simp only [hr₁, flowVec]; ring
      rw [this]
      exact two hε (e1 k 0 t x) (e1 k 1 t x)
    · refine (norm_vec_le (C := 2 * ε * ‖vec v‖) (by positivity) fun k => ?_).trans (by linarith)
      have : r₂ k = (ev (dir (d' 0) (force f' ξ' k)) t x - ev (dir (d 0) (force f ξ k)) t x) * v 0 +
          (ev (dir (d' 1) (force f' ξ' k)) t x - ev (dir (d 1) (force f ξ k)) t x) * v 1 := by
        simp only [hr₂, forceVec]; ring
      rw [this]
      exact two hε (e2 k 0 t x) (e2 k 1 t x)
  refine ⟨fun t x v => ?_, fun t x v => ?_⟩
  · have h1 := (key t x v).1
    rw [inner_vec, norm_vec_sq] at h1
    exact h1.trans (le_of_eq (by ring))
  · have h1 := (key t x v).2
    rw [← norm_vec_sq, ← norm_vec_sq, ← mul_pow]
    gcongr

/-- The algebra behind `form_main`: the wave changes the form by `p q (n·v)²`. -/
theorem form_main_alg {n0 n1 M00 M01 M10 M11 G00 G01 G10 G11 c q e0 e1 v0 v1 p : ℝ}
    (hsym : G10 + (M01 * G00 + M11 * G10) = G01 + (M00 * G01 + M10 * G11))
    (hE0 : e0 + (M00 * e0 + M10 * e1) + (G00 * (c * (-n1 + (-n1 * M00 + n0 * M01))) +
      G10 * (c * (n0 + (-n1 * M10 + n0 * M11)))) + n0 * q = 0)
    (hE1 : e1 + (M01 * e0 + M11 * e1) + (G01 * (c * (-n1 + (-n1 * M00 + n0 * M01))) +
      G11 * (c * (n0 + (-n1 * M10 + n0 * M11)))) + n1 * q = 0) :
    (G00 * v0 + G01 * v1 - (n0 * v0 + n1 * v1) * p * e0) *
        (v0 + (M00 * v0 + M01 * v1) + (n0 * v0 + n1 * v1) * p *
          (c * (-n1 + (-n1 * M00 + n0 * M01)))) +
      (G10 * v0 + G11 * v1 - (n0 * v0 + n1 * v1) * p * e1) *
        (v1 + (M10 * v0 + M11 * v1) + (n0 * v0 + n1 * v1) * p *
          (c * (n0 + (-n1 * M10 + n0 * M11)))) =
    ((G00 * (v0 + (n0 * v0 + n1 * v1) * p * c * -n1) + G01 * (v1 + (n0 * v0 + n1 * v1) * p * c * n0)) *
        (v0 + (M00 * v0 + M01 * v1) + (n0 * v0 + n1 * v1) * p *
          (c * (-n1 + (-n1 * M00 + n0 * M01)))) +
      (G10 * (v0 + (n0 * v0 + n1 * v1) * p * c * -n1) + G11 * (v1 + (n0 * v0 + n1 * v1) * p * c * n0)) *
        (v1 + (M10 * v0 + M11 * v1) + (n0 * v0 + n1 * v1) * p *
          (c * (n0 + (-n1 * M10 + n0 * M11))))) + p * (q * (n0 * v0 + n1 * v1) ^ 2) := by
  linear_combination (-(n0 * v0 + n1 * v1) * p * (v0 + (n0 * v0 + n1 * v1) * p * c * -n1)) * hE0 -
    (n0 * v0 + n1 * v1) * p * (v1 + (n0 * v0 + n1 * v1) * p * c * n0) * hE1 +
    (n0 * v0 + n1 * v1) * p * c * ((v0 + (n0 * v0 + n1 * v1) * p * c * -n1) * n0 +
      (v1 + (n0 * v0 + n1 * v1) * p * c * n0) * n1) * hsym

theorem normal_sq_le (T0 T1 y0 y1 : ℝ) :
    (T1 * y0 - T0 * y1) ^ 2 ≤ (T0 ^ 2 + T1 ^ 2) * (y0 ^ 2 + y1 ^ 2) := by
  have h1 := sq_nonneg (T0 * y0 + T1 * y1)
  have h2 : (T0 ^ 2 + T1 ^ 2) * (y0 ^ 2 + y1 ^ 2) = (T1 * y0 - T0 * y1) ^ 2 + (T0 * y0 + T1 * y1) ^ 2 := by
    ring
  linarith

/-- The sign of the term `p q z` with `0 ≤ z ≤ T Y`, `q T ≤ ν`, `|q| T ≤ B` and `-b ≤ p ≤ 1`. -/
theorem wave_term_le {p q z T Y ν b B : ℝ} (hz : 0 ≤ z) (hY : 0 ≤ Y) (hzT : z ≤ T * Y) (hν : 0 ≤ ν)
    (hb : 0 ≤ b) (hB0 : 0 ≤ B) (hQ : q * T ≤ ν) (hB : |q| * T ≤ B) (hp : -b ≤ p) (hp1 : p ≤ 1) :
    p * (q * z) ≤ (ν + b * B) * Y := by
  have e0 : 0 ≤ b * B * Y := by positivity
  have e4 : 0 ≤ ν * Y := by positivity
  rcases le_total 0 q with hq | hq
  · have e1 : q * z ≤ ν * Y := by
      calc q * z ≤ q * (T * Y) := by gcongr
        _ = q * T * Y := by ring
        _ ≤ _ := by gcongr
    have e2 : p * (q * z) ≤ 1 * (q * z) := by gcongr
    linarith
  · have hq' : 0 ≤ -q := by linarith
    have e1 : -q * z ≤ B * Y := by
      rw [abs_of_nonpos hq] at hB
      calc -q * z ≤ -q * (T * Y) := by gcongr
        _ = -q * T * Y := by ring
        _ ≤ _ := by gcongr
    have e2 : -p * (-q * z) ≤ b * (-q * z) := by
      have : 0 ≤ -q * z := mul_nonneg hq' hz
      gcongr; linarith
    have e3 : b * (-q * z) ≤ b * (B * Y) := by gcongr
    linarith

namespace WaveData.Good

variable {W : WaveData τ} {hτ : 0 < τ} (h : W.Good hτ)
include h

/-- The form at the new state, up to terms of size `1/N`: matrices of the main part. -/
theorem form_main {μ ν b B : ℝ} (hf : FormLe lab W.f W.ξ μ) (hν : 0 ≤ ν) (hb : 0 ≤ b)
    (hp : ∀ x, -b ≤ W.p₂ x) (hp1 : ∀ x, |W.p₂ x| ≤ 1)
    (hQ : ∀ t x, ev W.q t x * ((W.pn 0 + ev (d0 (W.t 0)) t x) ^ 2 +
      (W.pn 1 + ev (d0 (W.t 1)) t x) ^ 2) ≤ ν)
    (hB : ∀ t x, |ev W.q t x| * ((W.pn 0 + ev (d0 (W.t 0)) t x) ^ 2 +
      (W.pn 1 + ev (d0 (W.t 1)) t x) ^ 2) ≤ B)
    (t : Time τ) (x : Lab) (v : Fin 2 → ℝ) {y g : Fin 2 → ℝ}
    (hy : ∀ k, y k = flowVec lab W.ξ t x v k +
      (W.n 0 * v 0 + W.n 1 * v 1) * W.p₂ x * ev (d0 (W.V k)) t x)
    (hg : ∀ k, g k = forceVec lab W.f W.ξ t x v k -
      (W.n 0 * v 0 + W.n 1 * v 1) * W.p₂ x * ev (W.e k) t x) :
    g 0 * y 0 + g 1 * y 1 ≤ (μ + ν + b * B) * (y 0 ^ 2 + y 1 ^ 2) := by
  set s := (W.n 0 * v 0 + W.n 1 * v 1) * W.p₂ x with hs
  set T0 := W.pn 0 + ev (d0 (W.t 0)) t x with hT0
  set T1 := W.pn 1 + ev (d0 (W.t 1)) t x with hT1
  have hV0 : ev (d0 (W.V 0)) t x = ev (d0 W.c) t x * T0 := by
    simp only [V, d0_add, d0_smul, d0_jmul, ev_add, ev_smul, ev_mul, hT0]; ring
  have hV1 : ev (d0 (W.V 1)) t x = ev (d0 W.c) t x * T1 := by
    simp only [V, d0_add, d0_smul, d0_jmul, ev_add, ev_smul, ev_mul, hT1]; ring
  have t0 : ev (d0 (W.t 0)) t x = -W.n 1 * ev (d0 (grad lab W.ξ 0 0)) t x +
      W.n 0 * ev (d0 (grad lab W.ξ 0 1)) t x := by
    simp only [WaveData.t, pn, d0_add, d0_smul, ev_add, ev_smul, reduceIte, one_ne_zero]
  have t1 : ev (d0 (W.t 1)) t x = -W.n 1 * ev (d0 (grad lab W.ξ 1 0)) t x +
      W.n 0 * ev (d0 (grad lab W.ξ 1 1)) t x := by
    simp only [WaveData.t, pn, d0_add, d0_smul, ev_add, ev_smul, reduceIte, one_ne_zero]
  have hdet := congrArg (fun a => ev a t x) h.jac
  simp only [jacE, ev_add, ev_sub, ev_mul, ev_zero] at hdet
  have hsym := congrArg (fun a => ev a t x) h.symm_GF
  simp only [ev_add, ev_mul] at hsym
  have hE0 := congrArg (fun a => ev a t x) (h.E_add_q 0)
  have hE1 := congrArg (fun a => ev a t x) (h.E_add_q 1)
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1' : W.pn 1 = W.n 0 := rfl
  rw [hp0, t0] at hT0
  rw [hp1', t1] at hT1
  simp only [E, ev_add, ev_smul, ev_mul, ev_zero, hV0, hV1, hT0, hT1] at hE0 hE1
  have hform := hf t x fun i => v i + s * ev (d0 W.c) t x * W.pn i
  have y0 : flowVec lab W.ξ t x (fun i => v i + s * ev (d0 W.c) t x * W.pn i) 0 = y 0 := by
    rw [hy, hV0, hT0]; simp only [flowVec, hp0, hp1']; ring
  have y1 : flowVec lab W.ξ t x (fun i => v i + s * ev (d0 W.c) t x * W.pn i) 1 = y 1 := by
    rw [hy, hV1, hT1]; simp only [flowVec, hp0, hp1']; ring
  rw [y0, y1] at hform
  have hnv : W.n 0 * v 0 + W.n 1 * v 1 = T1 * y 0 - T0 * y 1 := by
    rw [hy, hy, hV0, hV1, hT0, hT1]
    simp only [flowVec]
    linear_combination (-(W.n 0 * v 0 + W.n 1 * v 1)) * hdet
  have hmain : g 0 * y 0 + g 1 * y 1 =
      (forceVec lab W.f W.ξ t x (fun i => v i + s * ev (d0 W.c) t x * W.pn i) 0 * y 0 +
        forceVec lab W.f W.ξ t x (fun i => v i + s * ev (d0 W.c) t x * W.pn i) 1 * y 1) +
      W.p₂ x * (ev W.q t x * (W.n 0 * v 0 + W.n 1 * v 1) ^ 2) := by
    rw [hg, hg, hy, hy, hV0, hV1, hT0, hT1, hs]
    exact form_main_alg hsym hE0 hE1
  have hCS : (W.n 0 * v 0 + W.n 1 * v 1) ^ 2 ≤ (T0 ^ 2 + T1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
    rw [hnv]; exact normal_sq_le _ _ _ _
  have hlast := wave_term_le (sq_nonneg (W.n 0 * v 0 + W.n 1 * v 1)) (by positivity) hCS hν hb
    (le_trans (by positivity) (hB t x)) (hQ t x) (hB t x) (hp x) (abs_le.1 (hp1 x)).2
  rw [hmain, add_mul, add_mul]
  linarith

/-- The main part of the new flow gradient is bounded from below. -/
theorem flow_main {R C : ℝ} (hF : FlowGe lab W.ξ R) (hR : 0 ≤ R) (hC : ∀ t x, |ev (d0 W.c) t x| ≤ C)
    (hp1 : ∀ x, |W.p₂ x| ≤ 1) (t : Time τ) (x : Lab) (v : Fin 2 → ℝ) {y : Fin 2 → ℝ}
    (hy : ∀ k, y k = flowVec lab W.ξ t x v k +
      (W.n 0 * v 0 + W.n 1 * v 1) * W.p₂ x * ev (d0 (W.V k)) t x) :
    ‖vec v‖ ≤ (1 + C) * R * ‖vec y‖ := by
  set r := W.p₂ x * ev (d0 W.c) t x with hr
  set v₁ : Fin 2 → ℝ := fun i => v i + (W.n 0 * v 0 + W.n 1 * v 1) * r * W.pn i with hv₁
  have hu := h.unit
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1' : W.pn 1 = W.n 0 := rfl
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC t x)
  have hrC : |r| ≤ C := by
    rw [hr, abs_mul]
    calc _ ≤ 1 * C := by gcongr; exacts [hp1 x, hC t x]
      _ = C := one_mul C
  have e1 : vec v₁ = vec v + vec (fun i => (W.n 0 * v 0 + W.n 1 * v 1) * r * W.pn i) := rfl
  have e2 : flowVec lab W.ξ t x v₁ = y := by
    funext k
    rw [hy]
    simp only [flowVec, hv₁, V, WaveData.t, d0_add, d0_smul, d0_jmul, ev_add, ev_smul, ev_mul, hr]
    ring
  have hns : W.n 0 * v₁ 0 + W.n 1 * v₁ 1 = W.n 0 * v 0 + W.n 1 * v 1 := by
    simp only [hv₁, hp0, hp1']; ring
  have e3 : ‖vec (fun i => (W.n 0 * v 0 + W.n 1 * v 1) * r * W.pn i)‖ ≤ C * ‖vec v₁‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_vec_sq, mul_pow C, norm_vec_sq, ← hns]
    have e4 : (W.n 0 * v₁ 0 + W.n 1 * v₁ 1) ^ 2 ≤ v₁ 0 ^ 2 + v₁ 1 ^ 2 := by
      have := normal_sq_le (-W.n 1) (W.n 0) (v₁ 0) (v₁ 1)
      have e5 : (-W.n 1) ^ 2 + W.n 0 ^ 2 = 1 := by linarith
      rw [e5, one_mul] at this
      calc _ = (W.n 0 * v₁ 0 - -W.n 1 * v₁ 1) ^ 2 := by ring
        _ ≤ _ := this
    have e6 : r ^ 2 ≤ C ^ 2 := sq_le_sq.2 (by rw [abs_of_nonneg hC0]; exact hrC)
    calc _ = r ^ 2 * (W.n 0 * v₁ 0 + W.n 1 * v₁ 1) ^ 2 * (W.n 0 ^ 2 + W.n 1 ^ 2) := by
          rw [hp0, hp1']; ring
      _ = r ^ 2 * (W.n 0 * v₁ 0 + W.n 1 * v₁ 1) ^ 2 := by rw [hu, mul_one]
      _ ≤ _ := by gcongr
  have e7 : ‖vec v₁‖ ≤ R * ‖vec y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_vec_sq, norm_vec_sq, ← e2]
    exact hF t x v₁
  have e8 : ‖vec v‖ ≤ ‖vec v₁‖ + C * ‖vec v₁‖ := by
    have : vec v = vec v₁ - vec (fun i => (W.n 0 * v 0 + W.n 1 * v 1) * r * W.pn i) := by
      rw [e1, add_sub_cancel_right]
    calc ‖vec v‖ = ‖vec v₁ - vec (fun i => (W.n 0 * v 0 + W.n 1 * v 1) * r * W.pn i)‖ := by rw [← this]
      _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
  calc _ ≤ _ := e8
    _ = (1 + C) * ‖vec v₁‖ := by ring
    _ ≤ (1 + C) * (R * ‖vec y‖) := by gcongr
    _ = _ := by ring

end WaveData.Good

/-- A flow gradient of determinant one with bounded entries is bounded from below. -/
theorem flowGe_of_jac {d : Fin 2 → Shifts} {ξ : Fin 2 → Jet τ} (hj : jacE d ξ = 0) {R : ℝ}
    (hR : 1 ≤ R) (hb : ∀ i j t x, |ev (d0 (grad d ξ i j)) t x| ≤ R) : FlowGe d ξ (4 * R) := by
  intro t x v
  have hdet := congrArg (fun a => ev a t x) hj
  simp only [jacE, ev_add, ev_sub, ev_mul, ev_zero] at hdet
  set y0 := flowVec d ξ t x v 0 with hy0
  set y1 := flowVec d ξ t x v 1 with hy1
  set M00 := ev (d0 (grad d ξ 0 0)) t x with h00
  set M01 := ev (d0 (grad d ξ 0 1)) t x with h01
  set M10 := ev (d0 (grad d ξ 1 0)) t x with h10
  set M11 := ev (d0 (grad d ξ 1 1)) t x with h11
  have e0 : v 0 = (1 + M11) * y0 - M01 * y1 := by
    simp only [hy0, hy1, flowVec, ← h00, ← h01, ← h10, ← h11]
    linear_combination (-(v 0)) * hdet
  have e1 : v 1 = (1 + M00) * y1 - M10 * y0 := by
    simp only [hy0, hy1, flowVec, ← h00, ← h01, ← h10, ← h11]
    linear_combination (-(v 1)) * hdet
  have key : ∀ {a b : ℝ}, |a| ≤ 2 * R → |b| ≤ R → ∀ y z : ℝ,
      (a * y - b * z) ^ 2 ≤ 8 * R ^ 2 * (y ^ 2 + z ^ 2) := by
    intro a b ha hb y z
    have h1 : a ^ 2 ≤ (2 * R) ^ 2 := sq_le_sq.2 (by rw [abs_of_nonneg (by linarith : 0 ≤ 2 * R)]; exact ha)
    have h2 : b ^ 2 ≤ R ^ 2 := sq_le_sq.2 (by rw [abs_of_nonneg (by linarith : 0 ≤ R)]; exact hb)
    have h3 : (a * y - b * z) ^ 2 ≤ (b ^ 2 + a ^ 2) * (y ^ 2 + z ^ 2) := normal_sq_le _ _ _ _
    calc _ ≤ _ := h3
      _ ≤ (R ^ 2 + (2 * R) ^ 2) * (y ^ 2 + z ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg R, sq_nonneg y, sq_nonneg z, mul_nonneg (sq_nonneg R) (add_nonneg (sq_nonneg y) (sq_nonneg z))]
  have one_add : ∀ {M : ℝ}, |M| ≤ R → |1 + M| ≤ 2 * R := fun hM =>
    (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have k0 := key (one_add (hb 1 1 t x)) (hb 0 1 t x) y0 y1
  have k1 := key (one_add (hb 0 0 t x)) (hb 1 0 t x) y1 y0
  rw [← e0] at k0
  rw [← e1] at k1
  linarith

end TruthMines.BoussinesqPlaneBlowup
