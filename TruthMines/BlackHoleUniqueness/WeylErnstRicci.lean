module

public import TruthMines.BlackHoleUniqueness.WeylErnstVacuum

/-!
# Stage 1: General Stationary Axisymmetric Weyl–Papapetrou 4D Ricci Reduction

Proves (`ricci4_weylPapapetrou_eq_zero`) that for any smooth `(r, y)`-dependent triple `(f, w, M)`
with `r ≠ 0`, `|y| < 1`, `f ≠ 0`, and `M ≠ 0`, all 16 components of the 4D Ricci curvature tensor
`ricci4 (weylPapapetrouMetric4 f w M)` vanish whenever the 5 scalar Ernst, twist, and quadrature
PDEs (`wpErnstW`, `wpQuad12`, `wpQuadDiff`, `wpQuadSum`, `wpErnstF`) hold.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. `pderiv4` quotient/chain helpers and `(r, y)` lift rules -/

lemma differentiableAt_fun_div4 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (hne : f₂ x ≠ 0) :
    DifferentiableAt ℝ (fun z => f₁ z / f₂ z) x := by
  have hinv : DifferentiableAt ℝ (fun z => (f₂ z)⁻¹) x :=
    (differentiableAt_inv hne).comp x h₂
  simpa only [div_eq_mul_inv] using h₁.fun_mul hinv

lemma hasDerivAt_line_pderiv4 {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => f (x + t • basisVec4 μ)) (pderiv4 μ f x) 0 := by
  have h0 : x + (0 : ℝ) • basisVec4 μ = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • basisVec4 μ) := by
    rw [h0]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x μ 0)

lemma pderiv4_inv {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) (μ : Fin 4) :
    pderiv4 μ (fun z => (f z)⁻¹) x = -pderiv4 μ f x / (f x) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun z => (f z)⁻¹) x := (differentiableAt_inv hne).comp x hf
  have hev : (fun z => f z * (f z)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hf.continuousAt.eventually_ne hne] with z hz
    exact mul_inv_cancel₀ hz
  have h0 : pderiv4 μ (fun z => f z * (f z)⁻¹) x = 0 := by
    rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_const]
  rw [pderiv4_mul hf hinv μ] at h0
  apply mul_right_cancel₀ hne
  have h1 : pderiv4 μ (fun z => (f z)⁻¹) x * f x = -pderiv4 μ f x * (f x)⁻¹ := by linarith
  rw [h1]
  field_simp [hne]

lemma pderiv4_div {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x)
    (hne : f₂ x ≠ 0) (μ : Fin 4) :
    pderiv4 μ (fun z => f₁ z / f₂ z) x =
      (pderiv4 μ f₁ x * f₂ x - f₁ x * pderiv4 μ f₂ x) / (f₂ x) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun z => (f₂ z)⁻¹) x := (differentiableAt_inv hne).comp x h₂
  have heq : (fun z => f₁ z / f₂ z) = fun z => f₁ z * (f₂ z)⁻¹ := by ext z; exact div_eq_mul_inv _ _
  rw [heq, pderiv4_mul h₁ hinv μ, pderiv4_inv h₂ hne μ]
  field_simp [hne]
  ring

lemma pderiv4_sq {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    pderiv4 μ (fun z => (f z) ^ 2) x = 2 * f x * pderiv4 μ f x := by
  have heq : (fun z => (f z) ^ 2) = fun z => f z * f z := by ext z; ring
  rw [heq, pderiv4_mul hf hf μ]; ring

lemma pderiv4_exp {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    pderiv4 μ (fun z => Real.exp (f z)) x = Real.exp (f x) * pderiv4 μ f x := by
  have hdf_exp : DifferentiableAt ℝ (fun z => Real.exp (f z)) x :=
    (Real.differentiable_exp.differentiableAt (x := f x)).comp x hf
  apply pderiv4_eq_of_hasDerivAt hdf_exp
  have hd := hasDerivAt_line_pderiv4 hf μ
  have h0 : f (x + (0 : ℝ) • basisVec4 μ) = f x := by simp
  have hexp := (Real.hasDerivAt_exp (f (x + (0 : ℝ) • basisVec4 μ))).comp (0 : ℝ) hd
  rw [h0] at hexp
  simpa [Function.comp_def] using hexp

/-- Lift a function `F(r, y)` of the radial and polar coordinates to `Vec4` via `z ↦ F (z 1) (z 2)`. -/
def liftRY4 (F : ℝ → ℝ → ℝ) (z : Vec4) : ℝ :=
  F (z 1) (z 2)

lemma indep_zero_of_ry {g : Vec4 → ℝ}
    (h : ∀ z₁ z₂ : Vec4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → g z₁ = g z₂)
    (x : Vec4) (t : ℝ) : g (x + t • basisVec4 0) = g x :=
  h _ _ (by simp [basisVec4_apply]) (by simp [basisVec4_apply])

lemma indep_three_of_ry {g : Vec4 → ℝ}
    (h : ∀ z₁ z₂ : Vec4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → g z₁ = g z₂)
    (x : Vec4) (t : ℝ) : g (x + t • basisVec4 3) = g x :=
  h _ _ (by simp [basisVec4_apply]) (by simp [basisVec4_apply])

lemma pderiv4_indep_ry {g : Vec4 → ℝ}
    (h : ∀ z₁ z₂ : Vec4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → g z₁ = g z₂)
    (μ : Fin 4) (z₁ z₂ : Vec4) (h1 : z₁ 1 = z₂ 1) (h2 : z₁ 2 = z₂ 2) :
    pderiv4 μ g z₁ = pderiv4 μ g z₂ := by
  let τ : Vec4 → Vec4 := fun w => w + (z₂ - z₁)
  have hτ_fderiv : HasFDerivAt τ (ContinuousLinearMap.id ℝ Vec4) z₁ :=
    (hasFDerivAt_id (𝕜 := ℝ) z₁).add_const (z₂ - z₁)
  have hge : g ∘ τ = g := by
    ext w; dsimp [Function.comp, τ]; exact h _ _ (by simp [h1]) (by simp [h2])
  unfold pderiv4
  by_cases hd : DifferentiableAt ℝ g z₂
  · have hz₂_eq : τ z₁ = z₂ := by dsimp [τ]; abel
    have hdτ : DifferentiableAt ℝ g (τ z₁) := by rwa [hz₂_eq]
    have hd_comp := hdτ.hasFDerivAt.comp z₁ hτ_fderiv
    rw [hge, hz₂_eq] at hd_comp
    rw [hd_comp.fderiv]; rfl
  · have hnd1 : ¬ DifferentiableAt ℝ g z₁ := by
      intro hd1
      apply hd
      let τ' : Vec4 → Vec4 := fun w => w + (z₁ - z₂)
      have hτ'_eq : τ' z₂ = z₁ := by dsimp [τ']; abel
      have hge' : g ∘ τ' = g := by
        ext w; dsimp [Function.comp, τ']; exact h _ _ (by simp [h1]) (by simp [h2])
      have hdτ' : DifferentiableAt ℝ g (τ' z₂) := by rwa [hτ'_eq]
      have hd_comp : DifferentiableAt ℝ (g ∘ τ') z₂ :=
        hdτ'.comp z₂ ((differentiableAt_id (𝕜 := ℝ)).add_const _)
      rwa [hge'] at hd_comp
    rw [fderiv_zero_of_not_differentiableAt hnd1, fderiv_zero_of_not_differentiableAt hd]

/-! ### 2. Stage 1: General Weyl–Papapetrou 4D metric, Christoffel symbols, and Ricci reduction -/

/-- General stationary axisymmetric 4D Weyl–Papapetrou metric in coordinates `z = (t, r, y, φ)`
built from `Vec4 → ℝ` scalar fields `f, w, M` depending only on `(z 1, z 2)`. -/
def weylPapapetrouMetric4 (f w M : Vec4 → ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := z 1
  let y := z 2
  !![-f z,         0,                      0,                            f z * w z;
     0,            M z / (f z * r ^ 2),    0,                            0;
     0,            0,                      M z / (f z * (1 - y ^ 2)),    0;
     f z * w z,    0,                      0,
       -f z * (w z) ^ 2 + r ^ 2 * (1 - y ^ 2) / f z]

/-- Explicit `4 × 4` inverse matrix of `weylPapapetrouMetric4 f w M z`. -/
def weylPapapetrouInv4 (f w M : Vec4 → ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := z 1
  let y := z 2
  let ρ2 := r ^ 2 * (1 - y ^ 2)
  !![-1 / f z + f z * (w z) ^ 2 / ρ2, 0,                        0,                        f z * w z / ρ2;
     0,                                f z * r ^ 2 / M z,        0,                        0;
     0,                                0,                        f z * (1 - y ^ 2) / M z,  0;
     f z * w z / ρ2,                   0,                        0,                        f z / ρ2]

lemma isSymm_weylPapapetrouMetric4 (f w M : Vec4 → ℝ) (z : Vec4) :
    (weylPapapetrouMetric4 f w M z).IsSymm := by
  ext i j; revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [weylPapapetrouMetric4]

lemma det_weylPapapetrouMetric4 {f w M : Vec4 → ℝ} {z : Vec4}
    (hr : z 1 ≠ 0) (hy : 1 - (z 2) ^ 2 ≠ 0) (hf : f z ≠ 0) :
    (weylPapapetrouMetric4 f w M z).det = -(M z) ^ 2 / (f z) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [weylPapapetrouMetric4, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
  field_simp [hr, hy, hf]
  ring

lemma inv_weylPapapetrouMetric4 {f w M : Vec4 → ℝ} {z : Vec4}
    (hr : z 1 ≠ 0) (hy : 1 - (z 2) ^ 2 ≠ 0) (hf : f z ≠ 0) (hM : M z ≠ 0) :
    (weylPapapetrouMetric4 f w M z)⁻¹ = weylPapapetrouInv4 f w M z := by
  apply Matrix.inv_eq_right_inv
  ext i j; revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [weylPapapetrouMetric4, weylPapapetrouInv4, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
    (field_simp [hr, hy, hf, hM]; try ring)

/-- Closed-form Christoffel symbol table `Γ^σ_{μν}` of `weylPapapetrouMetric4 f w M`. -/
def wpChristoffelVal (r y fv fr fy wv wr wy Mv Mr My : ℝ) (σ μ ν : Fin 4) : ℝ :=
  let ρ2 := r ^ 2 * (1 - y ^ 2)
  match σ, μ, ν with
  | 0, 0, 1 | 0, 1, 0 => fr / (2 * fv) + fv ^ 2 * wv * wr / (2 * ρ2)
  | 0, 0, 2 | 0, 2, 0 => fy / (2 * fv) + fv ^ 2 * wv * wy / (2 * ρ2)
  | 0, 1, 3 | 0, 3, 1 => -wv * fr / fv + (wv / r - wr / 2) - fv ^ 2 * wv ^ 2 * wr / (2 * ρ2)
  | 0, 2, 3 | 0, 3, 2 =>
      -wv * fy / fv - (y * wv / (1 - y ^ 2) + wy / 2) - fv ^ 2 * wv ^ 2 * wy / (2 * ρ2)
  | 1, 0, 0 => r ^ 2 * fv * fr / (2 * Mv)
  | 1, 0, 3 | 1, 3, 0 => -r ^ 2 * fv * (fr * wv + fv * wr) / (2 * Mv)
  | 1, 1, 1 => (Mr / Mv - fr / fv) / 2 - 1 / r
  | 1, 1, 2 | 1, 2, 1 => (My / Mv - fy / fv) / 2
  | 1, 2, 2 => -r ^ 2 * (Mr / Mv - fr / fv) / (2 * (1 - y ^ 2))
  | 1, 3, 3 =>
      r ^ 2 * (fv * wv ^ 2 * fr + 2 * fv ^ 2 * wv * wr) / (2 * Mv) +
        r ^ 3 * (1 - y ^ 2) * (r * fr - 2 * fv) / (2 * Mv * fv)
  | 2, 0, 0 => (1 - y ^ 2) * fv * fy / (2 * Mv)
  | 2, 0, 3 | 2, 3, 0 => -(1 - y ^ 2) * fv * (fy * wv + fv * wy) / (2 * Mv)
  | 2, 1, 1 => -(1 - y ^ 2) * (My / Mv - fy / fv) / (2 * r ^ 2)
  | 2, 1, 2 | 2, 2, 1 => (Mr / Mv - fr / fv) / 2
  | 2, 2, 2 => (My / Mv - fy / fv) / 2 + y / (1 - y ^ 2)
  | 2, 3, 3 =>
      (1 - y ^ 2) * (fv * wv ^ 2 * fy + 2 * fv ^ 2 * wv * wy) / (2 * Mv) +
        r ^ 2 * (1 - y ^ 2) * ((1 - y ^ 2) * fy + 2 * y * fv) / (2 * Mv * fv)
  | 3, 0, 1 | 3, 1, 0 => fv ^ 2 * wr / (2 * ρ2)
  | 3, 0, 2 | 3, 2, 0 => fv ^ 2 * wy / (2 * ρ2)
  | 3, 1, 3 | 3, 3, 1 => -fr / (2 * fv) + 1 / r - fv ^ 2 * wv * wr / (2 * ρ2)
  | 3, 2, 3 | 3, 3, 2 => -fy / (2 * fv) - y / (1 - y ^ 2) - fv ^ 2 * wv * wy / (2 * ρ2)
  | _, _, _ => 0

/-- Bundled hypothesis for an `(r, y)`-only smooth Weyl–Papapetrou triple `(f, w, M)` on an open
domain `V ⊆ ℝ⁴`. -/
structure IsWeylPapapetrouTripleOn (f w M : Vec4 → ℝ) (V : Set Vec4) : Prop where
  isOpen_V : IsOpen V
  smooth_f : ContDiffOn ℝ (⊤ : ℕ∞) f V
  smooth_w : ContDiffOn ℝ (⊤ : ℕ∞) w V
  smooth_M : ContDiffOn ℝ (⊤ : ℕ∞) M V
  indep_f : ∀ z₁ z₂ : Vec4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → f z₁ = f z₂
  indep_w : ∀ z₁ z₂ : Vec4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → w z₁ = w z₂
  indep_M : ∀ z₁ z₂ : Vec4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → M z₁ = M z₂
  r_ne : ∀ z ∈ V, z 1 ≠ 0
  y_abs : ∀ z ∈ V, |z 2| < 1
  f_ne : ∀ z ∈ V, f z ≠ 0
  M_ne : ∀ z ∈ V, M z ≠ 0

/-- Coordinate-evaluated Christoffel table `Γ^σ_{μν}(z)` of `(f, w, M)`. -/
def wpChristoffel (f w M : Vec4 → ℝ) (z : Vec4) (σ μ ν : Fin 4) : ℝ :=
  wpChristoffelVal (z 1) (z 2)
    (f z) (pderiv4 1 f z) (pderiv4 2 f z)
    (w z) (pderiv4 1 w z) (pderiv4 2 w z)
    (M z) (pderiv4 1 M z) (pderiv4 2 M z) σ μ ν

lemma IsWeylPapapetrouTripleOn.one_sub_y_sq_ne {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) :
    1 - (z 2) ^ 2 ≠ 0 := by
  have hlt := abs_lt.mp (hT.y_abs z hz)
  have hpos : 0 < 1 - (z 2) ^ 2 := by nlinarith
  exact ne_of_gt hpos

/-- Closed-form table of `pderiv4 α (fun w' => weylPapapetrouMetric4 f w M w' a b) z`. -/
def wpMetricDeriv (f w M : Vec4 → ℝ) (z : Vec4) (α a b : Fin 4) : ℝ :=
  match α, a, b with
  | 1, 0, 0 => -pderiv4 1 f z
  | 2, 0, 0 => -pderiv4 2 f z
  | 1, 0, 3 | 1, 3, 0 => pderiv4 1 f z * w z + f z * pderiv4 1 w z
  | 2, 0, 3 | 2, 3, 0 => pderiv4 2 f z * w z + f z * pderiv4 2 w z
  | 1, 1, 1 =>
      (pderiv4 1 M z * (f z * (z 1) ^ 2) -
        M z * (pderiv4 1 f z * (z 1) ^ 2 + f z * (2 * z 1))) / (f z * (z 1) ^ 2) ^ 2
  | 2, 1, 1 =>
      (pderiv4 2 M z * (f z * (z 1) ^ 2) -
        M z * (pderiv4 2 f z * (z 1) ^ 2)) / (f z * (z 1) ^ 2) ^ 2
  | 1, 2, 2 =>
      (pderiv4 1 M z * (f z * (1 - (z 2) ^ 2)) -
        M z * (pderiv4 1 f z * (1 - (z 2) ^ 2))) / (f z * (1 - (z 2) ^ 2)) ^ 2
  | 2, 2, 2 =>
      (pderiv4 2 M z * (f z * (1 - (z 2) ^ 2)) -
        M z * (pderiv4 2 f z * (1 - (z 2) ^ 2) + f z * (-2 * z 2))) /
        (f z * (1 - (z 2) ^ 2)) ^ 2
  | 1, 3, 3 =>
      (-pderiv4 1 f z * (w z) ^ 2 + (-f z) * (2 * w z * pderiv4 1 w z)) +
        (2 * z 1 * (1 - (z 2) ^ 2) * f z - (z 1) ^ 2 * (1 - (z 2) ^ 2) * pderiv4 1 f z) /
          (f z) ^ 2
  | 2, 3, 3 =>
      (-pderiv4 2 f z * (w z) ^ 2 + (-f z) * (2 * w z * pderiv4 2 w z)) +
        ((z 1) ^ 2 * (-2 * z 2) * f z - (z 1) ^ 2 * (1 - (z 2) ^ 2) * pderiv4 2 f z) /
          (f z) ^ 2
  | _, _, _ => 0

private lemma pderiv4_weylPapapetrouMetric4 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (α a b : Fin 4) :
    pderiv4 α (fun w' => weylPapapetrouMetric4 f w M w' a b) z =
      wpMetricDeriv f w M z α a b := by
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hdf : DifferentiableAt ℝ f z :=
    (hT.smooth_f.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdw : DifferentiableAt ℝ w z :=
    (hT.smooth_w.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdM : DifferentiableAt ℝ M z :=
    (hT.smooth_M.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (fun w' : Vec4 => w' 1) z := differentiableAt_coord4 1 z
  have hdy : DifferentiableAt ℝ (fun w' : Vec4 => w' 2) z := differentiableAt_coord4 2 z
  have hind_g : ∀ a' b' : Fin 4, ∀ z₁ z₂ : Vec4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 →
      weylPapapetrouMetric4 f w M z₁ a' b' = weylPapapetrouMetric4 f w M z₂ a' b' := by
    intro a' b' z₁ z₂ h1 h2
    dsimp [weylPapapetrouMetric4]
    rw [h1, h2, hT.indep_f z₁ z₂ h1 h2, hT.indep_w z₁ z₂ h1 h2, hT.indep_M z₁ z₂ h1 h2]
  have hdg : ∀ a' b' : Fin 4,
      DifferentiableAt ℝ (fun w' => weylPapapetrouMetric4 f w M w' a' b') z := by
    intro a' b'; revert a' b'
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      dsimp only [weylPapapetrouMetric4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one]
    · exact hdf.fun_neg
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact hdf.fun_mul hdw
    · exact differentiableAt_const 0
    · exact differentiableAt_fun_div4 hdM (hdf.fun_mul (hdr.fun_pow 2))
        (mul_ne_zero hfz (pow_ne_zero 2 hr))
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_fun_div4 hdM
        (hdf.fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)))
        (mul_ne_zero hfz hy)
    · exact differentiableAt_const 0
    · exact hdf.fun_mul hdw
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact (hdf.fun_neg.fun_mul (hdw.fun_pow 2)).add
        (differentiableAt_fun_div4
          ((hdr.fun_pow 2).fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2))) hdf hfz)
  have hdr_1 : pderiv4 1 (fun w' : Vec4 => (w' 1) ^ 2) z = 2 * z 1 := by
    rw [pderiv4_sq hdr 1, pderiv4_coord 1 1 z]; simp
  have hdr_2 : pderiv4 2 (fun w' : Vec4 => (w' 1) ^ 2) z = 0 := by
    rw [pderiv4_sq hdr 2, pderiv4_coord 2 1 z]; simp
  have hdy_1 : pderiv4 1 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = 0 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 1, pderiv4_const,
      pderiv4_sq hdy 1, pderiv4_coord 1 2 z]; simp
  have hdy_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, pderiv4_coord 2 2 z]; simp
  have hd0_all : ∀ a' b' : Fin 4,
      pderiv4 0 (fun w' => weylPapapetrouMetric4 f w M w' a' b') z = 0 :=
    fun a' b' => pderiv4_eq_zero_of_indep (hdg a' b') (indep_zero_of_ry (hind_g a' b') z)
  have hd3_all : ∀ a' b' : Fin 4,
      pderiv4 3 (fun w' => weylPapapetrouMetric4 f w M w' a' b') z = 0 :=
    fun a' b' => pderiv4_eq_zero_of_indep (hdg a' b') (indep_three_of_ry (hind_g a' b') z)
  revert α
  refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [hd0_all a b]
    revert a b; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
  · revert a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
    · change pderiv4 1 (fun w' => -f w') z = -pderiv4 1 f z; exact pderiv4_neg 1
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · exact pderiv4_mul hdf hdw 1
    · exact pderiv4_const 1 0 z
    · change pderiv4 1 (fun w' => M w' / (f w' * (w' 1) ^ 2)) z =
        (pderiv4 1 M z * (f z * (z 1) ^ 2) -
          M z * (pderiv4 1 f z * (z 1) ^ 2 + f z * (2 * z 1))) / (f z * (z 1) ^ 2) ^ 2
      rw [pderiv4_div hdM (hdf.fun_mul (hdr.fun_pow 2)) (mul_ne_zero hfz (pow_ne_zero 2 hr)) 1,
        pderiv4_mul hdf (hdr.fun_pow 2) 1, hdr_1]
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · change pderiv4 1 (fun w' => M w' / (f w' * (1 - (w' 2) ^ 2))) z =
        (pderiv4 1 M z * (f z * (1 - (z 2) ^ 2)) -
          M z * (pderiv4 1 f z * (1 - (z 2) ^ 2))) / (f z * (1 - (z 2) ^ 2)) ^ 2
      rw [pderiv4_div hdM (hdf.fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)))
        (mul_ne_zero hfz hy) 1,
        pderiv4_mul hdf ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)) 1, hdy_1]
      ring
    · exact pderiv4_const 1 0 z
    · exact pderiv4_mul hdf hdw 1
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · change pderiv4 1 (fun w' => -f w' * (w w') ^ 2 + (w' 1) ^ 2 * (1 - (w' 2) ^ 2) / f w') z =
        (-pderiv4 1 f z * (w z) ^ 2 + (-f z) * (2 * w z * pderiv4 1 w z)) +
          (2 * z 1 * (1 - (z 2) ^ 2) * f z - (z 1) ^ 2 * (1 - (z 2) ^ 2) * pderiv4 1 f z) /
            (f z) ^ 2
      rw [pderiv4_add (hdf.fun_neg.fun_mul (hdw.fun_pow 2))
        (differentiableAt_fun_div4
          ((hdr.fun_pow 2).fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2))) hdf hfz) 1,
        pderiv4_mul hdf.fun_neg (hdw.fun_pow 2) 1, pderiv4_neg 1, pderiv4_sq hdw 1,
        pderiv4_div ((hdr.fun_pow 2).fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)))
          hdf hfz 1,
        pderiv4_mul (hdr.fun_pow 2) ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)) 1,
        hdr_1, hdy_1]
      ring
  · revert a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
    · change pderiv4 2 (fun w' => -f w') z = -pderiv4 2 f z; exact pderiv4_neg 2
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · exact pderiv4_mul hdf hdw 2
    · exact pderiv4_const 2 0 z
    · change pderiv4 2 (fun w' => M w' / (f w' * (w' 1) ^ 2)) z =
        (pderiv4 2 M z * (f z * (z 1) ^ 2) -
          M z * (pderiv4 2 f z * (z 1) ^ 2)) / (f z * (z 1) ^ 2) ^ 2
      rw [pderiv4_div hdM (hdf.fun_mul (hdr.fun_pow 2)) (mul_ne_zero hfz (pow_ne_zero 2 hr)) 2,
        pderiv4_mul hdf (hdr.fun_pow 2) 2, hdr_2]
      ring
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · change pderiv4 2 (fun w' => M w' / (f w' * (1 - (w' 2) ^ 2))) z =
        (pderiv4 2 M z * (f z * (1 - (z 2) ^ 2)) -
          M z * (pderiv4 2 f z * (1 - (z 2) ^ 2) + f z * (-2 * z 2))) /
          (f z * (1 - (z 2) ^ 2)) ^ 2
      rw [pderiv4_div hdM (hdf.fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)))
        (mul_ne_zero hfz hy) 2,
        pderiv4_mul hdf ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)) 2, hdy_2]
    · exact pderiv4_const 2 0 z
    · exact pderiv4_mul hdf hdw 2
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · change pderiv4 2 (fun w' => -f w' * (w w') ^ 2 + (w' 1) ^ 2 * (1 - (w' 2) ^ 2) / f w') z =
        (-pderiv4 2 f z * (w z) ^ 2 + (-f z) * (2 * w z * pderiv4 2 w z)) +
          ((z 1) ^ 2 * (-2 * z 2) * f z - (z 1) ^ 2 * (1 - (z 2) ^ 2) * pderiv4 2 f z) /
            (f z) ^ 2
      rw [pderiv4_add (hdf.fun_neg.fun_mul (hdw.fun_pow 2))
        (differentiableAt_fun_div4
          ((hdr.fun_pow 2).fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2))) hdf hfz) 2,
        pderiv4_mul hdf.fun_neg (hdw.fun_pow 2) 2, pderiv4_neg 2, pderiv4_sq hdw 2,
        pderiv4_div ((hdr.fun_pow 2).fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)))
          hdf hfz 2,
        pderiv4_mul (hdr.fun_pow 2) ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)) 2,
        hdr_2, hdy_2]
      ring
  · rw [hd3_all a b]
    revert a b; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

private lemma christoffel4_wp_0 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) (μ ν : Fin 4) :
    christoffel4 (weylPapapetrouMetric4 f w M) z 0 μ ν = wpChristoffel f w M z 0 μ ν := by
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  unfold christoffel4 wpChristoffel
  rw [inv_weylPapapetrouMetric4 hr hy hfz hMz]
  simp only [Fin.sum_univ_four, weylPapapetrouInv4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, zero_mul, add_zero,
    pderiv4_weylPapapetrouMetric4 hT hz]
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [wpMetricDeriv, wpChristoffelVal] <;>
    (field_simp [hr, hy, hfz, hMz]; try ring)

private lemma christoffel4_wp_1 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) (μ ν : Fin 4) :
    christoffel4 (weylPapapetrouMetric4 f w M) z 1 μ ν = wpChristoffel f w M z 1 μ ν := by
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  unfold christoffel4 wpChristoffel
  rw [inv_weylPapapetrouMetric4 hr hy hfz hMz]
  simp only [Fin.sum_univ_four, weylPapapetrouInv4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, zero_mul, zero_add, add_zero,
    pderiv4_weylPapapetrouMetric4 hT hz]
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [wpMetricDeriv, wpChristoffelVal] <;>
    (field_simp [hr, hy, hfz, hMz]; try ring)

private lemma christoffel4_wp_2 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) (μ ν : Fin 4) :
    christoffel4 (weylPapapetrouMetric4 f w M) z 2 μ ν = wpChristoffel f w M z 2 μ ν := by
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  unfold christoffel4 wpChristoffel
  rw [inv_weylPapapetrouMetric4 hr hy hfz hMz]
  simp only [Fin.sum_univ_four, weylPapapetrouInv4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, zero_mul, zero_add, add_zero,
    pderiv4_weylPapapetrouMetric4 hT hz]
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [wpMetricDeriv, wpChristoffelVal] <;>
    (field_simp [hr, hy, hfz, hMz]; try ring)

private lemma christoffel4_wp_3 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) (μ ν : Fin 4) :
    christoffel4 (weylPapapetrouMetric4 f w M) z 3 μ ν = wpChristoffel f w M z 3 μ ν := by
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  unfold christoffel4 wpChristoffel
  rw [inv_weylPapapetrouMetric4 hr hy hfz hMz]
  simp only [Fin.sum_univ_four, weylPapapetrouInv4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, zero_mul, add_zero,
    pderiv4_weylPapapetrouMetric4 hT hz]
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [wpMetricDeriv, wpChristoffelVal] <;>
    (field_simp [hr, hy, hfz, hMz]; try ring)

lemma christoffel4_weylPapapetrou {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (σ μ ν : Fin 4) :
    christoffel4 (weylPapapetrouMetric4 f w M) z σ μ ν = wpChristoffel f w M z σ μ ν := by
  revert σ
  exact forall_fin4
    (christoffel4_wp_0 hT hz μ ν)
    (christoffel4_wp_1 hT hz μ ν)
    (christoffel4_wp_2 hT hz μ ν)
    (christoffel4_wp_3 hT hz μ ν)

/-- Logarithmic radial derivative ratio `M_r / M - f_r / f`. -/
def wpLogR (f M : Vec4 → ℝ) (z : Vec4) : ℝ :=
  pderiv4 1 M z / M z - pderiv4 1 f z / f z

/-- Logarithmic polar derivative ratio `M_y / M - f_y / f`. -/
def wpLogY (f M : Vec4 → ℝ) (z : Vec4) : ℝ :=
  pderiv4 2 M z / M z - pderiv4 2 f z / f z

/-- First Weyl–Papapetrou Ernst norm scalar residual `Ef`. -/
def wpErnstF (f w : Vec4 → ℝ) (z : Vec4) : ℝ :=
  (z 1) ^ 2 * (1 - (z 2) ^ 2) *
    (f z * ((z 1) ^ 2 * pderiv4 1 (pderiv4 1 f) z + 2 * z 1 * pderiv4 1 f z +
      (1 - (z 2) ^ 2) * pderiv4 2 (pderiv4 2 f) z - 2 * z 2 * pderiv4 2 f z) -
     (z 1) ^ 2 * (pderiv4 1 f z) ^ 2 - (1 - (z 2) ^ 2) * (pderiv4 2 f z) ^ 2) +
  (f z) ^ 4 * ((z 1) ^ 2 * (pderiv4 1 w z) ^ 2 + (1 - (z 2) ^ 2) * (pderiv4 2 w z) ^ 2)

/-- Second Weyl–Papapetrou frame-dragging / twist divergence scalar residual `Ew`. -/
def wpErnstW (f w : Vec4 → ℝ) (z : Vec4) : ℝ :=
  (z 1) ^ 2 * (2 * f z * pderiv4 1 f z * pderiv4 1 w z + (f z) ^ 2 * pderiv4 1 (pderiv4 1 w) z) +
  (1 - (z 2) ^ 2) * (2 * f z * pderiv4 2 f z * pderiv4 2 w z +
    (f z) ^ 2 * pderiv4 2 (pderiv4 2 w) z)

/-- Off-diagonal meridional `(r, y)` quadrature residual `Q12`. -/
def wpQuad12 (f w M : Vec4 → ℝ) (z : Vec4) : ℝ :=
  (-(z 1) ^ 2 * (1 - (z 2) ^ 2)) * M z * pderiv4 1 f z * pderiv4 2 f z +
  M z * (f z) ^ 4 * pderiv4 1 w z * pderiv4 2 w z -
  (z 1) ^ 2 * z 2 * (f z) ^ 2 * pderiv4 1 M z +
  z 1 * (1 - (z 2) ^ 2) * (f z) ^ 2 * pderiv4 2 M z +
  2 * z 1 * z 2 * M z * (f z) ^ 2

/-- Diagonal meridional difference quadrature residual `Qdiff`. -/
def wpQuadDiff (f w M : Vec4 → ℝ) (z : Vec4) : ℝ :=
  M z * ((z 1) ^ 4 * (1 - (z 2) ^ 2) * (pderiv4 1 f z) ^ 2 -
    (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (pderiv4 2 f z) ^ 2 -
    (z 1) ^ 2 * (f z) ^ 4 * (pderiv4 1 w z) ^ 2 +
    (1 - (z 2) ^ 2) * (f z) ^ 4 * (pderiv4 2 w z) ^ 2) -
  2 * (z 1) ^ 2 * (1 - (z 2) ^ 2) * (f z) ^ 2 *
    (z 1 * pderiv4 1 M z + z 2 * pderiv4 2 M z - 2 * M z)

/-- Diagonal meridional Gaussian-curvature sum residual `Qsum`. -/
def wpQuadSum (f w M : Vec4 → ℝ) (z : Vec4) : ℝ :=
  2 * (z 1) ^ 2 * (1 - (z 2) ^ 2) * (f z) ^ 2 *
    ((z 1) ^ 2 * (M z * pderiv4 1 (pderiv4 1 M) z - (pderiv4 1 M z) ^ 2) +
     z 1 * M z * pderiv4 1 M z +
     (1 - (z 2) ^ 2) * (M z * pderiv4 2 (pderiv4 2 M) z - (pderiv4 2 M z) ^ 2) -
     z 2 * M z * pderiv4 2 M z) +
  (M z) ^ 2 * ((z 1) ^ 4 * (1 - (z 2) ^ 2) * (pderiv4 1 f z) ^ 2 +
    (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (pderiv4 2 f z) ^ 2 +
    (z 1) ^ 2 * (f z) ^ 4 * (pderiv4 1 w z) ^ 2 +
    (1 - (z 2) ^ 2) * (f z) ^ 4 * (pderiv4 2 w z) ^ 2)

private lemma ricci4_wp_decomp_and_trace {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) :
    (∀ μ ν : Fin 4,
      ricci4 (weylPapapetrouMetric4 f w M) z μ ν =
        pderiv4 1 (fun w' => wpChristoffel f w M w' 1 ν μ) z +
        pderiv4 2 (fun w' => wpChristoffel f w M w' 2 ν μ) z -
        pderiv4 ν (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ μ) z +
        ∑ σ : Fin 4, ∑ lam : Fin 4,
          (wpChristoffel f w M z σ σ lam * wpChristoffel f w M z lam ν μ -
           wpChristoffel f w M z σ ν lam * wpChristoffel f w M z lam σ μ)) ∧
    (∀ μ : Fin 4, pderiv4 0 (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ μ) z = 0) ∧
    (∀ μ : Fin 4, pderiv4 3 (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ μ) z = 0) ∧
    (∀ ν : Fin 4, pderiv4 ν (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 0) z = 0) ∧
    (∀ ν : Fin 4, pderiv4 ν (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 3) z = 0) ∧
    pderiv4 1 (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 1) z =
      pderiv4 1 (wpLogR f M) z ∧
    pderiv4 2 (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 1) z =
      pderiv4 2 (wpLogR f M) z ∧
    pderiv4 1 (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 2) z =
      pderiv4 1 (wpLogY f M) z ∧
    pderiv4 2 (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 2) z =
      pderiv4 2 (wpLogY f M) z := by
  have hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w' => weylPapapetrouMetric4 f w M w' a b) V := by
    intro a b; revert a b
    have hr_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w' : Vec4 => w' 1) V := contDiffOn_coord4 1 V
    have hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w' : Vec4 => w' 2) V := contDiffOn_coord4 2 V
    have hfr2_ne : ∀ w' ∈ V, f w' * (w' 1) ^ 2 ≠ 0 :=
      fun w' hw' => mul_ne_zero (hT.f_ne w' hw') (pow_ne_zero 2 (hT.r_ne w' hw'))
    have hfy2_ne : ∀ w' ∈ V, f w' * (1 - (w' 2) ^ 2) ≠ 0 :=
      fun w' hw' => mul_ne_zero (hT.f_ne w' hw') (hT.one_sub_y_sq_ne hw')
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      dsimp only [weylPapapetrouMetric4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one]
    · exact hT.smooth_f.neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hT.smooth_f.mul hT.smooth_w
    · exact contDiffOn_const
    · exact hT.smooth_M.div (hT.smooth_f.mul (hr_cd.pow 2)) hfr2_ne
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hT.smooth_M.div (hT.smooth_f.mul (contDiffOn_const.sub (hy_cd.pow 2))) hfy2_ne
    · exact contDiffOn_const
    · exact hT.smooth_f.mul hT.smooth_w
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hT.smooth_f.neg.mul (hT.smooth_w.pow 2)).add
        (((hr_cd.pow 2).mul (contDiffOn_const.sub (hy_cd.pow 2))).div hT.smooth_f hT.f_ne)
  have hg_det : ∀ w' ∈ V, (weylPapapetrouMetric4 f w M w').det ≠ 0 := by
    intro w' hw'
    rw [det_weylPapapetrouMetric4 (hT.r_ne w' hw') (hT.one_sub_y_sq_ne hw') (hT.f_ne w' hw')]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (hT.M_ne w' hw')))
      (pow_ne_zero 2 (hT.f_ne w' hw'))
  have hd_chris : ∀ a b c : Fin 4,
      DifferentiableAt ℝ (fun w' => christoffel4 (weylPapapetrouMetric4 f w M) w' a b c) z :=
    fun a b c => ((contDiffOn_christoffel4 hT.isOpen_V hg_smooth hg_det a b c).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hev_chris : ∀ a b c : Fin 4,
      (fun w' => christoffel4 (weylPapapetrouMetric4 f w M) w' a b c) =ᶠ[𝓝 z]
      (fun w' => wpChristoffel f w M w' a b c) := by
    intro a b c
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' hw'
    exact christoffel4_weylPapapetrou hT hw' a b c
  have hind_wp : ∀ a b c : Fin 4, ∀ z₁ z₂ : Vec4,
      z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 →
        wpChristoffel f w M z₁ a b c = wpChristoffel f w M z₂ a b c := by
    intro a b c z₁ z₂ h1 h2
    have hfr := pderiv4_indep_ry hT.indep_f 1 z₁ z₂ h1 h2
    have hfy := pderiv4_indep_ry hT.indep_f 2 z₁ z₂ h1 h2
    have hwr := pderiv4_indep_ry hT.indep_w 1 z₁ z₂ h1 h2
    have hwy := pderiv4_indep_ry hT.indep_w 2 z₁ z₂ h1 h2
    have hMr := pderiv4_indep_ry hT.indep_M 1 z₁ z₂ h1 h2
    have hMy := pderiv4_indep_ry hT.indep_M 2 z₁ z₂ h1 h2
    dsimp [wpChristoffel]
    rw [h1, h2, hT.indep_f z₁ z₂ h1 h2, hT.indep_w z₁ z₂ h1 h2, hT.indep_M z₁ z₂ h1 h2,
      hfr, hfy, hwr, hwy, hMr, hMy]
  have hd_wp : ∀ a b c : Fin 4, DifferentiableAt ℝ (fun w' => wpChristoffel f w M w' a b c) z :=
    fun a b c => (hd_chris a b c).congr_of_eventuallyEq (hev_chris a b c).symm
  have hd0_wp : ∀ a b c : Fin 4,
      pderiv4 0 (fun w' => christoffel4 (weylPapapetrouMetric4 f w M) w' a b c) z = 0 :=
    fun a b c => by
      rw [pderiv4_eq_of_eventuallyEq (hev_chris a b c) 0]
      exact pderiv4_eq_zero_of_indep (hd_wp a b c) (indep_zero_of_ry (hind_wp a b c) z)
  have hd3_wp : ∀ a b c : Fin 4,
      pderiv4 3 (fun w' => christoffel4 (weylPapapetrouMetric4 f w M) w' a b c) z = 0 :=
    fun a b c => by
      rw [pderiv4_eq_of_eventuallyEq (hev_chris a b c) 3]
      exact pderiv4_eq_zero_of_indep (hd_wp a b c) (indep_three_of_ry (hind_wp a b c) z)
  have hric_decomp : ∀ μ ν : Fin 4,
      ricci4 (weylPapapetrouMetric4 f w M) z μ ν =
        pderiv4 1 (fun w' => wpChristoffel f w M w' 1 ν μ) z +
        pderiv4 2 (fun w' => wpChristoffel f w M w' 2 ν μ) z -
        pderiv4 ν (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ μ) z +
        ∑ σ : Fin 4, ∑ lam : Fin 4,
          (wpChristoffel f w M z σ σ lam * wpChristoffel f w M z lam ν μ -
           wpChristoffel f w M z σ ν lam * wpChristoffel f w M z lam σ μ) := by
    intro μ ν
    unfold ricci4 riemann4
    have hsum_tr : pderiv4 ν (fun w' => ∑ σ : Fin 4,
          christoffel4 (weylPapapetrouMetric4 f w M) w' σ σ μ) z =
        ∑ σ : Fin 4, pderiv4 ν (fun w' =>
          christoffel4 (weylPapapetrouMetric4 f w M) w' σ σ μ) z :=
      pderiv4_sum Finset.univ (fun σ _ => hd_chris σ σ μ) ν
    have hev_tr : (fun w' => ∑ σ : Fin 4,
          christoffel4 (weylPapapetrouMetric4 f w M) w' σ σ μ) =ᶠ[𝓝 z]
        (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ μ) := by
      filter_upwards [hT.isOpen_V.mem_nhds hz] with w' hw'
      exact Finset.sum_congr rfl fun σ _ => christoffel4_weylPapapetrou hT hw' σ σ μ
    have hc_eq : ∀ a b c : Fin 4,
        christoffel4 (weylPapapetrouMetric4 f w M) z a b c = wpChristoffel f w M z a b c :=
      christoffel4_weylPapapetrou hT hz
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← hsum_tr, pderiv4_eq_of_eventuallyEq hev_tr ν]
    simp only [Fin.sum_univ_four, hd0_wp, hd3_wp, zero_add, add_zero,
      pderiv4_eq_of_eventuallyEq (hev_chris 1 ν μ) 1,
      pderiv4_eq_of_eventuallyEq (hev_chris 2 ν μ) 2, hc_eq]
  have hev_tr0 : (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 0) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' _
    simp [wpChristoffel, wpChristoffelVal]
  have hev_tr3 : (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 3) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' _
    simp [wpChristoffel, wpChristoffelVal]
  have hev_tr1 : (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 1) =ᶠ[𝓝 z] wpLogR f M := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' hw'
    have hr' := hT.r_ne w' hw'
    have hy' := hT.one_sub_y_sq_ne hw'
    have hf' := hT.f_ne w' hw'
    have hM' := hT.M_ne w' hw'
    simp only [Fin.sum_univ_four]
    simp only [wpChristoffel, wpChristoffelVal, wpLogR]
    field_simp [hr', hy', hf', hM']; ring
  have hev_tr2 : (fun w' => ∑ σ : Fin 4, wpChristoffel f w M w' σ σ 2) =ᶠ[𝓝 z] wpLogY f M := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' hw'
    have hr' := hT.r_ne w' hw'
    have hy' := hT.one_sub_y_sq_ne hw'
    have hf' := hT.f_ne w' hw'
    have hM' := hT.M_ne w' hw'
    simp only [Fin.sum_univ_four]
    simp only [wpChristoffel, wpChristoffelVal, wpLogY]
    field_simp [hr', hy', hf', hM']; ring
  refine ⟨hric_decomp, ?_, ?_, ?_, ?_,
    pderiv4_eq_of_eventuallyEq hev_tr1 1,
    pderiv4_eq_of_eventuallyEq hev_tr1 2,
    pderiv4_eq_of_eventuallyEq hev_tr2 1,
    pderiv4_eq_of_eventuallyEq hev_tr2 2⟩
  · intro μ
    exact pderiv4_eq_zero_of_indep
      (DifferentiableAt.fun_sum fun σ _ => hd_wp σ σ μ)
      (indep_zero_of_ry (fun z₁ z₂ h1 h2 =>
        Finset.sum_congr rfl fun σ _ => hind_wp σ σ μ z₁ z₂ h1 h2) z)
  · intro μ
    exact pderiv4_eq_zero_of_indep
      (DifferentiableAt.fun_sum fun σ _ => hd_wp σ σ μ)
      (indep_three_of_ry (fun z₁ z₂ h1 h2 =>
        Finset.sum_congr rfl fun σ _ => hind_wp σ σ μ z₁ z₂ h1 h2) z)
  · intro ν; rw [pderiv4_eq_of_eventuallyEq hev_tr0 ν, pderiv4_const]
  · intro ν; rw [pderiv4_eq_of_eventuallyEq hev_tr3 ν, pderiv4_const]

private lemma ricci4_wp_00_formula {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) :
    ricci4 (weylPapapetrouMetric4 f w M) z 0 0 =
      wpErnstF f w z / (2 * M z * (z 1)^2 * (1 - (z 2)^2)) := by
  rcases ricci4_wp_decomp_and_trace hT hz with ⟨hric_decomp, _, _, htr_m0, _, _, _, _, _⟩
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have h2M : 2 * M z ≠ 0 := mul_ne_zero two_ne_zero hMz
  have hdf : DifferentiableAt ℝ f z :=
    (hT.smooth_f.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdM : DifferentiableAt ℝ M z :=
    (hT.smooth_M.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_fr : DifferentiableAt ℝ (pderiv4 1 f) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_fy : DifferentiableAt ℝ (pderiv4 2 f) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (fun w' : Vec4 => w' 1) z := differentiableAt_coord4 1 z
  have hdy : DifferentiableAt ℝ (fun w' : Vec4 => w' 2) z := differentiableAt_coord4 2 z
  have hdr2_1 : pderiv4 1 (fun w' : Vec4 => (w' 1) ^ 2) z = 2 * z 1 := by
    rw [pderiv4_sq hdr 1, pderiv4_coord 1 1 z]; simp
  have h1my2_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, pderiv4_coord 2 2 z]; simp
  have hp1_G1_00 : pderiv4 1 (fun w' => wpChristoffel f w M w' 1 0 0) z =
      (((2 * z 1 * f z + (z 1) ^ 2 * pderiv4 1 f z) * pderiv4 1 f z +
          (z 1) ^ 2 * f z * pderiv4 1 (pderiv4 1 f) z) * (2 * M z) -
        ((z 1) ^ 2 * f z * pderiv4 1 f z) * (2 * pderiv4 1 M z)) / (2 * M z) ^ 2 := by
    change pderiv4 1 (fun w' => ((w' 1) ^ 2 * f w' * pderiv4 1 f w') / (2 * M w')) z = _
    rw [pderiv4_div (((hdr.fun_pow 2).fun_mul hdf).fun_mul hd_fr) (hdM.const_mul 2) h2M 1,
      pderiv4_mul ((hdr.fun_pow 2).fun_mul hdf) hd_fr 1, pderiv4_mul (hdr.fun_pow 2) hdf 1,
      pderiv4_const_mul hdM 2 1, hdr2_1]
  have hp2_G2_00 : pderiv4 2 (fun w' => wpChristoffel f w M w' 2 0 0) z =
      (((-2 * z 2 * f z + (1 - (z 2) ^ 2) * pderiv4 2 f z) * pderiv4 2 f z +
          (1 - (z 2) ^ 2) * f z * pderiv4 2 (pderiv4 2 f) z) * (2 * M z) -
        ((1 - (z 2) ^ 2) * f z * pderiv4 2 f z) * (2 * pderiv4 2 M z)) / (2 * M z) ^ 2 := by
    change pderiv4 2 (fun w' => ((1 - (w' 2) ^ 2) * f w' * pderiv4 2 f w') / (2 * M w')) z = _
    have h1y_d : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
      (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
    rw [pderiv4_div ((h1y_d.fun_mul hdf).fun_mul hd_fy) (hdM.const_mul 2) h2M 2,
      pderiv4_mul (h1y_d.fun_mul hdf) hd_fy 2, pderiv4_mul h1y_d hdf 2,
      pderiv4_const_mul hdM 2 2, h1my2_2]
  have heq : ricci4 (weylPapapetrouMetric4 f w M) z 0 0 =
      wpErnstF f w z / (2 * M z * (z 1) ^ 2 * (1 - (z 2) ^ 2)) := by
    rw [hric_decomp 0 0, hp1_G1_00, hp2_G2_00, htr_m0 0]
    simp only [Fin.sum_univ_four]
    simp only [wpChristoffel, wpChristoffelVal, wpErnstF]
    field_simp [hr, hy, hfz, hMz]; ring
  exact heq

private lemma ricci4_wp_00 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (hEf : wpErnstF f w z = 0) :
    ricci4 (weylPapapetrouMetric4 f w M) z 0 0 = 0 := by
  rw [ricci4_wp_00_formula hT hz, hEf, zero_div]

private lemma pderiv4_wpChristoffel_03 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) :
    pderiv4 1 (fun w' => wpChristoffel f w M w' 1 0 3) z =
      (((-(2 * z 1 * f z + (z 1) ^ 2 * pderiv4 1 f z)) *
          (pderiv4 1 f z * w z + f z * pderiv4 1 w z) +
        (-(z 1) ^ 2 * f z) *
          (pderiv4 1 (pderiv4 1 f) z * w z + 2 * pderiv4 1 f z * pderiv4 1 w z +
           f z * pderiv4 1 (pderiv4 1 w) z)) * (2 * M z) -
       (-(z 1) ^ 2 * f z * (pderiv4 1 f z * w z + f z * pderiv4 1 w z)) *
         (2 * pderiv4 1 M z)) / (2 * M z) ^ 2 ∧
    pderiv4 2 (fun w' => wpChristoffel f w M w' 2 0 3) z =
      ((((2 * z 2 * f z - (1 - (z 2) ^ 2) * pderiv4 2 f z)) *
          (pderiv4 2 f z * w z + f z * pderiv4 2 w z) +
        (-(1 - (z 2) ^ 2) * f z) *
          (pderiv4 2 (pderiv4 2 f) z * w z + 2 * pderiv4 2 f z * pderiv4 2 w z +
           f z * pderiv4 2 (pderiv4 2 w) z)) * (2 * M z) -
       (-(1 - (z 2) ^ 2) * f z * (pderiv4 2 f z * w z + f z * pderiv4 2 w z)) *
         (2 * pderiv4 2 M z)) / (2 * M z) ^ 2 := by
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have h2M : 2 * M z ≠ 0 := mul_ne_zero two_ne_zero hMz
  have hdf : DifferentiableAt ℝ f z :=
    (hT.smooth_f.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdw : DifferentiableAt ℝ w z :=
    (hT.smooth_w.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdM : DifferentiableAt ℝ M z :=
    (hT.smooth_M.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_fr : DifferentiableAt ℝ (pderiv4 1 f) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_fy : DifferentiableAt ℝ (pderiv4 2 f) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_wr : DifferentiableAt ℝ (pderiv4 1 w) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_w).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_wy : DifferentiableAt ℝ (pderiv4 2 w) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V hT.smooth_w).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (fun w' : Vec4 => w' 1) z := differentiableAt_coord4 1 z
  have hdy : DifferentiableAt ℝ (fun w' : Vec4 => w' 2) z := differentiableAt_coord4 2 z
  have hdr2_1 : pderiv4 1 (fun w' : Vec4 => (w' 1) ^ 2) z = 2 * z 1 := by
    rw [pderiv4_sq hdr 1, pderiv4_coord 1 1 z]; simp
  have h1my2_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, pderiv4_coord 2 2 z]; simp
  refine ⟨?_, ?_⟩
  · change pderiv4 1 (fun w' =>
      (-(w' 1) ^ 2 * f w' * (pderiv4 1 f w' * w w' + f w' * pderiv4 1 w w')) / (2 * M w')) z = _
    have hA : DifferentiableAt ℝ (fun w' : Vec4 => -(w' 1) ^ 2 * f w') z :=
      (hdr.fun_pow 2).fun_neg.fun_mul hdf
    have hB : DifferentiableAt ℝ (fun w' => pderiv4 1 f w' * w w' + f w' * pderiv4 1 w w') z :=
      (hd_fr.fun_mul hdw).fun_add (hdf.fun_mul hd_wr)
    rw [pderiv4_div (hA.fun_mul hB) (hdM.const_mul 2) h2M 1,
      pderiv4_mul hA hB 1, pderiv4_mul (hdr.fun_pow 2).fun_neg hdf 1, pderiv4_neg 1, hdr2_1,
      pderiv4_add (hd_fr.fun_mul hdw) (hdf.fun_mul hd_wr) 1,
      pderiv4_mul hd_fr hdw 1, pderiv4_mul hdf hd_wr 1, pderiv4_const_mul hdM 2 1]
    ring
  · change pderiv4 2 (fun w' =>
      (-(1 - (w' 2) ^ 2) * f w' * (pderiv4 2 f w' * w w' + f w' * pderiv4 2 w w')) /
        (2 * M w')) z = _
    have h1y_d : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
      (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
    have hA : DifferentiableAt ℝ (fun w' : Vec4 => -(1 - (w' 2) ^ 2) * f w') z :=
      h1y_d.fun_neg.fun_mul hdf
    have hB : DifferentiableAt ℝ (fun w' => pderiv4 2 f w' * w w' + f w' * pderiv4 2 w w') z :=
      (hd_fy.fun_mul hdw).fun_add (hdf.fun_mul hd_wy)
    rw [pderiv4_div (hA.fun_mul hB) (hdM.const_mul 2) h2M 2,
      pderiv4_mul hA hB 2, pderiv4_mul h1y_d.fun_neg hdf 2, pderiv4_neg 2, h1my2_2,
      pderiv4_add (hd_fy.fun_mul hdw) (hdf.fun_mul hd_wy) 2,
      pderiv4_mul hd_fy hdw 2, pderiv4_mul hdf hd_wy 2, pderiv4_const_mul hdM 2 2]
    ring

private lemma ricci4_wp_03_formula {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) :
    ricci4 (weylPapapetrouMetric4 f w M) z 0 3 =
      (-w z * wpErnstF f w z - (z 1)^2 * (1 - (z 2)^2) * wpErnstW f w z) /
        (2 * M z * (z 1)^2 * (1 - (z 2)^2)) := by
  rcases ricci4_wp_decomp_and_trace hT hz with ⟨hric_decomp, _, _, htr_m0, _, _, _, _, _⟩
  rcases pderiv4_wpChristoffel_03 hT hz with ⟨hp1_G1_03, hp2_G2_03⟩
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have hp1_G1_30 : pderiv4 1 (fun w' => wpChristoffel f w M w' 1 3 0) z =
      pderiv4 1 (fun w' => wpChristoffel f w M w' 1 0 3) z := rfl
  have hp2_G2_30 : pderiv4 2 (fun w' => wpChristoffel f w M w' 2 3 0) z =
      pderiv4 2 (fun w' => wpChristoffel f w M w' 2 0 3) z := rfl
  have heq : ricci4 (weylPapapetrouMetric4 f w M) z 0 3 =
      (-w z * wpErnstF f w z - (z 1) ^ 2 * (1 - (z 2) ^ 2) * wpErnstW f w z) /
        (2 * M z * (z 1) ^ 2 * (1 - (z 2) ^ 2)) := by
    rw [hric_decomp 0 3, hp1_G1_30, hp1_G1_03, hp2_G2_30, hp2_G2_03, htr_m0 3]
    simp only [Fin.sum_univ_four]
    simp only [wpChristoffel, wpChristoffelVal, wpErnstF, wpErnstW]
    field_simp [hr, hy, hfz, hMz]; ring
  exact heq

private lemma ricci4_wp_03 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (hEf : wpErnstF f w z = 0) (hEw : wpErnstW f w z = 0) :
    ricci4 (weylPapapetrouMetric4 f w M) z 0 3 = 0 := by
  rw [ricci4_wp_03_formula hT hz, hEf, hEw]; simp

/-- The two Ernst residuals are forced by the corresponding Weyl–Papapetrou
Ricci components. This reuses the exact component formulas of the reduction. -/
theorem wpErnst_residuals_of_ricci4_zero {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (h00 : ricci4 (weylPapapetrouMetric4 f w M) z 0 0 = 0)
    (h03 : ricci4 (weylPapapetrouMetric4 f w M) z 0 3 = 0) :
    wpErnstF f w z = 0 ∧ wpErnstW f w z = 0 := by
  have hr := pow_ne_zero 2 (hT.r_ne z hz)
  have hy := hT.one_sub_y_sq_ne hz
  have hd : 2 * M z * (z 1)^2 * (1 - (z 2)^2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hT.M_ne z hz)) hr) hy
  rw [ricci4_wp_00_formula hT hz] at h00
  have hF := (div_eq_zero_iff.mp h00).resolve_right hd
  rw [ricci4_wp_03_formula hT hz, hF, mul_zero, zero_sub] at h03
  have hW := (div_eq_zero_iff.mp h03).resolve_right hd
  exact ⟨hF, (mul_eq_zero.mp (neg_eq_zero.mp hW)).resolve_left (mul_ne_zero hr hy)⟩

private lemma ricci4_wp_30 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (hEf : wpErnstF f w z = 0) (hEw : wpErnstW f w z = 0) :
    ricci4 (weylPapapetrouMetric4 f w M) z 3 0 = 0 := by
  rcases ricci4_wp_decomp_and_trace hT hz with ⟨hric_decomp, _, _, _, htr_m3, _, _, _, _⟩
  rcases pderiv4_wpChristoffel_03 hT hz with ⟨hp1_G1_03, hp2_G2_03⟩
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have heq : ricci4 (weylPapapetrouMetric4 f w M) z 3 0 =
      (-w z * wpErnstF f w z - (z 1) ^ 2 * (1 - (z 2) ^ 2) * wpErnstW f w z) /
        (2 * M z * (z 1) ^ 2 * (1 - (z 2) ^ 2)) := by
    rw [hric_decomp 3 0, hp1_G1_03, hp2_G2_03, htr_m3 0]
    simp only [Fin.sum_univ_four]
    simp only [wpChristoffel, wpChristoffelVal, wpErnstF, wpErnstW]
    field_simp [hr, hy, hfz, hMz]; ring
  rw [heq, hEf, hEw]; simp

private lemma ricci4_wp_33 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (hEf : wpErnstF f w z = 0) (hEw : wpErnstW f w z = 0) :
    ricci4 (weylPapapetrouMetric4 f w M) z 3 3 = 0 := by
  rcases ricci4_wp_decomp_and_trace hT hz with ⟨hric_decomp, _, _, _, htr_m3, _, _, _, _⟩
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have h2M : 2 * M z ≠ 0 := mul_ne_zero two_ne_zero hMz
  have h2Mf : 2 * M z * f z ≠ 0 := mul_ne_zero h2M hfz
  have hdf : DifferentiableAt ℝ f z :=
    (hT.smooth_f.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdw : DifferentiableAt ℝ w z :=
    (hT.smooth_w.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdM : DifferentiableAt ℝ M z :=
    (hT.smooth_M.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_fr : DifferentiableAt ℝ (pderiv4 1 f) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_fy : DifferentiableAt ℝ (pderiv4 2 f) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_wr : DifferentiableAt ℝ (pderiv4 1 w) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_w).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_wy : DifferentiableAt ℝ (pderiv4 2 w) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V hT.smooth_w).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (fun w' : Vec4 => w' 1) z := differentiableAt_coord4 1 z
  have hdy : DifferentiableAt ℝ (fun w' : Vec4 => w' 2) z := differentiableAt_coord4 2 z
  have hdr_1 : pderiv4 1 (fun w' : Vec4 => w' 1) z = 1 := by rw [pderiv4_coord 1 1 z]; simp
  have hdr_2 : pderiv4 2 (fun w' : Vec4 => w' 1) z = 0 := by rw [pderiv4_coord 2 1 z]; simp
  have hdy_1 : pderiv4 1 (fun w' : Vec4 => w' 2) z = 0 := by rw [pderiv4_coord 1 2 z]; simp
  have hdy_2 : pderiv4 2 (fun w' : Vec4 => w' 2) z = 1 := by rw [pderiv4_coord 2 2 z]; simp
  have hdr2_1 : pderiv4 1 (fun w' : Vec4 => (w' 1) ^ 2) z = 2 * z 1 := by
    rw [pderiv4_sq hdr 1, hdr_1]; ring
  have hdr3_1 : pderiv4 1 (fun w' : Vec4 => (w' 1) ^ 3) z = 3 * (z 1) ^ 2 := by
    have heq : (fun w' : Vec4 => (w' 1) ^ 3) = fun w' => (w' 1) ^ 2 * w' 1 := by ext; ring
    rw [heq, pderiv4_mul (hdr.fun_pow 2) hdr 1, hdr2_1, hdr_1]; ring
  have h1my2_1 : pderiv4 1 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = 0 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 1, pderiv4_const,
      pderiv4_sq hdy 1, hdy_1]; ring
  have h1my2_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, hdy_2]; ring
  have hp1_G1_33 : pderiv4 1 (fun w' => wpChristoffel f w M w' 1 3 3) z =
      (((2 * z 1 * (f z * (w z) ^ 2 * pderiv4 1 f z + 2 * (f z) ^ 2 * w z * pderiv4 1 w z) +
         (z 1) ^ 2 *
           ((pderiv4 1 f z * (w z) ^ 2 + f z * (2 * w z * pderiv4 1 w z)) * pderiv4 1 f z +
            f z * (w z) ^ 2 * pderiv4 1 (pderiv4 1 f) z +
            (4 * f z * pderiv4 1 f z * w z + 2 * (f z) ^ 2 * pderiv4 1 w z) * pderiv4 1 w z +
            2 * (f z) ^ 2 * w z * pderiv4 1 (pderiv4 1 w) z)) * (2 * M z) -
        ((z 1) ^ 2 * (f z * (w z) ^ 2 * pderiv4 1 f z + 2 * (f z) ^ 2 * w z * pderiv4 1 w z)) *
          (2 * pderiv4 1 M z)) / (2 * M z) ^ 2) +
      (((3 * (z 1) ^ 2 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 f z - 2 * f z) +
         (z 1) ^ 3 * (1 - (z 2) ^ 2) *
           (z 1 * pderiv4 1 (pderiv4 1 f) z - pderiv4 1 f z)) * (2 * M z * f z) -
        ((z 1) ^ 3 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 f z - 2 * f z)) *
          (2 * pderiv4 1 M z * f z + 2 * M z * pderiv4 1 f z)) / (2 * M z * f z) ^ 2) := by
    change pderiv4 1 (fun w' =>
      ((w' 1) ^ 2 * (f w' * (w w') ^ 2 * pderiv4 1 f w' +
        2 * (f w') ^ 2 * w w' * pderiv4 1 w w')) / (2 * M w') +
      ((w' 1) ^ 3 * (1 - (w' 2) ^ 2) * (w' 1 * pderiv4 1 f w' - 2 * f w')) /
        (2 * M w' * f w')) z = _
    have hP1 : DifferentiableAt ℝ (fun w' => f w' * (w w') ^ 2 * pderiv4 1 f w') z :=
      (hdf.fun_mul (hdw.fun_pow 2)).fun_mul hd_fr
    have hP2 : DifferentiableAt ℝ (fun w' => 2 * (f w') ^ 2 * w w' * pderiv4 1 w w') z :=
      (((hdf.fun_pow 2).const_mul 2).fun_mul hdw).fun_mul hd_wr
    have hN1 : DifferentiableAt ℝ (fun w' : Vec4 =>
        (w' 1) ^ 2 * (f w' * (w w') ^ 2 * pderiv4 1 f w' +
          2 * (f w') ^ 2 * w w' * pderiv4 1 w w')) z :=
      (hdr.fun_pow 2).fun_mul (hP1.fun_add hP2)
    have hQ1 : DifferentiableAt ℝ (fun w' : Vec4 => (w' 1) ^ 3 * (1 - (w' 2) ^ 2)) z :=
      (hdr.fun_pow 3).fun_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2))
    have hQ2 : DifferentiableAt ℝ (fun w' : Vec4 => w' 1 * pderiv4 1 f w' - 2 * f w') z :=
      (hdr.fun_mul hd_fr).fun_sub (hdf.const_mul 2)
    rw [pderiv4_add (differentiableAt_fun_div4 hN1 (hdM.const_mul 2) h2M)
      (differentiableAt_fun_div4 (hQ1.fun_mul hQ2) ((hdM.const_mul 2).fun_mul hdf) h2Mf) 1,
      pderiv4_div hN1 (hdM.const_mul 2) h2M 1,
      pderiv4_mul (hdr.fun_pow 2) (hP1.fun_add hP2) 1, hdr2_1,
      pderiv4_add hP1 hP2 1,
      pderiv4_mul (hdf.fun_mul (hdw.fun_pow 2)) hd_fr 1, pderiv4_mul hdf (hdw.fun_pow 2) 1,
      pderiv4_sq hdw 1,
      pderiv4_mul (((hdf.fun_pow 2).const_mul 2).fun_mul hdw) hd_wr 1,
      pderiv4_mul ((hdf.fun_pow 2).const_mul 2) hdw 1, pderiv4_const_mul (hdf.fun_pow 2) 2 1,
      pderiv4_sq hdf 1, pderiv4_const_mul hdM 2 1,
      pderiv4_div (hQ1.fun_mul hQ2) ((hdM.const_mul 2).fun_mul hdf) h2Mf 1,
      pderiv4_mul hQ1 hQ2 1,
      pderiv4_mul (hdr.fun_pow 3) ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)) 1,
      hdr3_1, h1my2_1,
      pderiv4_sub (hdr.fun_mul hd_fr) (hdf.const_mul 2) 1, pderiv4_mul hdr hd_fr 1, hdr_1,
      pderiv4_const_mul hdf 2 1, pderiv4_mul (hdM.const_mul 2) hdf 1, pderiv4_const_mul hdM 2 1]
    ring
  have hp2_G2_33 : pderiv4 2 (fun w' => wpChristoffel f w M w' 2 3 3) z =
      (((-2 * z 2 * (f z * (w z) ^ 2 * pderiv4 2 f z + 2 * (f z) ^ 2 * w z * pderiv4 2 w z) +
         (1 - (z 2) ^ 2) *
           ((pderiv4 2 f z * (w z) ^ 2 + f z * (2 * w z * pderiv4 2 w z)) * pderiv4 2 f z +
            f z * (w z) ^ 2 * pderiv4 2 (pderiv4 2 f) z +
            (4 * f z * pderiv4 2 f z * w z + 2 * (f z) ^ 2 * pderiv4 2 w z) * pderiv4 2 w z +
            2 * (f z) ^ 2 * w z * pderiv4 2 (pderiv4 2 w) z)) * (2 * M z) -
        ((1 - (z 2) ^ 2) * (f z * (w z) ^ 2 * pderiv4 2 f z +
          2 * (f z) ^ 2 * w z * pderiv4 2 w z)) * (2 * pderiv4 2 M z)) / (2 * M z) ^ 2) +
      ((((z 1) ^ 2 * (-2 * z 2) * ((1 - (z 2) ^ 2) * pderiv4 2 f z + 2 * z 2 * f z) +
         (z 1) ^ 2 * (1 - (z 2) ^ 2) *
           ((1 - (z 2) ^ 2) * pderiv4 2 (pderiv4 2 f) z + 2 * f z)) * (2 * M z * f z) -
        ((z 1) ^ 2 * (1 - (z 2) ^ 2) * ((1 - (z 2) ^ 2) * pderiv4 2 f z + 2 * z 2 * f z)) *
          (2 * pderiv4 2 M z * f z + 2 * M z * pderiv4 2 f z)) / (2 * M z * f z) ^ 2) := by
    change pderiv4 2 (fun w' =>
      ((1 - (w' 2) ^ 2) * (f w' * (w w') ^ 2 * pderiv4 2 f w' +
        2 * (f w') ^ 2 * w w' * pderiv4 2 w w')) / (2 * M w') +
      ((w' 1) ^ 2 * (1 - (w' 2) ^ 2) * ((1 - (w' 2) ^ 2) * pderiv4 2 f w' +
        2 * w' 2 * f w')) / (2 * M w' * f w')) z = _
    have h1y_d : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
      (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
    have hdr2_2 : pderiv4 2 (fun w' : Vec4 => (w' 1) ^ 2) z = 0 := by
      rw [pderiv4_sq hdr 2, hdr_2]; ring
    have hP1 : DifferentiableAt ℝ (fun w' => f w' * (w w') ^ 2 * pderiv4 2 f w') z :=
      (hdf.fun_mul (hdw.fun_pow 2)).fun_mul hd_fy
    have hP2 : DifferentiableAt ℝ (fun w' => 2 * (f w') ^ 2 * w w' * pderiv4 2 w w') z :=
      (((hdf.fun_pow 2).const_mul 2).fun_mul hdw).fun_mul hd_wy
    have hN1 : DifferentiableAt ℝ (fun w' : Vec4 =>
        (1 - (w' 2) ^ 2) * (f w' * (w w') ^ 2 * pderiv4 2 f w' +
          2 * (f w') ^ 2 * w w' * pderiv4 2 w w')) z :=
      h1y_d.fun_mul (hP1.fun_add hP2)
    have hQ1 : DifferentiableAt ℝ (fun w' : Vec4 => (w' 1) ^ 2 * (1 - (w' 2) ^ 2)) z :=
      (hdr.fun_pow 2).fun_mul h1y_d
    have hQ2 : DifferentiableAt ℝ
        (fun w' : Vec4 => (1 - (w' 2) ^ 2) * pderiv4 2 f w' + 2 * w' 2 * f w') z :=
      (h1y_d.fun_mul hd_fy).fun_add ((hdy.const_mul 2).fun_mul hdf)
    rw [pderiv4_add (differentiableAt_fun_div4 hN1 (hdM.const_mul 2) h2M)
      (differentiableAt_fun_div4 (hQ1.fun_mul hQ2) ((hdM.const_mul 2).fun_mul hdf) h2Mf) 2,
      pderiv4_div hN1 (hdM.const_mul 2) h2M 2,
      pderiv4_mul h1y_d (hP1.fun_add hP2) 2, h1my2_2,
      pderiv4_add hP1 hP2 2,
      pderiv4_mul (hdf.fun_mul (hdw.fun_pow 2)) hd_fy 2, pderiv4_mul hdf (hdw.fun_pow 2) 2,
      pderiv4_sq hdw 2,
      pderiv4_mul (((hdf.fun_pow 2).const_mul 2).fun_mul hdw) hd_wy 2,
      pderiv4_mul ((hdf.fun_pow 2).const_mul 2) hdw 2, pderiv4_const_mul (hdf.fun_pow 2) 2 2,
      pderiv4_sq hdf 2, pderiv4_const_mul hdM 2 2,
      pderiv4_div (hQ1.fun_mul hQ2) ((hdM.const_mul 2).fun_mul hdf) h2Mf 2,
      pderiv4_mul hQ1 hQ2 2,
      pderiv4_mul (hdr.fun_pow 2) h1y_d 2, hdr2_2, h1my2_2,
      pderiv4_add (h1y_d.fun_mul hd_fy) ((hdy.const_mul 2).fun_mul hdf) 2,
      pderiv4_mul h1y_d hd_fy 2, h1my2_2,
      pderiv4_mul (hdy.const_mul 2) hdf 2, pderiv4_const_mul hdy 2 2, hdy_2,
      pderiv4_mul (hdM.const_mul 2) hdf 2, pderiv4_const_mul hdM 2 2]
    ring
  have heq : ricci4 (weylPapapetrouMetric4 f w M) z 3 3 =
      (((w z) ^ 2 * (f z) ^ 2 + (z 1) ^ 2 * (1 - (z 2) ^ 2)) * wpErnstF f w z +
        2 * w z * (f z) ^ 2 * (z 1) ^ 2 * (1 - (z 2) ^ 2) * wpErnstW f w z) /
        (2 * M z * (f z) ^ 2 * (z 1) ^ 2 * (1 - (z 2) ^ 2)) := by
    rw [hric_decomp 3 3, hp1_G1_33, hp2_G2_33, htr_m3 3]
    simp only [Fin.sum_univ_four]
    simp only [wpChristoffel, wpChristoffelVal, wpErnstF, wpErnstW]
    field_simp [hr, hy, hfz, hMz]; ring
  rw [heq, hEf, hEw]; simp

private lemma pderiv4_wpLog {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) :
    DifferentiableAt ℝ (wpLogR f M) z ∧
    DifferentiableAt ℝ (wpLogY f M) z ∧
    pderiv4 1 (wpLogR f M) z =
      (pderiv4 1 (pderiv4 1 M) z * M z - (pderiv4 1 M z) ^ 2) / (M z) ^ 2 -
      (pderiv4 1 (pderiv4 1 f) z * f z - (pderiv4 1 f z) ^ 2) / (f z) ^ 2 ∧
    pderiv4 2 (wpLogY f M) z =
      (pderiv4 2 (pderiv4 2 M) z * M z - (pderiv4 2 M z) ^ 2) / (M z) ^ 2 -
      (pderiv4 2 (pderiv4 2 f) z * f z - (pderiv4 2 f z) ^ 2) / (f z) ^ 2 ∧
    pderiv4 1 (wpLogY f M) z = pderiv4 2 (wpLogR f M) z := by
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have hcdf_at : ContDiffAt ℝ (⊤ : ℕ∞) f z := hT.smooth_f.contDiffAt (hT.isOpen_V.mem_nhds hz)
  have hcdM_at : ContDiffAt ℝ (⊤ : ℕ∞) M z := hT.smooth_M.contDiffAt (hT.isOpen_V.mem_nhds hz)
  have hdf : DifferentiableAt ℝ f z := hcdf_at.differentiableAt (by simp)
  have hdM : DifferentiableAt ℝ M z := hcdM_at.differentiableAt (by simp)
  have hd_fr : DifferentiableAt ℝ (pderiv4 1 f) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_fy : DifferentiableAt ℝ (pderiv4 2 f) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_Mr : DifferentiableAt ℝ (pderiv4 1 M) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_M).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_My : DifferentiableAt ℝ (pderiv4 2 M) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V hT.smooth_M).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hf_comm : pderiv4 1 (pderiv4 2 f) z = pderiv4 2 (pderiv4 1 f) z :=
    pderiv4_comm 1 2 (hcdf_at.of_le (by simp))
  have hM_comm : pderiv4 1 (pderiv4 2 M) z = pderiv4 2 (pderiv4 1 M) z :=
    pderiv4_comm 1 2 (hcdM_at.of_le (by simp))
  refine ⟨(differentiableAt_fun_div4 hd_Mr hdM hMz).fun_sub
      (differentiableAt_fun_div4 hd_fr hdf hfz),
    (differentiableAt_fun_div4 hd_My hdM hMz).fun_sub
      (differentiableAt_fun_div4 hd_fy hdf hfz), ?_, ?_, ?_⟩
  · unfold wpLogR
    rw [pderiv4_sub (differentiableAt_fun_div4 hd_Mr hdM hMz)
        (differentiableAt_fun_div4 hd_fr hdf hfz) 1,
      pderiv4_div hd_Mr hdM hMz 1, pderiv4_div hd_fr hdf hfz 1]
    ring
  · unfold wpLogY
    rw [pderiv4_sub (differentiableAt_fun_div4 hd_My hdM hMz)
        (differentiableAt_fun_div4 hd_fy hdf hfz) 2,
      pderiv4_div hd_My hdM hMz 2, pderiv4_div hd_fy hdf hfz 2]
    ring
  · unfold wpLogR wpLogY
    rw [pderiv4_sub (differentiableAt_fun_div4 hd_My hdM hMz)
        (differentiableAt_fun_div4 hd_fy hdf hfz) 1,
      pderiv4_sub (differentiableAt_fun_div4 hd_Mr hdM hMz)
        (differentiableAt_fun_div4 hd_fr hdf hfz) 2,
      pderiv4_div hd_My hdM hMz 1, pderiv4_div hd_fy hdf hfz 1,
      pderiv4_div hd_Mr hdM hMz 2, pderiv4_div hd_fr hdf hfz 2,
      hf_comm, hM_comm]
    ring

private lemma ricci4_wp_12_21 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (hQ12 : wpQuad12 f w M z = 0) :
    ricci4 (weylPapapetrouMetric4 f w M) z 1 2 = 0 ∧
    ricci4 (weylPapapetrouMetric4 f w M) z 2 1 = 0 := by
  rcases ricci4_wp_decomp_and_trace hT hz with ⟨hric_decomp, _, _, _, _, _, htr_21, htr_12, _⟩
  rcases pderiv4_wpLog hT hz with ⟨hd_Lr, hd_Ly, _, _, hp1_Ly⟩
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have hp1_G1_12 : pderiv4 1 (fun w' => wpChristoffel f w M w' 1 1 2) z =
      pderiv4 1 (wpLogY f M) z / 2 := by
    change pderiv4 1 (fun w' => wpLogY f M w' / 2) z = _
    have heq : (fun w' : Vec4 => wpLogY f M w' / 2) =
        fun w' => (1 / 2 : ℝ) * wpLogY f M w' := by ext; ring
    rw [heq, pderiv4_const_mul hd_Ly (1 / 2) 1]; ring
  have hp2_G2_12 : pderiv4 2 (fun w' => wpChristoffel f w M w' 2 1 2) z =
      pderiv4 2 (wpLogR f M) z / 2 := by
    change pderiv4 2 (fun w' => wpLogR f M w' / 2) z = _
    have heq : (fun w' : Vec4 => wpLogR f M w' / 2) =
        fun w' => (1 / 2 : ℝ) * wpLogR f M w' := by ext; ring
    rw [heq, pderiv4_const_mul hd_Lr (1 / 2) 2]; ring
  have hp1_G1_21 : pderiv4 1 (fun w' => wpChristoffel f w M w' 1 2 1) z =
      pderiv4 1 (wpLogY f M) z / 2 := hp1_G1_12
  have hp2_G2_21 : pderiv4 2 (fun w' => wpChristoffel f w M w' 2 2 1) z =
      pderiv4 2 (wpLogR f M) z / 2 := hp2_G2_12
  refine ⟨?_, ?_⟩
  · have heq : ricci4 (weylPapapetrouMetric4 f w M) z 1 2 =
        wpQuad12 f w M z / (2 * (z 1) ^ 2 * (1 - (z 2) ^ 2) * M z * (f z) ^ 2) := by
      rw [hric_decomp 1 2, hp1_G1_21, hp2_G2_21, htr_21, hp1_Ly]
      simp only [Fin.sum_univ_four]
      simp only [wpChristoffel, wpChristoffelVal, wpQuad12]
      field_simp [hr, hy, hfz, hMz]; ring
    rw [heq, hQ12, zero_div]
  · have heq : ricci4 (weylPapapetrouMetric4 f w M) z 2 1 =
        wpQuad12 f w M z / (2 * (z 1) ^ 2 * (1 - (z 2) ^ 2) * M z * (f z) ^ 2) := by
      rw [hric_decomp 2 1, hp1_G1_12, hp2_G2_12, htr_12, hp1_Ly]
      simp only [Fin.sum_univ_four]
      simp only [wpChristoffel, wpChristoffelVal, wpQuad12]
      field_simp [hr, hy, hfz, hMz]; ring
    rw [heq, hQ12, zero_div]

private lemma ricci4_wp_11 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (hEf : wpErnstF f w z = 0)
    (hQdiff : wpQuadDiff f w M z = 0)
    (hQsum : wpQuadSum f w M z = 0) :
    ricci4 (weylPapapetrouMetric4 f w M) z 1 1 = 0 := by
  rcases ricci4_wp_decomp_and_trace hT hz with ⟨hric_decomp, _, _, _, _, htr_11, _, _, _⟩
  rcases pderiv4_wpLog hT hz with ⟨hd_Lr, hd_Ly, hp1_Lr, hp2_Ly, _⟩
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have h2r2 : 2 * (z 1) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)
  have hdr : DifferentiableAt ℝ (fun w' : Vec4 => w' 1) z := differentiableAt_coord4 1 z
  have hdy : DifferentiableAt ℝ (fun w' : Vec4 => w' 2) z := differentiableAt_coord4 2 z
  have hdr_1 : pderiv4 1 (fun w' : Vec4 => w' 1) z = 1 := by rw [pderiv4_coord 1 1 z]; simp
  have hdr_2 : pderiv4 2 (fun w' : Vec4 => w' 1) z = 0 := by rw [pderiv4_coord 2 1 z]; simp
  have hdy_2 : pderiv4 2 (fun w' : Vec4 => w' 2) z = 1 := by rw [pderiv4_coord 2 2 z]; simp
  have h1my2_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, hdy_2]; ring
  have hp1_G1_11 : pderiv4 1 (fun w' => wpChristoffel f w M w' 1 1 1) z =
      pderiv4 1 (wpLogR f M) z / 2 + 1 / (z 1) ^ 2 := by
    change pderiv4 1 (fun w' => wpLogR f M w' / 2 - 1 / w' 1) z = _
    have heq : (fun w' : Vec4 => wpLogR f M w' / 2 - 1 / w' 1) =
        fun w' => (1 / 2 : ℝ) * wpLogR f M w' - (1 : ℝ) / w' 1 := by ext; ring
    rw [heq, pderiv4_sub (hd_Lr.const_mul _)
        (differentiableAt_fun_div4 (differentiableAt_const 1) hdr hr) 1,
      pderiv4_const_mul hd_Lr (1 / 2) 1,
      pderiv4_div (differentiableAt_const 1) hdr hr 1, pderiv4_const, hdr_1]
    ring
  have hp2_G2_11 : pderiv4 2 (fun w' => wpChristoffel f w M w' 2 1 1) z =
      ((2 * z 2 * wpLogY f M z - (1 - (z 2) ^ 2) * pderiv4 2 (wpLogY f M) z) *
        (2 * (z 1) ^ 2)) / (2 * (z 1) ^ 2) ^ 2 := by
    change pderiv4 2 (fun w' => (-(1 - (w' 2) ^ 2) * wpLogY f M w') / (2 * (w' 1) ^ 2)) z = _
    have h1y_d : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
      (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
    have hdr2_2 : pderiv4 2 (fun w' : Vec4 => (w' 1) ^ 2) z = 0 := by
      rw [pderiv4_sq hdr 2, hdr_2]; ring
    rw [pderiv4_div (h1y_d.fun_neg.fun_mul hd_Ly) ((hdr.fun_pow 2).const_mul 2) h2r2 2,
      pderiv4_mul h1y_d.fun_neg hd_Ly 2, pderiv4_neg 2, h1my2_2,
      pderiv4_const_mul (hdr.fun_pow 2) 2 2, hdr2_2]
    ring
  have heq : ricci4 (weylPapapetrouMetric4 f w M) z 1 1 =
      (2 * (M z) ^ 2 * wpErnstF f w z - M z * wpQuadDiff f w M z - wpQuadSum f w M z) /
        (4 * (z 1) ^ 4 * (1 - (z 2) ^ 2) * (M z) ^ 2 * (f z) ^ 2) := by
    rw [hric_decomp 1 1, hp1_G1_11, hp2_G2_11, htr_11, hp1_Lr, hp2_Ly]
    simp only [Fin.sum_univ_four]
    simp only [wpChristoffel, wpChristoffelVal, wpLogY, wpErnstF, wpQuadDiff, wpQuadSum]
    field_simp [hr, hy, hfz, hMz]; ring
  rw [heq, hEf, hQdiff, hQsum]; simp

private lemma ricci4_wp_22 {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (hEf : wpErnstF f w z = 0)
    (hQdiff : wpQuadDiff f w M z = 0)
    (hQsum : wpQuadSum f w M z = 0) :
    ricci4 (weylPapapetrouMetric4 f w M) z 2 2 = 0 := by
  rcases ricci4_wp_decomp_and_trace hT hz with ⟨hric_decomp, _, _, _, _, _, _, _, htr_22⟩
  rcases pderiv4_wpLog hT hz with ⟨hd_Lr, hd_Ly, hp1_Lr, hp2_Ly, _⟩
  have hr : z 1 ≠ 0 := hT.r_ne z hz
  have hy : 1 - (z 2) ^ 2 ≠ 0 := hT.one_sub_y_sq_ne hz
  have hfz : f z ≠ 0 := hT.f_ne z hz
  have hMz : M z ≠ 0 := hT.M_ne z hz
  have h2y : 2 * (1 - (z 2) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hy
  have hdr : DifferentiableAt ℝ (fun w' : Vec4 => w' 1) z := differentiableAt_coord4 1 z
  have hdy : DifferentiableAt ℝ (fun w' : Vec4 => w' 2) z := differentiableAt_coord4 2 z
  have hdr_1 : pderiv4 1 (fun w' : Vec4 => w' 1) z = 1 := by rw [pderiv4_coord 1 1 z]; simp
  have hdy_1 : pderiv4 1 (fun w' : Vec4 => w' 2) z = 0 := by rw [pderiv4_coord 1 2 z]; simp
  have hdy_2 : pderiv4 2 (fun w' : Vec4 => w' 2) z = 1 := by rw [pderiv4_coord 2 2 z]; simp
  have hdr2_1 : pderiv4 1 (fun w' : Vec4 => (w' 1) ^ 2) z = 2 * z 1 := by
    rw [pderiv4_sq hdr 1, hdr_1]; ring
  have h1my2_1 : pderiv4 1 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = 0 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 1, pderiv4_const,
      pderiv4_sq hdy 1, hdy_1]; ring
  have h1my2_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, hdy_2]; ring
  have hp1_G1_22 : pderiv4 1 (fun w' => wpChristoffel f w M w' 1 2 2) z =
      ((-2 * z 1 * wpLogR f M z - (z 1) ^ 2 * pderiv4 1 (wpLogR f M) z) *
        (2 * (1 - (z 2) ^ 2))) / (2 * (1 - (z 2) ^ 2)) ^ 2 := by
    change pderiv4 1 (fun w' => (-(w' 1) ^ 2 * wpLogR f M w') / (2 * (1 - (w' 2) ^ 2))) z = _
    rw [pderiv4_div ((hdr.fun_pow 2).fun_neg.fun_mul hd_Lr)
      (((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)).const_mul 2) h2y 1,
      pderiv4_mul (hdr.fun_pow 2).fun_neg hd_Lr 1, pderiv4_neg 1, hdr2_1,
      pderiv4_const_mul ((differentiableAt_const 1).fun_sub (hdy.fun_pow 2)) 2 1, h1my2_1]
    ring
  have hp2_G2_22 : pderiv4 2 (fun w' => wpChristoffel f w M w' 2 2 2) z =
      pderiv4 2 (wpLogY f M) z / 2 + (1 + (z 2) ^ 2) / (1 - (z 2) ^ 2) ^ 2 := by
    change pderiv4 2 (fun w' => wpLogY f M w' / 2 + w' 2 / (1 - (w' 2) ^ 2)) z = _
    have h1y_d : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
      (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
    have heq : (fun w' : Vec4 => wpLogY f M w' / 2 + w' 2 / (1 - (w' 2) ^ 2)) =
        fun w' => (1 / 2 : ℝ) * wpLogY f M w' + w' 2 / (1 - (w' 2) ^ 2) := by ext; ring
    rw [heq, pderiv4_add (hd_Ly.const_mul _) (differentiableAt_fun_div4 hdy h1y_d hy) 2,
      pderiv4_const_mul hd_Ly (1 / 2) 2, pderiv4_div hdy h1y_d hy 2, hdy_2, h1my2_2]
    ring
  have heq : ricci4 (weylPapapetrouMetric4 f w M) z 2 2 =
      (2 * (M z) ^ 2 * wpErnstF f w z + M z * wpQuadDiff f w M z - wpQuadSum f w M z) /
        (4 * (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (M z) ^ 2 * (f z) ^ 2) := by
    rw [hric_decomp 2 2, hp1_G1_22, hp2_G2_22, htr_22, hp1_Lr, hp2_Ly]
    simp only [Fin.sum_univ_four]
    simp only [wpChristoffel, wpChristoffelVal, wpLogR, wpErnstF, wpQuadDiff, wpQuadSum]
    field_simp [hr, hy, hfz, hMz]; ring
  rw [heq, hEf, hQdiff, hQsum]; simp

private lemma wpChristoffel_pderiv4_off_zero (f w M : Vec4 → ℝ) (z : Vec4)
    (α s a b : Fin 4)
    (h : (s = 1 ∨ s = 2) ∧
      (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0 ∨
       a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1 ∨ a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2)) :
    pderiv4 α (fun w' => wpChristoffel f w M w' s a b) z = 0 := by
  rcases h with ⟨hs, hab⟩
  rcases hs with rfl | rfl <;>
  (rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact pderiv4_const α 0 z)

private lemma wpChristoffelVal_quad_off_a (r y fv fr fy wv wr wy Mv Mr My : ℝ)
    (μ ν : Fin 4) (h : μ = 0 ∧ ν = 1 ∨ μ = 0 ∧ ν = 2) :
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      (wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ σ lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam ν μ -
       wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ ν lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam σ μ) = 0 := by
  simp only [Fin.sum_univ_four]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [wpChristoffelVal]; ring)

private lemma wpChristoffelVal_quad_off_b (r y fv fr fy wv wr wy Mv Mr My : ℝ)
    (μ ν : Fin 4) (h : μ = 3 ∧ ν = 1 ∨ μ = 3 ∧ ν = 2) :
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      (wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ σ lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam ν μ -
       wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ ν lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam σ μ) = 0 := by
  simp only [Fin.sum_univ_four]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [wpChristoffelVal]; ring)

private lemma wpChristoffelVal_quad_off_c (r y fv fr fy wv wr wy Mv Mr My : ℝ)
    (μ ν : Fin 4) (h : μ = 1 ∧ ν = 0 ∨ μ = 1 ∧ ν = 3) :
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      (wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ σ lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam ν μ -
       wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ ν lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam σ μ) = 0 := by
  simp only [Fin.sum_univ_four]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [wpChristoffelVal]; ring)

private lemma wpChristoffelVal_quad_off_d (r y fv fr fy wv wr wy Mv Mr My : ℝ)
    (μ ν : Fin 4) (h : μ = 2 ∧ ν = 0 ∨ μ = 2 ∧ ν = 3) :
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      (wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ σ lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam ν μ -
       wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ ν lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam σ μ) = 0 := by
  simp only [Fin.sum_univ_four]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [wpChristoffelVal]; ring)

private lemma wpChristoffelVal_quad_off_zero (r y fv fr fy wv wr wy Mv Mr My : ℝ)
    (μ ν : Fin 4)
    (h : μ = 0 ∧ ν = 1 ∨ μ = 0 ∧ ν = 2 ∨ μ = 3 ∧ ν = 1 ∨ μ = 3 ∧ ν = 2 ∨
         μ = 1 ∧ ν = 0 ∨ μ = 1 ∧ ν = 3 ∨ μ = 2 ∧ ν = 0 ∨ μ = 2 ∧ ν = 3) :
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      (wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ σ lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam ν μ -
       wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My σ ν lam *
         wpChristoffelVal r y fv fr fy wv wr wy Mv Mr My lam σ μ) = 0 := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact wpChristoffelVal_quad_off_a r y fv fr fy wv wr wy Mv Mr My μ ν (Or.inl h1)
  · exact wpChristoffelVal_quad_off_a r y fv fr fy wv wr wy Mv Mr My μ ν (Or.inr h2)
  · exact wpChristoffelVal_quad_off_b r y fv fr fy wv wr wy Mv Mr My μ ν (Or.inl h3)
  · exact wpChristoffelVal_quad_off_b r y fv fr fy wv wr wy Mv Mr My μ ν (Or.inr h4)
  · exact wpChristoffelVal_quad_off_c r y fv fr fy wv wr wy Mv Mr My μ ν (Or.inl h5)
  · exact wpChristoffelVal_quad_off_c r y fv fr fy wv wr wy Mv Mr My μ ν (Or.inr h6)
  · exact wpChristoffelVal_quad_off_d r y fv fr fy wv wr wy Mv Mr My μ ν h7

private lemma ricci4_wp_off_all {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V) :
    ricci4 (weylPapapetrouMetric4 f w M) z 0 1 = 0 ∧
    ricci4 (weylPapapetrouMetric4 f w M) z 0 2 = 0 ∧
    ricci4 (weylPapapetrouMetric4 f w M) z 3 1 = 0 ∧
    ricci4 (weylPapapetrouMetric4 f w M) z 3 2 = 0 ∧
    ricci4 (weylPapapetrouMetric4 f w M) z 1 0 = 0 ∧
    ricci4 (weylPapapetrouMetric4 f w M) z 1 3 = 0 ∧
    ricci4 (weylPapapetrouMetric4 f w M) z 2 0 = 0 ∧
    ricci4 (weylPapapetrouMetric4 f w M) z 2 3 = 0 := by
  rcases ricci4_wp_decomp_and_trace hT hz with
    ⟨hric_decomp, htr_d0, htr_d3, htr_m0, htr_m3, _, _, _, _⟩
  have hq : ∀ μ ν : Fin 4,
      (μ = 0 ∧ ν = 1 ∨ μ = 0 ∧ ν = 2 ∨ μ = 3 ∧ ν = 1 ∨ μ = 3 ∧ ν = 2 ∨
       μ = 1 ∧ ν = 0 ∨ μ = 1 ∧ ν = 3 ∨ μ = 2 ∧ ν = 0 ∨ μ = 2 ∧ ν = 3) →
      ∑ σ : Fin 4, ∑ lam : Fin 4,
        (wpChristoffel f w M z σ σ lam * wpChristoffel f w M z lam ν μ -
         wpChristoffel f w M z σ ν lam * wpChristoffel f w M z lam σ μ) = 0 :=
    fun μ ν h => wpChristoffelVal_quad_off_zero (z 1) (z 2)
      (f z) (pderiv4 1 f z) (pderiv4 2 f z)
      (w z) (pderiv4 1 w z) (pderiv4 2 w z)
      (M z) (pderiv4 1 M z) (pderiv4 2 M z) μ ν h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hric_decomp 0 1, wpChristoffel_pderiv4_off_zero f w M z 1 1 1 0 (by simp),
      wpChristoffel_pderiv4_off_zero f w M z 2 2 1 0 (by simp), htr_m0 1, hq 0 1 (by simp)]; ring
  · rw [hric_decomp 0 2, wpChristoffel_pderiv4_off_zero f w M z 1 1 2 0 (by simp),
      wpChristoffel_pderiv4_off_zero f w M z 2 2 2 0 (by simp), htr_m0 2, hq 0 2 (by simp)]; ring
  · rw [hric_decomp 3 1, wpChristoffel_pderiv4_off_zero f w M z 1 1 1 3 (by simp),
      wpChristoffel_pderiv4_off_zero f w M z 2 2 1 3 (by simp), htr_m3 1, hq 3 1 (by simp)]; ring
  · rw [hric_decomp 3 2, wpChristoffel_pderiv4_off_zero f w M z 1 1 2 3 (by simp),
      wpChristoffel_pderiv4_off_zero f w M z 2 2 2 3 (by simp), htr_m3 2, hq 3 2 (by simp)]; ring
  · rw [hric_decomp 1 0, wpChristoffel_pderiv4_off_zero f w M z 1 1 0 1 (by simp),
      wpChristoffel_pderiv4_off_zero f w M z 2 2 0 1 (by simp), htr_d0 1, hq 1 0 (by simp)]; ring
  · rw [hric_decomp 1 3, wpChristoffel_pderiv4_off_zero f w M z 1 1 3 1 (by simp),
      wpChristoffel_pderiv4_off_zero f w M z 2 2 3 1 (by simp), htr_d3 1, hq 1 3 (by simp)]; ring
  · rw [hric_decomp 2 0, wpChristoffel_pderiv4_off_zero f w M z 1 1 0 2 (by simp),
      wpChristoffel_pderiv4_off_zero f w M z 2 2 0 2 (by simp), htr_d0 2, hq 2 0 (by simp)]; ring
  · rw [hric_decomp 2 3, wpChristoffel_pderiv4_off_zero f w M z 1 1 3 2 (by simp),
      wpChristoffel_pderiv4_off_zero f w M z 2 2 3 2 (by simp), htr_d3 2, hq 2 3 (by simp)]; ring

/-- Stage 1 General Weyl–Papapetrou 4D Ricci Vanishing Theorem: if `(f, w, M)` is a smooth
`(r, y)`-only Weyl–Papapetrou triple on `V` satisfying the 5 Ernst/twist/quadrature scalar PDEs at
`z ∈ V`, then all 16 components of `ricci4 (weylPapapetrouMetric4 f w M) z` vanish. -/
theorem ricci4_weylPapapetrou_eq_zero {f w M : Vec4 → ℝ} {V : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M V) {z : Vec4} (hz : z ∈ V)
    (hEf : wpErnstF f w z = 0)
    (hEw : wpErnstW f w z = 0)
    (hQ12 : wpQuad12 f w M z = 0)
    (hQdiff : wpQuadDiff f w M z = 0)
    (hQsum : wpQuadSum f w M z = 0) :
    ∀ μ ν : Fin 4, ricci4 (weylPapapetrouMetric4 f w M) z μ ν = 0 := by
  have hR00 := ricci4_wp_00 hT hz hEf
  have hR03 := ricci4_wp_03 hT hz hEf hEw
  have hR30 := ricci4_wp_30 hT hz hEf hEw
  have hR33 := ricci4_wp_33 hT hz hEf hEw
  rcases ricci4_wp_12_21 hT hz hQ12 with ⟨hR12, hR21⟩
  have hR11 := ricci4_wp_11 hT hz hEf hQdiff hQsum
  have hR22 := ricci4_wp_22 hT hz hEf hQdiff hQsum
  rcases ricci4_wp_off_all hT hz with ⟨hR01, hR02, hR31, hR32, hR10, hR13, hR20, hR23⟩
  intro μ ν; revert μ ν
  exact forall_fin4
    (forall_fin4 hR00 hR01 hR02 hR03)
    (forall_fin4 hR10 hR11 hR12 hR13)
    (forall_fin4 hR20 hR21 hR22 hR23)
    (forall_fin4 hR30 hR31 hR32 hR33)

end TruthMines.BlackHoleUniqueness
