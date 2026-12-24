import TruthMines.BoussinesqPlaneBlowup.CentreData

/-!
# Relative flows at the centre

For the flow `F` at the centre and a time `T`, the relative flow `F (T + u) F(T)⁻¹` is again a path of
matrices which starts at the identity. We compare the stretched vector `F n^⊥` of a wave, the flow with this
wave added, and the covector of the next layer, all written in the relative flow.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup

open Ray

/-! ### Algebra of relative matrices -/

section Algebra

variable {n : Fin 2 → ℝ} {A B M : Fin 2 → Fin 2 → ℝ}

theorem relMat_zero (A B : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    relMat A B i 0 = A i 0 * B 1 1 - A i 1 * B 1 0 := ite_eq_left rfl

theorem relMat_one (A B : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    relMat A B i 1 = A i 1 * B 0 0 - A i 0 * B 0 1 := ite_eq_right one_ne_zero

theorem det_relMat (hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) (hB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1) :
    relMat A B 0 0 * relMat A B 1 1 - relMat A B 0 1 * relMat A B 1 0 = 1 := by
  simp only [relMat_zero, relMat_one]
  linear_combination (B 0 0 * B 1 1 - B 0 1 * B 1 0) * hA + hB

/-- `(A M⁻¹) (B M⁻¹)⁻¹ = A B⁻¹`. -/
theorem relMat_relMat (hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) (i j : Fin 2) :
    relMat (relMat A M) (relMat B M) i j = relMat A B i j := by
  fin_cases j
  · simp only [Fin.zero_eta, relMat_zero, relMat_one]
    linear_combination (A i 0 * B 1 1 - A i 1 * B 1 0) * hM
  · simp only [Fin.mk_one, relMat_zero, relMat_one]
    linear_combination (A i 1 * B 0 0 - A i 0 * B 0 1) * hM

/-- `A n^⊥ = (A M⁻¹) (M n^⊥)`. -/
theorem stretch_eq (n : Fin 2 → ℝ) (hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1)
    (A : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    stretch n A i = relMat A M i 0 * stretch n M 0 + relMat A M i 1 * stretch n M 1 := by
  simp only [stretch, relMat_zero, relMat_one]
  linear_combination (-(A i 0 * -n 1 + A i 1 * n 0)) * hM

/-- The label covector is recovered from the stretched vector. -/
theorem covector_eq (hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) :
    n 0 = stretch n M 1 * M 0 0 - stretch n M 0 * M 1 0 ∧
      n 1 = stretch n M 1 * M 0 1 - stretch n M 0 * M 1 1 := by
  simp only [stretch]
  exact ⟨by linear_combination (-n 0) * hM, by linear_combination (-n 1) * hM⟩

/-- A rank-one change in the direction `n`, relative to the flow with a wave added. -/
theorem relMat_rank_one (A M : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) (c : ℝ) (i : Fin 2) :
    relMat (fun i j => A i j + v i * n j) (waved n c M) i 0 =
        relMat A M i 0 + (v i - c * stretch n A i) * stretch n M 1 ∧
      relMat (fun i j => A i j + v i * n j) (waved n c M) i 1 =
        relMat A M i 1 - (v i - c * stretch n A i) * stretch n M 0 := by
  simp only [relMat_zero, relMat_one, waved, stretch]
  constructor <;> ring

end Algebra

/-! ### The covector of the next layer

The next layer is a wave with covector `n`, seen at a time at which its stretched vector is
`ℓ (√(1-δ²), -δ)`. -/

section Layer

variable {n : Fin 2 → ℝ} {M : Fin 2 → Fin 2 → ℝ} {δ ℓ : ℝ}
  (hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) (h0 : stretch n M 0 = ℓ * √(1 - δ ^ 2))
  (h1 : stretch n M 1 = -(ℓ * δ))
include hM h0 h1

theorem perp_relMat (A : Fin 2 → Fin 2 → ℝ) (i : Fin 2) : ℓ * perp δ (relMat A M) i = -stretch n A i := by
  rw [stretch_eq n hM A i, h0, h1, perp]; ring

theorem cov₁_relMat (A : Fin 2 → Fin 2 → ℝ) : ℓ * cov₁ δ (relMat A M) = -stretch n A 1 := by
  rw [stretch_eq n hM A 1, h0, h1, cov₁]; ring

theorem cov₂_relMat (A : Fin 2 → Fin 2 → ℝ) : ℓ * cov₂ δ (relMat A M) = stretch n A 0 := by
  rw [stretch_eq n hM A 0, h0, h1, cov₂]; ring

theorem cov_sq_relMat (A : Fin 2 → Fin 2 → ℝ) :
    ℓ ^ 2 * (cov₁ δ (relMat A M) ^ 2 + cov₂ δ (relMat A M) ^ 2) =
      stretch n A 0 ^ 2 + stretch n A 1 ^ 2 := by
  have e1 := cov₁_relMat hM h0 h1 A
  have e2 := cov₂_relMat hM h0 h1 A
  linear_combination (ℓ * cov₁ δ (relMat A M) - stretch n A 1) * e1 +
    (ℓ * cov₂ δ (relMat A M) + stretch n A 0) * e2

theorem relMat_waved (A : Fin 2 → Fin 2 → ℝ) (c c₀ : ℝ) (i j : Fin 2) :
    relMat (waved n c A) (waved n c₀ M) i j = sheared δ (ℓ ^ 2 * (c - c₀)) (relMat A M) i j := by
  have e := perp_relMat hM h0 h1 A i
  obtain ⟨r0, r1⟩ := relMat_rank_one (n := n) A M (fun i => c * stretch n A i) c₀ i
  fin_cases j
  · refine Eq.trans r0 ?_
    simp only [sheared, h1, Fin.zero_eta, Matrix.cons_val_zero]
    linear_combination (-(ℓ * δ * (c - c₀))) * e
  · refine Eq.trans r1 ?_
    simp only [sheared, h0, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-(ℓ * √(1 - δ ^ 2) * (c - c₀))) * e

theorem relMat_waved' (A A' : Fin 2 → Fin 2 → ℝ) (c c₀ c' : ℝ) (i j : Fin 2) :
    relMat (waved' n c c' A A') (waved n c₀ M) i j =
      sheared' δ (ℓ ^ 2 * (c - c₀)) (ℓ ^ 2 * c') (relMat A M) (relMat A' M) i j := by
  have e := perp_relMat hM h0 h1 A i
  have e' := perp_relMat hM h0 h1 A' i
  obtain ⟨r0, r1⟩ := relMat_rank_one (n := n) A' M (fun i => c' * stretch n A i + c * stretch n A' i) c₀ i
  fin_cases j
  · refine Eq.trans r0 ?_
    simp only [sheared', h1, Fin.zero_eta, Matrix.cons_val_zero]
    linear_combination (-(ℓ * δ * c')) * e + (-(ℓ * δ * (c - c₀))) * e'
  · refine Eq.trans r1 ?_
    simp only [sheared', h0, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-(ℓ * √(1 - δ ^ 2) * c')) * e + (-(ℓ * √(1 - δ ^ 2) * (c - c₀))) * e'

theorem relMat_waved'' (A A' A'' : Fin 2 → Fin 2 → ℝ) (c c₀ c' c'' : ℝ) (i j : Fin 2) :
    relMat (waved'' n c c' c'' A A' A'') (waved n c₀ M) i j =
      sheared'' δ (ℓ ^ 2 * (c - c₀)) (ℓ ^ 2 * c') (ℓ ^ 2 * c'') (relMat A M) (relMat A' M)
        (relMat A'' M) i j := by
  have e := perp_relMat hM h0 h1 A i
  have e' := perp_relMat hM h0 h1 A' i
  have e'' := perp_relMat hM h0 h1 A'' i
  obtain ⟨r0, r1⟩ := relMat_rank_one (n := n) A'' M
    (fun i => c'' * stretch n A i + 2 * c' * stretch n A' i + c * stretch n A'' i) c₀ i
  fin_cases j
  · refine Eq.trans r0 ?_
    simp only [sheared'', h1, Fin.zero_eta, Matrix.cons_val_zero]
    linear_combination (-(ℓ * δ * c'')) * e + (-(ℓ * δ * (2 * c'))) * e' +
      (-(ℓ * δ * (c - c₀))) * e''
  · refine Eq.trans r1 ?_
    simp only [sheared'', h0, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-(ℓ * √(1 - δ ^ 2) * c'')) * e + (-(ℓ * √(1 - δ ^ 2) * (2 * c'))) * e' +
      (-(ℓ * √(1 - δ ^ 2) * (c - c₀))) * e''

end Layer

/-! ### Shift of time -/

theorem shift_deriv {f : ℝ → ℝ} {f' T τ u : ℝ} (hT : 0 ≤ T)
    (h : HasDerivWithinAt f f' (Icc 0 τ) (T + u)) :
    HasDerivWithinAt (fun u => f (T + u)) f' (Icc 0 (τ - T)) u := by
  have h1 : HasDerivWithinAt (fun u => T + u) 1 (Icc 0 (τ - T)) u :=
    ((hasDerivAt_id u).const_add T).hasDerivWithinAt
  exact (HasDerivWithinAt.comp u h h1
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).congr_deriv (mul_one _)

theorem shift_mem {T τ u : ℝ} (hT : 0 ≤ T) (hu : u ∈ Icc 0 (τ - T)) : T + u ∈ Icc 0 τ :=
  ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The relative flow is a path which starts at the identity. -/
theorem isPath_relMat {τ T : ℝ} {F F' F'' : MatPath} (hF : IsPath τ F F' F'') (hT : 0 ≤ T)
    (hd : F T 0 0 * F T 1 1 - F T 0 1 * F T 1 0 = 1) :
    IsPath (τ - T) (fun u => relMat (F (T + u)) (F T)) (fun u => relMat (F' (T + u)) (F T))
      (fun u => relMat (F'' (T + u)) (F T)) := by
  refine ⟨fun s hs i j => ?_, fun s hs i j => ?_, fun i j => ?_⟩
  · have d := fun k => shift_deriv hT (hF.d1 _ (shift_mem hT hs) i k)
    fin_cases j
    · exact ((d 0).mul_const _).sub ((d 1).mul_const _)
    · exact ((d 1).mul_const _).sub ((d 0).mul_const _)
  · have d := fun k => shift_deriv hT (hF.d2 _ (shift_mem hT hs) i k)
    fin_cases j
    · exact ((d 0).mul_const _).sub ((d 1).mul_const _)
    · exact ((d 1).mul_const _).sub ((d 0).mul_const _)
  · fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, relMat_zero, relMat_one, add_zero] <;>
      (simp; linarith)

/-! ### Bounds -/

section Bounds

variable {n : Fin 2 → ℝ} {A B M : Fin 2 → Fin 2 → ℝ} {Λ : ℝ}

theorem abs_covector_le (hn : n 0 ^ 2 + n 1 ^ 2 = 1) (i : Fin 2) : |n i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  fin_cases i
  · change n 0 ^ 2 ≤ 1; linarith [sq_nonneg (n 1)]
  · change n 1 ^ 2 ≤ 1; linarith [sq_nonneg (n 0)]

theorem abs_stretch_le (hn : n 0 ^ 2 + n 1 ^ 2 = 1) (hA : ∀ i j, |A i j| ≤ Λ) (i : Fin 2) :
    |stretch n A i| ≤ 2 * Λ := by
  have h0 : 0 ≤ Λ := (abs_nonneg _).trans (hA 0 0)
  have h1 := abs_mul_le (hA i 0) (show |(-n 1)| ≤ 1 by rw [abs_neg]; exact abs_covector_le hn 1)
  have h2 := abs_mul_le (hA i 1) (abs_covector_le hn 0)
  exact (abs_add_le _ _).trans (by linarith)

theorem abs_buoyAt_le {g : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1) (hg : ∀ i, |g i| ≤ Λ) :
    |buoyAt g n| ≤ 2 * Λ := by
  have h1 := abs_mul_le (hg 0) (show |(-n 1)| ≤ 1 by rw [abs_neg]; exact abs_covector_le hn 1)
  have h2 := abs_mul_le (hg 1) (abs_covector_le hn 0)
  rw [buoyAt, abs_neg]
  exact (abs_add_le _ _).trans (by linarith)

theorem abs_relMat_le {a b : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : Fin 2) :
    |relMat A B i j| ≤ 2 * (a * b) := by
  fin_cases j
  · simp only [Fin.zero_eta, relMat_zero]
    exact (abs_sub _ _).trans (by linarith [abs_mul_le (hA i 0) (hB 1 1), abs_mul_le (hA i 1) (hB 1 0)])
  · simp only [Fin.mk_one, relMat_one]
    exact (abs_sub _ _).trans (by linarith [abs_mul_le (hA i 1) (hB 0 0), abs_mul_le (hA i 0) (hB 0 1)])

/-- The stretched vector of a unit covector is not small. -/
theorem le_stretch_sq (hn : n 0 ^ 2 + n 1 ^ 2 = 1) (hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1)
    (hA : ∀ i j, |M i j| ≤ Λ) :
    1 ≤ 4 * Λ ^ 2 * (stretch n M 0 ^ 2 + stretch n M 1 ^ 2) := by
  obtain ⟨e0, e1⟩ := covector_eq (n := n) hM
  have hs : ∀ i j, M i j ^ 2 ≤ Λ ^ 2 := fun i j => sq_le_sq' (abs_le.mp (hA i j)).1 (abs_le.mp (hA i j)).2
  have c : ∀ a b x y : ℝ, (a * x - b * y) ^ 2 ≤ (b ^ 2 + a ^ 2) * (x ^ 2 + y ^ 2) := fun a b x y => by
    nlinarith [sq_nonneg (a * y + b * x)]
  have h0 := c (stretch n M 1) (stretch n M 0) (M 0 0) (M 1 0)
  have h1 := c (stretch n M 1) (stretch n M 0) (M 0 1) (M 1 1)
  rw [← e0] at h0
  rw [← e1] at h1
  have hT : 0 ≤ stretch n M 0 ^ 2 + stretch n M 1 ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (hs 0 0) (hs 1 0)) hT
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (hs 0 1) (hs 1 1)) hT
  nlinarith

theorem stretch_sq_pos (hn : n 0 ^ 2 + n 1 ^ 2 = 1) (hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) :
    0 < stretch n M 0 ^ 2 + stretch n M 1 ^ 2 := by
  obtain ⟨e0, e1⟩ := covector_eq (n := n) hM
  by_contra! h
  have h0 : stretch n M 0 = 0 := by nlinarith [sq_nonneg (stretch n M 0), sq_nonneg (stretch n M 1)]
  have h1 : stretch n M 1 = 0 := by nlinarith [sq_nonneg (stretch n M 0), sq_nonneg (stretch n M 1)]
  rw [h0, h1] at e0 e1
  rw [e0, e1] at hn
  norm_num at hn

/-- Relative matrices of nearby matrices are close. -/
theorem abs_relMat_sub_le {A₀ B₀ : Fin 2 → Fin 2 → ℝ} {η b : ℝ} (hη : η ≤ 1) (hb : 1 ≤ b)
    (hA : ∀ i j, |A i j - A₀ i j| ≤ η) (hB : ∀ i j, |B i j - B₀ i j| ≤ η)
    (hA₀ : ∀ i j, |A₀ i j| ≤ b) (hB₀ : ∀ i j, |B₀ i j| ≤ b) (i j : Fin 2) :
    |relMat A B i j - relMat A₀ B₀ i j| ≤ 6 * b * η := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hA 0 0)
  have key : ∀ i j k l, |A i j * B k l - A₀ i j * B₀ k l| ≤ 3 * b * η := fun i j k l => by
    have hB1 : |B k l| ≤ 2 * b := by
      have h1 : |B k l| ≤ |B k l - B₀ k l| + |B₀ k l| := by
        simpa using abs_add_le (B k l - B₀ k l) (B₀ k l)
      linarith [hB k l, hB₀ k l]
    have e : A i j * B k l - A₀ i j * B₀ k l = (A i j - A₀ i j) * B k l + A₀ i j * (B k l - B₀ k l) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_mul_le (hA i j) hB1, abs_mul_le (hA₀ i j) (hB k l)]
  fin_cases j
  · simp only [Fin.zero_eta, relMat_zero]
    have e : A i 0 * B 1 1 - A i 1 * B 1 0 - (A₀ i 0 * B₀ 1 1 - A₀ i 1 * B₀ 1 0) =
      (A i 0 * B 1 1 - A₀ i 0 * B₀ 1 1) - (A i 1 * B 1 0 - A₀ i 1 * B₀ 1 0) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [key i 0 1 1, key i 1 1 0])
  · simp only [Fin.mk_one, relMat_one]
    have e : A i 1 * B 0 0 - A i 0 * B 0 1 - (A₀ i 1 * B₀ 0 0 - A₀ i 0 * B₀ 0 1) =
      (A i 1 * B 0 0 - A₀ i 1 * B₀ 0 0) - (A i 0 * B 0 1 - A₀ i 0 * B₀ 0 1) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [key i 1 0 0, key i 0 0 1])

end Bounds

end TruthMines.BoussinesqPlaneBlowup
