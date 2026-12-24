import TruthMines.BoussinesqPlaneBlowup.RayChoice

/-!
# Flows and waves of one stage

The flow of the next stage is close to `E (1 + c p̂^⊥ ⊗ p̂)`, where the amplitude `c` of the layer solves
a linear equation of second order. The wave which rides on it has the covector `(k₁, k₂) = cof(H) e₁`.
We translate both to the rescaled time.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-! ### Definitions -/

/-- The amplitude `c` of a layer of size `G` with feedback `σ₀`: `(|p|² c')' = -p₁ (G + σ₀ c)`, where
`p = cof(E) p̂`, with `c = c' = 0` at time zero. -/
structure IsAmplitude (δ G σ₀ L : ℝ) (E : MatPath) (c c' c'' : ℝ → ℝ) : Prop where
  zero : c 0 = 0
  zero' : c' 0 = 0
  d1 : ∀ s ∈ Icc 0 L, HasDerivWithinAt c (c' s) (Icc 0 L) s
  d2 : ∀ s ∈ Icc 0 L, HasDerivWithinAt c' (c'' s) (Icc 0 L) s
  eq : ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun s => (cov₁ δ (E s) ^ 2 + cov₂ δ (E s) ^ 2) * c' s)
    (-cov₁ δ (E s) * (G + σ₀ * c s)) (Icc 0 L) s

/-- `E p̂^⊥`, with `p̂^⊥ = (-√(1-δ²), δ)`. -/
noncomputable def perp (δ : ℝ) (E : Fin 2 → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  δ * E i 1 - √(1 - δ ^ 2) * E i 0

/-- The matrix `E (1 + c p̂^⊥ ⊗ p̂)`, with `p̂ = (δ, √(1-δ²))`. -/
noncomputable def sheared (δ c : ℝ) (E : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  E i j + c * perp δ E i * ![δ, √(1 - δ ^ 2)] j

/-- First derivative of `E (1 + c p̂^⊥ ⊗ p̂)`. -/
noncomputable def sheared' (δ c c' : ℝ) (E E' : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  E' i j + (c' * perp δ E i + c * perp δ E' i) * ![δ, √(1 - δ ^ 2)] j

/-- Second derivative of `E (1 + c p̂^⊥ ⊗ p̂)`. -/
noncomputable def sheared'' (δ c c' c'' : ℝ) (E E' E'' : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  E'' i j + (c'' * perp δ E i + 2 * c' * perp δ E' i + c * perp δ E'' i) * ![δ, √(1 - δ ^ 2)] j

/-- A flow which is close to `E (1 + c p̂^⊥ ⊗ p̂)`, with two derivatives. -/
structure IsNear (δ η L : ℝ) (E E' E'' : MatPath) (c c' c'' : ℝ → ℝ) (H H' H'' : MatPath) :
    Prop where
  path : IsPath L H H' H''
  n0 : ∀ s ∈ Icc 0 L, ∀ i j, |H s i j - sheared δ (c s) (E s) i j| ≤ η
  n1 : ∀ s ∈ Icc 0 L, ∀ i j, |H' s i j - sheared' δ (c s) (c' s) (E s) (E' s) i j| ≤ η
  n2 : ∀ s ∈ Icc 0 L, ∀ i j,
    |H'' s i j - sheared'' δ (c s) (c' s) (c'' s) (E s) (E' s) (E'' s) i j| ≤ η

/-- First component of the covector `cof(H) e₁` of the wave. -/
def k₁ (H : MatPath) (s : ℝ) : ℝ := H s 1 1

/-- Second component of the covector `cof(H) e₁` of the wave. -/
def k₂ (H : MatPath) (s : ℝ) : ℝ := -H s 0 1

/-- The amplitude `w` of a wave: `(|k|² w')' = β k₁ w`, with `w > 0` and `|k| w` nondecreasing. -/
structure IsWave (β L : ℝ) (H H' : MatPath) (w w' : ℝ → ℝ) : Prop where
  d1 : ∀ s ∈ Icc 0 L, HasDerivWithinAt w (w' s) (Icc 0 L) s
  eq : ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun s => (k₁ H s ^ 2 + k₂ H s ^ 2) * w' s)
    (β * k₁ H s * w s) (Icc 0 L) s
  zero : 0 ≤ w 0
  pos : ∀ s ∈ Ioc 0 L, 0 < w s
  mono : ∀ s ∈ Icc 0 L,
    0 ≤ (k₁ H s ^ 2 + k₂ H s ^ 2) * w' s + (k₁ H s * k₁ H' s + k₂ H s * k₂ H' s) * w s

/-- The size `G` of the layer for which `Ω / (δ² √G) = κ`. -/
noncomputable def size (δ Ω κ : ℝ) : ℝ := (Ω / (κ * δ ^ 2)) ^ 2

/-! ### The amplitude of a layer -/

section Amplitude

variable {δ G σ₀ L : ℝ} {E E' E'' : MatPath}

theorem IsPath.cont (hE : IsPath L E E' E'') (i j : Fin 2) :
    ContinuousOn (fun s => E s i j) (Icc 0 L) := fun s hs => (hE.d1 s hs i j).continuousWithinAt

theorem IsPath.dcov₁ (hE : IsPath L E E' E'') {s : ℝ} (hs : s ∈ Icc 0 L) :
    HasDerivWithinAt (fun s => cov₁ δ (E s)) (cov₁ δ (E' s)) (Icc 0 L) s :=
  ((hE.d1 s hs 1 1).mul_const δ).sub ((hE.d1 s hs 1 0).mul_const _)

theorem IsPath.dcov₂ (hE : IsPath L E E' E'') {s : ℝ} (hs : s ∈ Icc 0 L) :
    HasDerivWithinAt (fun s => cov₂ δ (E s)) (cov₂ δ (E' s)) (Icc 0 L) s :=
  ((hE.d1 s hs 0 0).mul_const _).sub ((hE.d1 s hs 0 1).mul_const δ)

/-- The covector of a layer does not vanish when the flow is area preserving. -/
theorem cov_pos (hδ : 0 < δ) {M : Fin 2 → Fin 2 → ℝ} (hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) :
    0 < cov₁ δ M ^ 2 + cov₂ δ M ^ 2 := by
  have e : M 0 0 * cov₁ δ M + M 1 0 * cov₂ δ M = δ := by
    simp only [cov₁, cov₂]; linear_combination δ * hM
  by_contra! hle
  have h1 : cov₁ δ M = 0 := by nlinarith [sq_nonneg (cov₁ δ M), sq_nonneg (cov₂ δ M)]
  have h2 : cov₂ δ M = 0 := by nlinarith [sq_nonneg (cov₁ δ M), sq_nonneg (cov₂ δ M)]
  rw [h1, h2] at e
  linarith

/-- Existence of the amplitude of a layer, for every size `G`. -/
theorem exists_amplitude (hE : IsPath L E E' E'') (hL : 0 < L)
    (hp : ∀ s ∈ Icc 0 L, 0 < cov₁ δ (E s) ^ 2 + cov₂ δ (E s) ^ 2) :
    ∃ c c' c'' : ℝ → ℝ, IsAmplitude δ G σ₀ L E c c' c'' := by
  have c1 : ContinuousOn (fun s => cov₁ δ (E s)) (Icc 0 L) := fun s hs =>
    (hE.dcov₁ hs).continuousWithinAt
  have c2 : ContinuousOn (fun s => cov₂ δ (E s)) (Icc 0 L) := fun s hs =>
    (hE.dcov₂ hs).continuousWithinAt
  obtain ⟨c, c', h0, h0', -, hc⟩ := exists_second_order hL
    (m := fun s => cov₁ δ (E s) ^ 2 + cov₂ δ (E s) ^ 2) (q := fun s => -cov₁ δ (E s) * σ₀)
    (f := fun s => -cov₁ δ (E s) * G) ((c1.pow 2).add (c2.pow 2)) (c1.neg.mul continuousOn_const)
    (c1.neg.mul continuousOn_const) hp 0 0
  have dm : ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun s => cov₁ δ (E s) ^ 2 + cov₂ δ (E s) ^ 2)
      (2 * cov₁ δ (E s) * cov₁ δ (E' s) + 2 * cov₂ δ (E s) * cov₂ δ (E' s)) (Icc 0 L) s :=
    fun s hs => (((hE.dcov₁ hs).pow 2).add ((hE.dcov₂ hs).pow 2)).congr_deriv (by simp)
  have e : ∀ s ∈ Icc 0 L, c' s = (cov₁ δ (E s) ^ 2 + cov₂ δ (E s) ^ 2) * c' s /
      (cov₁ δ (E s) ^ 2 + cov₂ δ (E s) ^ 2) := fun s hs =>
    (mul_div_cancel_left₀ _ (hp s hs).ne').symm
  exact ⟨c, c', _, h0, h0', fun s hs => (hc s hs).1,
    fun s hs => ((hc s hs).2.div (dm s hs) (hp s hs).ne').congr e (e s hs),
    fun s hs => (hc s hs).2.congr_deriv (by ring)⟩

/-- Uniqueness of the amplitude of a layer. -/
theorem IsAmplitude.unique (hE : IsPath L E E' E'')
    (hp : ∀ s ∈ Icc 0 L, 0 < cov₁ δ (E s) ^ 2 + cov₂ δ (E s) ^ 2) {c c' c'' b b' b'' : ℝ → ℝ}
    (hc : IsAmplitude δ G σ₀ L E c c' c'') (hb : IsAmplitude δ G σ₀ L E b b' b'') :
    ∀ s ∈ Icc 0 L, c s = b s ∧ c' s = b' s := by
  have c1 : ContinuousOn (fun s => cov₁ δ (E s)) (Icc 0 L) := fun s hs =>
    (hE.dcov₁ hs).continuousWithinAt
  have c2 : ContinuousOn (fun s => cov₂ δ (E s)) (Icc 0 L) := fun s hs =>
    (hE.dcov₂ hs).continuousWithinAt
  exact second_order_unique (q := fun s => -cov₁ δ (E s) * σ₀) (f := fun s => -cov₁ δ (E s) * G)
    ((c1.pow 2).add (c2.pow 2)) (c1.neg.mul continuousOn_const) hp (by rw [hc.zero, hb.zero])
    (by rw [hc.zero', hb.zero']) (fun s hs => ⟨hc.d1 s hs, (hc.eq s hs).congr_deriv (by ring)⟩)
    (fun s hs => ⟨hb.d1 s hs, (hb.eq s hs).congr_deriv (by ring)⟩)

/-- The path `E (1 + c p̂^⊥ ⊗ p̂)` and its derivatives. -/
theorem IsAmplitude.isPath (hE : IsPath L E E' E'') {c c' c'' : ℝ → ℝ}
    (hc : IsAmplitude δ G σ₀ L E c c' c'') :
    IsPath L (fun s => sheared δ (c s) (E s)) (fun s => sheared' δ (c s) (c' s) (E s) (E' s))
      (fun s => sheared'' δ (c s) (c' s) (c'' s) (E s) (E' s) (E'' s)) := by
  have p1 : ∀ s ∈ Icc 0 L, ∀ i, HasDerivWithinAt (fun s => perp δ (E s) i) (perp δ (E' s) i)
      (Icc 0 L) s := fun s hs i =>
    ((hE.d1 s hs i 1).const_mul δ).sub ((hE.d1 s hs i 0).const_mul _)
  have p2 : ∀ s ∈ Icc 0 L, ∀ i, HasDerivWithinAt (fun s => perp δ (E' s) i) (perp δ (E'' s) i)
      (Icc 0 L) s := fun s hs i =>
    ((hE.d2 s hs i 1).const_mul δ).sub ((hE.d2 s hs i 0).const_mul _)
  refine ⟨fun s hs i j => ?_, fun s hs i j => ?_, fun i j => ?_⟩
  · exact (hE.d1 s hs i j).add (((hc.d1 s hs).mul (p1 s hs i)).mul_const _)
  · refine ((hE.d2 s hs i j).add ((((hc.d2 s hs).mul (p1 s hs i)).add
      ((hc.d1 s hs).mul (p2 s hs i))).mul_const _)).congr_deriv ?_
    simp only [sheared'']; ring
  · simp [sheared, hc.zero, hE.zero]

end Amplitude

/-! ### Passage to the rescaled time -/

namespace Stage

variable {Λ δ Ω σ₀ β₀ L : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'') {κ : ℝ}
  (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100))
include h

theorem frame_f (γ : ℝ) : δ * (h.frame hκ).f γ = cov₁ δ (E (κ * δ / Ω * γ)) := by
  have := h.hδ.ne'
  simp only [frame, cov₁]; field_simp

theorem frame_q (γ : ℝ) : (h.frame hκ).q γ = cov₂ δ (E (κ * δ / Ω * γ)) := by
  simp only [frame, cov₂]; ring

theorem frame_m (γ : ℝ) : (h.frame hκ).m γ =
    cov₁ δ (E (κ * δ / Ω * γ)) ^ 2 + cov₂ δ (E (κ * δ / Ω * γ)) ^ 2 := by
  simp only [Frame.m]; rw [← h.frame_f hκ, h.frame_q hκ]; ring

include hκ in
theorem size_mul : size δ Ω κ * (δ ^ 2 * (κ * δ / Ω) ^ 2) = 1 := by
  have h1 := h.hδ.ne'
  have h2 := h.Ω0.ne'
  have h3 : κ ≠ 0 := by linarith [hκ.1]
  simp only [size]; field_simp

variable {c c' c'' : ℝ → ℝ}
  (hc : IsAmplitude δ (size δ Ω κ) σ₀ (κ * δ / Ω * (23 / 5)) E c c' c'')
include hc

/-- The amplitude of the layer in rescaled time. -/
theorem isLayer : (h.frame hκ).IsLayer (fun γ => -δ * c (κ * δ / Ω * γ))
    (fun γ => -(δ * (κ * δ / Ω)) * ((cov₁ δ (E (κ * δ / Ω * γ)) ^ 2 +
      cov₂ δ (E (κ * δ / Ω * γ)) ^ 2) * c' (κ * δ / Ω * γ))) := by
  have ht := (h.tick_pos hκ).le
  have hmem : ∀ γ ∈ J, κ * δ / Ω * γ ∈ Icc 0 (κ * δ / Ω * (23 / 5)) := fun γ hγ =>
    ⟨mul_nonneg ht hγ.1, mul_le_mul_of_nonneg_left hγ.2 ht⟩
  refine ⟨by simp [hc.zero], by simp [hc.zero'], fun γ hγ => ?_, fun γ hγ => ?_⟩
  · refine ((rescale ht le_rfl (hc.d1 _ (hmem γ hγ))).const_mul (-δ)).congr_deriv ?_
    have hm := (h.frame hκ).m_pos hγ
    rw [h.frame_m hκ] at hm ⊢
    rw [eq_div_iff hm.ne']; ring
  · refine ((rescale ht le_rfl (hc.eq _ (hmem γ hγ))).const_mul
      (-(δ * (κ * δ / Ω)))).congr_deriv ?_
    rw [← h.frame_f hκ]
    have e1 := h.size_mul hκ
    have e2 : (h.frame hκ).σ * δ = σ₀ * (δ ^ 2 * (κ * δ / Ω) ^ 2) := by
      simp only [frame]; ring
    linear_combination (h.frame hκ).f γ * e1 - (h.frame hκ).f γ * c (κ * δ / Ω * γ) * e2

end Stage

end TruthMines.BoussinesqPlaneBlowup.Ray
