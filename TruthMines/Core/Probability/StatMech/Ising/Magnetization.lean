module

public import TruthMines.Core.Probability.StatMech.Ising.Measure

/-!
# The magnetization of the Ising model, and uniqueness of the Gibbs measure

Consider the ferromagnetic Ising model `isingMeasure G Λ β h η` on a locally finite graph, with
`β ≥ 0` and any magnetic field `h`. For the boundary condition `true`, the mean of a spin decreases
if the volume increases, and for `false` it increases. The limits are the magnetizations
`isingMagnetization G β h b x` for `b = true` and `b = false`.

* `abs_measureReal_isingMeasure_sub_le`: the influence of the boundary condition on an event which
  depends on the spins in a finite set `F` is at most the sum over `F` of the differences of the
  mean spins for the boundary conditions `true` and `false`.
* `existsUnique_isGibbsMeasure_ising_iff`: on a countable graph, **there is exactly one Gibbs
  measure if and only if the two magnetizations agree** at every site.

For the first result, let `A` be an event which depends on the spins in `F`. Then
`∑ x ∈ F, σ x / 2 ± 1_A` are increasing functions of the configuration `σ`, because the sum
increases by at least `1` if the configuration in `F` changes to a larger one. So the monotonicity
in the boundary condition applies to them.

References: J. L. Lebowitz and A. Martin-Löf, *On the uniqueness of the equilibrium state for Ising
spin systems*, Comm. Math. Phys. 25 (1972) 276–282; S. Friedli and Y. Velenik, *Statistical
Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Filter Topology

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {Λ Λ' : Finset V} {β h : ℝ}

/-! ## The magnetization in infinite volume -/

theorem integrable_isingSpin (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (x : V) :
    Integrable (fun σ ↦ isingSpin (σ x)) ν :=
  .of_bound (measurable_isingSpin_apply x).aestronglyMeasurable 1
    (.of_forall fun σ ↦ (abs_isingSpin (σ x)).le)

/-- Bounds for the mean of a spin in `Λ`, for all boundary conditions, hold in every `Λ' ⊇ Λ`. -/
private theorem integral_isingSpin_mem_Icc (hΛ : Λ ⊆ Λ') {x : V} {a b : ℝ}
    (hab : ∀ σ, ∫ σ', isingSpin (σ' x) ∂isingMeasure G Λ β h σ ∈ Set.Icc a b) (η : V → Bool) :
    ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ' β h η ∈ Set.Icc a b := by
  have hp := isProbabilityMeasure_isingMeasure (G := G) (β := β) (h := h)
  have hs := isSpecification_isingMeasure (G := G) β h
  have hA := measurableSet_apply_eq_true x
  have h₁ : Integrable (fun σ ↦ (isingMeasure G Λ β h σ).real {σ | σ x = true})
      (isingMeasure G Λ' β h η) :=
    .of_bound (hs.measurable_apply' Λ hA).ennreal_toReal.aestronglyMeasurable 1
      (.of_forall fun σ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have h₂ : ∫ σ, (isingMeasure G Λ β h σ).real {σ | σ x = true} ∂isingMeasure G Λ' β h η =
      (isingMeasure G Λ' β h η).real {σ | σ x = true} := by
    rw [hs.integral_real Λ hA, hs.lintegral_apply hΛ η hA, measureReal_def]
  have h₃ := integral_mono (integrable_const ((a + 1) / 2)) h₁ fun σ ↦ by
    have := (hab σ).1
    rw [integral_isingSpin] at this
    dsimp only
    linarith
  have h₄ := integral_mono h₁ (integrable_const ((b + 1) / 2)) fun σ ↦ by
    have := (hab σ).2
    rw [integral_isingSpin] at this
    dsimp only
    linarith
  rw [h₂] at h₃ h₄
  simp only [integral_const, probReal_univ, one_smul] at h₃ h₄
  rw [integral_isingSpin]
  constructor <;> linarith

theorem integral_isingSpin_le_true (hβ : 0 ≤ β) (Λ : Finset V) (h : ℝ) (η : V → Bool) (x : V) :
    ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h η ≤
      ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ true :=
  integral_isingMeasure_mono hβ Λ h (fun x ↦ Bool.le_true (η x))
    (fun _ _ h ↦ monotone_isingSpin (h x)) (measurable_isingSpin_apply x)

theorem integral_isingSpin_false_le (hβ : 0 ≤ β) (Λ : Finset V) (h : ℝ) (η : V → Bool) (x : V) :
    ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h (fun _ ↦ false) ≤
      ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h η :=
  integral_isingMeasure_mono hβ Λ h (fun x ↦ Bool.false_le (η x))
    (fun _ _ h ↦ monotone_isingSpin (h x)) (measurable_isingSpin_apply x)

theorem antitone_integral_isingSpin (hβ : 0 ≤ β) (h : ℝ) (x : V) :
    Antitone fun Λ ↦ ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ true := fun _ _ hΛ ↦
  (integral_isingSpin_mem_Icc hΛ (fun η ↦ ⟨integral_isingSpin_false_le hβ _ h η x,
    integral_isingSpin_le_true hβ _ h η x⟩) _).2

theorem monotone_integral_isingSpin (hβ : 0 ≤ β) (h : ℝ) (x : V) :
    Monotone fun Λ ↦ ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ false := fun _ _ hΛ ↦
  (integral_isingSpin_mem_Icc hΛ (fun η ↦ ⟨integral_isingSpin_false_le hβ _ h η x,
    integral_isingSpin_le_true hβ _ h η x⟩) _).1

variable (G) in
/-- **The magnetization** at `x` in infinite volume, for the constant boundary condition `b`: the
limit of the mean of the spin at `x` as the volume increases to `V`. -/
noncomputable def isingMagnetization (β h : ℝ) (b : Bool) (x : V) : ℝ :=
  limUnder atTop fun Λ ↦ ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ b

theorem tendsto_isingMagnetization (hβ : 0 ≤ β) (h : ℝ) (b : Bool) (x : V) :
    Tendsto (fun Λ ↦ ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ b) atTop
      (𝓝 (isingMagnetization G β h b x)) := by
  have hp := isProbabilityMeasure_isingMeasure (G := G) (β := β) (h := h)
  have h₁ (Λ : Finset V) : |∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ b| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := isingMeasure G Λ β h fun _ ↦ b)
      (f := fun σ ↦ isingSpin (σ x)) (C := 1) (.of_forall fun σ ↦ (abs_isingSpin (σ x)).le)
  refine tendsto_nhds_limUnder ?_
  cases b with
  | false => exact ⟨_, tendsto_atTop_ciSup (monotone_integral_isingSpin hβ h x)
      ⟨1, by rintro _ ⟨Λ, rfl⟩; exact (abs_le.1 (h₁ Λ)).2⟩⟩
  | true => exact ⟨_, tendsto_atTop_ciInf (antitone_integral_isingSpin hβ h x)
      ⟨-1, by rintro _ ⟨Λ, rfl⟩; exact (abs_le.1 (h₁ Λ)).1⟩⟩

/-! ## Uniqueness of the Gibbs measure -/

/-- **The influence of the boundary condition on a local event** is bounded by the difference of the
magnetizations for the boundary conditions `true` and `false`. -/
theorem abs_measureReal_isingMeasure_sub_le (hβ : 0 ≤ β) (Λ : Finset V) (h : ℝ) {F : Finset V}
    {A : Set (V → Bool)} (hA : DependsOn (· ∈ A) (F : Set V)) (η : V → Bool) :
    |(isingMeasure G Λ β h η).real A - (isingMeasure G Λ β h fun _ ↦ false).real A| ≤
      ∑ x ∈ F, (∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h (fun _ ↦ true) -
        ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ false) / 2 := by
  have hp := isProbabilityMeasure_isingMeasure (G := G) (β := β) (h := h)
  classical
  have hAm := measurableSet_of_local hA
  -- The sum of the spins in `F` compensates the changes of the indicator function of `A`.
  have hmono {s : ℝ} (hs : |s| ≤ 1) : Monotone fun σ : V → Bool ↦
      ∑ x ∈ F, isingSpin (σ x) / 2 + s * A.indicator (fun _ ↦ 1) σ := fun σ σ' hσ ↦ by
    have h₁ : ∀ x ∈ F, isingSpin (σ x) / 2 ≤ isingSpin (σ' x) / 2 := fun x _ ↦
      div_le_div_of_nonneg_right (monotone_isingSpin (hσ x)) two_pos.le
    change _ + s * A.indicator (fun _ ↦ (1 : ℝ)) σ ≤ _ + s * A.indicator (fun _ ↦ (1 : ℝ)) σ'
    by_cases hF : ∀ x ∈ F, σ x = σ' x
    · have h₂ : σ ∈ A ↔ σ' ∈ A := (hA fun x hx ↦ hF x hx).to_iff
      rw [Set.indicator_apply, Set.indicator_apply, if_congr h₂ rfl rfl]
      linarith [Finset.sum_le_sum h₁]
    · push Not at hF
      obtain ⟨x, hx, hne⟩ := hF
      have h₂ : ∑ x ∈ F, isingSpin (σ x) / 2 + 1 ≤ ∑ x ∈ F, isingSpin (σ' x) / 2 := by
        rw [← Finset.add_sum_erase F _ hx, ← Finset.add_sum_erase F _ hx]
        have h₃ := Finset.sum_le_sum (s := F.erase x) fun y hy ↦ h₁ y (Finset.mem_of_mem_erase hy)
        have h₄ : isingSpin (σ x) / 2 + 1 = isingSpin (σ' x) / 2 := by
          have := hσ x
          revert this hne
          cases σ x <;> cases σ' x <;> norm_num [isingSpin]
        linarith
      obtain ⟨h₃, h₄⟩ := abs_le.1 hs
      by_cases h₅ : σ ∈ A <;> by_cases h₆ : σ' ∈ A <;> simp only [h₅, h₆, Set.indicator_of_mem,
        Set.indicator_of_notMem, not_false_eq_true] <;> linarith
  have hmean (s : ℝ) (η : V → Bool) : ∫ σ, (∑ x ∈ F, isingSpin (σ x) / 2 +
      s * A.indicator (fun _ ↦ 1) σ) ∂isingMeasure G Λ β h η =
        ∑ x ∈ F, (∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h η) / 2 +
          s * (isingMeasure G Λ β h η).real A := by
    have hi (x : V) := (integrable_isingSpin (isingMeasure G Λ β h η) x).div_const 2
    rw [integral_add (integrable_finsetSum _ fun x _ ↦ hi x)
      (((integrable_const _).indicator hAm).const_mul s), integral_finsetSum _ fun x _ ↦ hi x,
      integral_const_mul, integral_indicator_const _ hAm]
    simp [integral_div]
  have key {s : ℝ} (hs : |s| ≤ 1) := integral_isingMeasure_mono (G := G) hβ Λ h
    (fun x ↦ Bool.false_le (η x)) (hmono hs) (by
      exact (Finset.measurable_sum _ fun x _ ↦ (measurable_isingSpin_apply x).div_const 2).add
        ((measurable_const.indicator hAm).const_mul s))
  simp only [hmean] at key
  have h₁ : ∑ x ∈ F, (∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h η) / 2 ≤
      ∑ x ∈ F, (∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ true) / 2 :=
    Finset.sum_le_sum fun x _ ↦
      div_le_div_of_nonneg_right (integral_isingSpin_le_true hβ Λ h η x) two_pos.le
  have h₂ := key (s := 1) (by simp)
  have h₃ := key (s := -1) (by simp)
  simp only [sub_div, Finset.sum_sub_distrib]
  rw [abs_le]
  constructor <;> linarith

variable [Countable V]

/-- **The criterion of Lebowitz and Martin-Löf.** The ferromagnetic Ising model has exactly one
Gibbs measure if and only if the magnetizations for the boundary conditions `true` and `false` agree
at every site. -/
theorem existsUnique_isGibbsMeasure_ising_iff (hβ : 0 ≤ β) (h : ℝ) :
    (∃! μ : Measure (V → Bool), IsGibbsMeasure (fun Λ η ↦ isingMeasure G Λ β h η) μ) ↔
      ∀ x, isingMagnetization G β h true x = isingMagnetization G β h false x := by
  have hp := isProbabilityMeasure_isingMeasure (G := G) (β := β) (h := h)
  have hs := isSpecification_isingMeasure (G := G) β h
  constructor
  · rintro ⟨μ, -, hμ⟩ x
    have hF : DependsOn (· ∈ {σ : V → Bool | σ x = true}) (({x} : Finset V) : Set V) :=
      fun σ σ' h ↦ by simp [h x (by simp)]
    have hlim (b : Bool) : Tendsto (fun Λ ↦ ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ b)
        atTop (𝓝 (2 * μ.real {σ | σ x = true} - 1)) := by
      simp only [integral_isingSpin]
      exact ((hs.tendsto_of_unique (continuous_isingMeasure_real β h) hμ (fun _ _ ↦ b)
        hF).const_mul 2).sub_const 1
    exact (tendsto_nhds_unique (tendsto_isingMagnetization hβ h true x) (hlim true)).trans
      (tendsto_nhds_unique (tendsto_isingMagnetization hβ h false x) (hlim false)).symm
  · intro hm
    obtain ⟨μ, hμ⟩ := hs.exists_isGibbsMeasure (continuous_isingMeasure_real β h)
    refine ⟨μ, hμ, fun ν hν ↦ IsGibbsMeasure.eq_of_forall_local hs (fun F A hF hA ↦ ?_) hν hμ⟩
    have hμp := hμ.isProbabilityMeasure
    refine ⟨μ.real A, fun ε hε ↦ ?_⟩
    have h₁ : Tendsto (fun Λ ↦ ∑ x ∈ F, (∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h (fun _ ↦ true) -
        ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ false) / 2) atTop (𝓝 0) := by
      have h₂ := tendsto_finsetSum F fun x _ ↦
        ((tendsto_isingMagnetization (G := G) hβ h true x).sub
          (tendsto_isingMagnetization (G := G) hβ h false x)).div_const 2
      simpa [hm] using h₂
    obtain ⟨Λ, hΛ⟩ := (h₁.eventually_le_const (half_pos hε)).exists
    have h₃ (η : V → Bool) := (abs_measureReal_isingMeasure_sub_le hβ Λ h hF η).trans hΛ
    have h₄ : |μ.real A - (isingMeasure G Λ β h fun _ ↦ false).real A| ≤ ε / 2 := by
      have hi : Integrable (fun η ↦ (isingMeasure G Λ β h η).real A) μ :=
        .of_bound (hs.measurable_apply' Λ hA).ennreal_toReal.aestronglyMeasurable 1
          (.of_forall fun η ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact measureReal_le_one)
      have h₅ := norm_integral_le_of_norm_le_const (μ := μ) (C := ε / 2)
        (f := fun η ↦ (isingMeasure G Λ β h η).real A -
          (isingMeasure G Λ β h fun _ ↦ false).real A) (.of_forall h₃)
      rw [integral_sub hi (integrable_const _), hμ.integral_real hs Λ hA] at h₅
      simpa using h₅
    refine ⟨Λ, fun η ↦ ?_⟩
    obtain ⟨h₆, h₇⟩ := abs_le.1 (h₃ η)
    obtain ⟨h₈, h₉⟩ := abs_le.1 h₄
    exact abs_le.2 ⟨by linarith, by linarith⟩

end TruthMines.Core.Probability.StatMech
