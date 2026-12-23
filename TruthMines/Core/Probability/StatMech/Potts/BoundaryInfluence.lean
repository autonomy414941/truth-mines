module

public import TruthMines.Core.Probability.StatMech.Potts.FreeBoundary
public import TruthMines.Core.Probability.StatMech.Potts.OuterSites

/-!
# The influence of the boundary condition in the Potts model

The mean of a character of the spins in `Δ` differs from its limit for the free boundary condition
by at most twice the probability that a site of a larger set `Λ₀` is joined to the outside, up to an
error which is small if `Λ₀` is large (`norm_openSum_sub_le`). The proof decomposes the mean along
the set of the sites which are joined to the outside. By Fourier expansion on the finite group of
configurations on `F`, the probability of an event which depends on the spins in `F` is a
combination of the means of characters (`exists_pottsMeasure_real_eq_sum`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

variable {V S : Type*} {G : SimpleGraph V} [G.LocallyFinite]

variable [AddCommGroup S] [Fintype S] {Δ Λ Λ₀ : Finset V} {t : ℝ}

omit [AddCommGroup S] in
theorem norm_openSum_le (ht : 0 ≤ t) (η : V → S) (P : Finset (Finset (Sym2 V)))
    {f : (V → S) → ℂ} (hf : ∀ σ, ‖f σ‖ ≤ 1) : ‖openSum Λ t η P f‖ ≤ openMass Λ t η P := by
  classical
  rw [openSum, openMass]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ (norm_sum_le _ _).trans ?_)
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  split_ifs
  · rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht]
    exact mul_le_of_le_one_right (pow_nonneg ht _) (hf _)
  · simp

/-- The mean of a character for the boundary condition `η` is close to the free mean, up to the
probability that a site of `Λ₀` is joined to the outside. -/
theorem norm_openSum_sub_le [Nontrivial S] (ht : 0 ≤ t) (ψ : AddChar (Δ → S) ℂ) {a ε : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hΔ : Δ ⊆ Λ₀) (h₀ : Λ₀ ⊆ Λ)
    (hL : ∀ W, Λ₀ ⊆ W → W ⊆ Λ → |freeMean G Λ W t ψ - a| ≤ ε) (η : V → S) :
    ‖openSum Λ t η (edgesMeeting G Λ).powerset (spinCharacter Δ ψ) -
        a * openMass Λ t η (edgesMeeting G Λ).powerset‖ ≤
      ε * openMass Λ t η (edgesMeeting G Λ).powerset + 2 * ∑ x ∈ Λ₀, outerMass G Λ t η x := by
  classical
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hL Λ h₀ subset_rfl)
  set E := edgesMeeting G Λ
  let P (U : Finset V) := E.powerset.filter fun s ↦ outerSites S Λ s = U
  let m (s : Finset (Sym2 V)) : ℝ := t ^ s.card *
    ((Finset.univ.filter fun τ : Λ → S ↦ IsConstantOn (extendSpin Λ η τ) s).card : ℝ)
  have hm (s : Finset (Sym2 V)) : 0 ≤ m s := mul_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)
  have hfib {M : Type} [AddCommMonoid M] (F : Finset (Sym2 V) → M) :
      ∑ U ∈ Λ.powerset, ∑ s ∈ P U, F s = ∑ s ∈ E.powerset, F s :=
    Finset.sum_fiberwise_of_maps_to (fun s _ ↦ Finset.mem_powerset.2 fun x hx ↦
      (mem_outerSites.1 hx).1) F
  have h₁ : openSum Λ t η E.powerset (spinCharacter Δ ψ) =
      ∑ U ∈ Λ.powerset, openSum Λ t η (P U) (spinCharacter Δ ψ) := (hfib _).symm
  have h₂ : openMass Λ t η E.powerset = ∑ U ∈ Λ.powerset, openMass Λ t η (P U) := (hfib _).symm
  -- The estimate for a given set `U` of sites joined to the outside.
  have key (U : Finset V) : ‖openSum Λ t η (P U) (spinCharacter Δ ψ) - a * openMass Λ t η (P U)‖ ≤
      ε * openMass Λ t η (P U) + 2 * if Λ₀ ⊆ Λ \ U then 0 else openMass Λ t η (P U) := by
    have hP := openMass_nonneg (Λ := Λ) (η := η) ht (P U)
    split_ifs with hU
    · have hf : DependsOn (spinCharacter Δ ψ) ((Λ \ U : Finset V) : Set V) :=
        (dependsOn_spinCharacter ψ).mono (Finset.coe_subset.2 (hΔ.trans hU))
      have h := openSum_mul_openSum (G := G) t η U hf
      have hD := sum_subgroupWeight_pos (H := constantSpins (S := S) Λ) ht (edgesWithin G (Λ \ U))
      rw [openSum_one, openSum_spinCharacter, openSum_one_eq_openMass] at h
      have h' : openSum Λ t η (P U) (spinCharacter Δ ψ) =
          openMass Λ t η (P U) * (freeMean G Λ (Λ \ U) t ψ : ℂ) := by
        rw [freeMean, Complex.ofReal_div, ← mul_div_assoc,
          eq_div_iff (Complex.ofReal_ne_zero.2 hD.ne')]
        exact h
      rw [h', mul_zero, add_zero, mul_comm (a : ℂ), ← mul_sub, norm_mul,
        Complex.norm_of_nonneg hP, mul_comm, ← Complex.ofReal_sub, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hL _ hU Finset.sdiff_subset) hP
    · refine (norm_sub_le _ _).trans ?_
      have h₃ := norm_openSum_le (Λ := Λ) ht η (P U) fun σ ↦ (norm_spinCharacter ψ σ).le
      have h₄ : ‖(a : ℂ) * openMass Λ t η (P U)‖ ≤ openMass Λ t η (P U) := by
        rw [norm_mul, Complex.norm_of_nonneg ha.1, Complex.norm_of_nonneg hP]
        exact mul_le_of_le_one_left hP ha.2
      nlinarith [mul_nonneg hε hP]
  have h₅ : ∑ U ∈ Λ.powerset, (if Λ₀ ⊆ Λ \ U then 0 else openMass Λ t η (P U)) ≤
      ∑ x ∈ Λ₀, outerMass G Λ t η x := by
    have h₆ (U : Finset V) : (if Λ₀ ⊆ Λ \ U then 0 else openMass Λ t η (P U)) =
        ∑ s ∈ P U, if Λ₀ ⊆ Λ \ outerSites S Λ s then 0 else m s := by
      split_ifs with hU
      · exact (Finset.sum_eq_zero fun s hs ↦ by
          rw [(Finset.mem_filter.1 hs).2, ite_eq_left hU]).symm
      · exact Finset.sum_congr rfl fun s hs ↦ by
          rw [(Finset.mem_filter.1 hs).2, ite_eq_right hU]
    simp only [h₆]
    rw [hfib]
    have h₇ (x : V) : outerMass G Λ t η x =
        ∑ s ∈ E.powerset, if x ∈ outerSites S Λ s then m s else 0 := by
      rw [outerMass, openMass, Finset.sum_filter]
    simp only [h₇]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hnn : ∀ x ∈ Λ₀, 0 ≤ if x ∈ outerSites S Λ s then m s else 0 := fun x _ ↦ by
      split_ifs
      exacts [hm s, le_rfl]
    split_ifs with hs
    · exact Finset.sum_nonneg hnn
    · obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hs
      have : x ∈ outerSites S Λ s := by
        by_contra h
        exact hx' (Finset.mem_sdiff.2 ⟨h₀ hx, h⟩)
      refine le_trans ?_ (Finset.single_le_sum hnn hx)
      rw [ite_eq_left this]
  rw [h₁, h₂, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun U _ ↦ key U).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

omit [G.LocallyFinite] in
open MeasureTheory in
/-- The probability of a local event is a combination of the means of finitely many characters. The
coefficients do not depend on the volume, the temperature or the boundary condition. -/
theorem exists_pottsMeasure_real_eq_sum [MeasurableSpace S] [MeasurableSingletonClass S]
    {F : Finset V} {A : Set (V → S)} (hA : DependsOn (· ∈ A) (F : Set V)) :
    ∃ b : AddChar (F → S) ℂ → ℂ, ∀ [G.LocallyFinite] (Λ : Finset V) (β : ℝ) (η : V → S),
      ((pottsMeasure G Λ β η).real A : ℂ) =
        ∑ ψ, b ψ * (openSum Λ (Real.exp β - 1) η (edgesMeeting G Λ).powerset (spinCharacter F ψ) /
          openMass Λ (Real.exp β - 1) η (edgesMeeting G Λ).powerset) := by
  classical
  let g (ρ : F → S) : ℂ := if extendSpin F 0 ρ ∈ A then 1 else 0
  let b (ψ : AddChar (F → S) ℂ) : ℂ := (AddChar.complexBasis (F → S)).repr g ψ
  have hg (ρ : F → S) : g ρ = ∑ ψ, b ψ * ψ ρ := by
    have := congrFun ((AddChar.complexBasis (F → S)).sum_repr g) ρ
    rw [← this]
    simp [b, Finset.sum_apply]
  have hgA (σ : V → S) : g (F.restrict σ) = A.indicator 1 σ := by
    have : extendSpin F 0 (F.restrict σ) ∈ A ↔ σ ∈ A :=
      (hA fun x hx ↦ extendSpin_of_mem (Finset.mem_coe.1 hx)).to_iff
    simp [g, this, Set.indicator_apply]
  refine ⟨b, fun Λ β η ↦ ?_⟩
  simp only [← mul_div_assoc]
  rw [measureReal_pottsMeasure Λ β η (measurableSet_of_local hA), ← openMass_edgesMeeting,
    Complex.ofReal_div, ← Finset.sum_div]
  congr 1
  simp only [openSum_edgesMeeting, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h₁ : ∑ ψ, b ψ * ((pottsWeight G Λ β (extendSpin Λ η τ) : ℂ) *
      spinCharacter F ψ (extendSpin Λ η τ)) =
      pottsWeight G Λ β (extendSpin Λ η τ) * g (F.restrict (extendSpin Λ η τ)) := by
    rw [hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ ↦ by rw [spinCharacter]; ring
  rw [h₁, hgA]
  by_cases h : extendSpin Λ η τ ∈ A <;> simp [h]

end TruthMines.Core.Probability.StatMech
