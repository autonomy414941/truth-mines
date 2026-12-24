module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.ElectricArea

/-!
# Quantitative strong-coupling vortex condensation on a four-dimensional torus

On an anisotropic lattice the prefactor is the *transverse* area; the
exponential is in the orthogonal winding area. The normalized single-loop
comparison is with the actual Wilson expectation, not a second twist-sector
partition function.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open scoped BigOperators
variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Product of the lattice periods in the two directions orthogonal to the normal plane. -/
def transverseArea (L : Fin 4 → ℕ) (d : Fin 4) : ℕ :=
  ∏ i : {i : Fin 4 // i ≠ 0 ∧ i ≠ d}, L i

private noncomputable def rootEquiv (d : Fin 4) (hd : d ≠ 0) :
    {p : Plaquette4D L // stack d 0 0 p = true} ≃
      ((i : {i : Fin 4 // i ≠ 0 ∧ i ≠ d}) → ZMod (L i)) where
  toFun p i := p.1.1.1 i
  invFun f := by
    classical
    let x : Site4D L := fun i => if h : i ≠ 0 ∧ i ≠ d then f ⟨i,h⟩ else 0
    exact ⟨⟨(x,0,d), Fin.pos_iff_ne_zero.mpr hd⟩, by simp [stack,x]⟩
  left_inv := by
    classical
    rintro ⟨⟨⟨x,μ,ν⟩,hmn⟩,hp⟩
    have he : μ = 0 ∧ ν = d ∧ x 0 = 0 ∧ x d = 0 := of_decide_eq_true hp
    obtain ⟨hμ,hν,h0,hv⟩ := he
    subst μ
    subst ν
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change (fun i => if i ≠ 0 ∧ i ≠ d then x i else 0) = x
    funext i
    by_cases hi : i = 0
    · subst i; simpa using h0.symm
    · by_cases hj : i = d
      · subst i; simpa using hv.symm
      · simp [hi,hj]
  right_inv := by
    intro f
    funext i
    simp [i.2.1,i.2.2]

theorem roots_card (d : Fin 4) (hd : d ≠ 0) :
    (roots (L := L) d).card = transverseArea L d := by
  classical
  rw [← Fintype.card_coe]
  let e : (roots (L := L) d) ≃ {p : Plaquette4D L // stack d 0 0 p = true} :=
    Equiv.subtypeEquivRight fun p => by simp [roots]
  simpa [transverseArea, Fintype.card_pi] using Fintype.card_congr (e.trans (rootEquiv d hd))

/-- Suppress the inessential factor from rooting a closed tour, so the
coefficient is a single geometric ratio in the normal area. -/
theorem count_weight_le {β : ℝ} (hβ : 0 ≤ β) (S k : ℕ) :
    (S:ℝ)*(20:ℝ)^(2*(k-1))*(Real.exp (2*β)-1)^k ≤ (S:ℝ)*(400*(Real.exp (2*β)-1))^k := by
  have hh : (20:ℝ)^(2*(k-1)) ≤ 400^k := by
    calc
      _ ≤ (20:ℝ)^(2*k) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))) _)

/-- Strong-coupling decay of the center flux, uniformly in every volume:
the effective ratio is below one whenever `400*(exp(2β)-1)<1`. -/
theorem electricFlux_le_area_rate {β : ℝ} (hβ : 0 ≤ β) (d : Fin 4) (hd : d ≠ 0)
    (v : ZMod (L d)) :
    2 * electricFlux (L := L) β d v ≤
      transverseArea L d * (400 * (Real.exp (2*β)-1))^(L d * L 0) := by
  rw [electricFlux_eq_zero_sheet β d hd v]
  have h := electricFlux_strongCoupling_area (L := L) hβ d hd
  rw [roots_card d hd] at h
  exact h.trans (count_weight_le hβ _ _)

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
