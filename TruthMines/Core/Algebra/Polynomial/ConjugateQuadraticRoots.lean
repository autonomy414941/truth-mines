module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Conjugate roots of a real quadratic with nonpositive discriminant -/

@[expose] public noncomputable section

namespace TruthMines.Core.Algebra.Polynomial

/-- The two roots of T²−aT+q with a²≤4q are complex conjugates of
modulus √q. This includes the discriminant-zero (repeated-root) case. -/
theorem exists_conjugate_quadratic_roots (a q : ℝ) (hdisc : a^2≤4*q) :
    ∃ α β : ℂ, α+β=(a:ℂ) ∧ α*β=(q:ℂ) ∧ β=starRingEnd ℂ α ∧
      ‖α‖=Real.sqrt q ∧ ‖β‖=Real.sqrt q := by
  let x₀ : ℝ := a/2
  let y₀ : ℝ := Real.sqrt (4*q-a^2)/2
  let α : ℂ := (x₀ : ℂ)+(y₀ : ℂ)*Complex.I
  let β : ℂ := (x₀ : ℂ)-(y₀ : ℂ)*Complex.I
  have hs : α+β=(a:ℂ) := by
    dsimp [α,β,x₀]; push_cast; ring
  have hxy : x₀^2+y₀^2=q := by
    dsimp [x₀,y₀]
    have hsq := Real.sq_sqrt (sub_nonneg.mpr hdisc)
    nlinarith
  have hp : α*β=(q:ℂ) := by
    calc α*β = ((x₀:ℂ)^2-(y₀:ℂ)^2*Complex.I^2) := by dsimp [α,β]; ring
      _ = ((x₀^2+y₀^2 : ℝ):ℂ) := by rw [Complex.I_sq]; push_cast; ring
      _ = (q:ℂ) := by rw [hxy]
  have hc : β=starRingEnd ℂ α := by
    dsimp [α,β]; simp [sub_eq_add_neg]
  have hnα : ‖α‖=Real.sqrt q := by
    have hh : (‖α‖:ℂ)^2=(q:ℂ) := by
      rw [← Complex.mul_conj' α, ← hc, hp]
    have hr : ‖α‖^2=q := Complex.ofReal_injective (by simpa using hh)
    rw [← hr,Real.sqrt_sq (norm_nonneg α)]
  have hnβ : ‖β‖=Real.sqrt q := by rw [hc,Complex.norm_conj,hnα]
  exact ⟨α,β,hs,hp,hc,hnα,hnβ⟩

end TruthMines.Core.Algebra.Polynomial

