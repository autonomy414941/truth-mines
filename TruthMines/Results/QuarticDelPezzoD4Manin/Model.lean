module

public import TruthMines.Results.QuarticDelPezzoD4Manin.Statement

@[expose] public section

open scoped BigOperators

noncomputable section

namespace QuarticDelPezzoD4Manin

/-- On `S_d`, the open complement `U_d = S_d \ (ℓ_+ ∪ ℓ_-)` is cut out identically by `x₁ ≠ 0`. -/
theorem onSurfaceCoord_and_offLinesCoord_iff (d : ℤ) (x : P4Coord) :
    (OnSurfaceCoord d x ∧ OffLinesCoord d x) ↔ (OnSurfaceCoord d x ∧ x.1 1 ≠ 0) := by
  constructor
  · rintro ⟨hS, hU⟩
    refine ⟨hS, fun hx1 => hU ?_⟩
    have hx2 : x.1 2 = 0 := by
      have h1 := hS.1
      simp only [Q1, hx1, mul_zero, zero_sub, neg_eq_zero, sq_eq_zero_iff] at h1
      exact h1
    have h30 : (x.1 3) ^ 2 - (d : ℚ) * (x.1 0) ^ 2 = 0 := by
      have h2 := hS.2
      simp only [Q2, hx1, zero_mul, zero_sub, neg_eq_zero] at h2
      exact h2
    exact ⟨hx1, hx2, h30⟩
  · rintro ⟨hS, hx1⟩
    exact ⟨hS, fun h => hx1 h.1⟩

/-- On an integral `5`-tuple `z : Fin 5 → ℤ`, `projHeight5` equals `max_i |z_i| / gcd_i |z_i|`. -/
theorem projHeight5_intCast (z : Fin 5 → ℤ) :
    projHeight5 (fun i => (z i : ℚ)) =
      (Finset.univ.sup fun i => (z i).natAbs) / (Finset.univ.gcd fun i => (z i).natAbs) := by
  have hden : projClearDen5 (fun i => (z i : ℚ)) = 1 := by
    unfold projClearDen5
    apply Nat.eq_one_of_dvd_one
    refine Finset.lcm_dvd fun i _ => ?_
    simp
  have hcoord : projClearedCoord5 (fun i => (z i : ℚ)) = fun i => (z i).natAbs := by
    funext i
    simp [projClearedCoord5, hden]
  simp [projHeight5, hcoord]

end QuarticDelPezzoD4Manin

end
