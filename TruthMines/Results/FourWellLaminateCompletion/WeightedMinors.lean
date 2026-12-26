module

public import TruthMines.Results.FourWellLaminateCompletion.MinorAlgebra

/-! Weighted two-point minors: the precise defect is the minor of the
difference. Both necessity and the last binary merge use the same identity. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion
variable {n : ℕ}

theorem minor_defect (u v : ℝ) (p q r s : Row n) (i j : Fin n) :
    (u+v)*(u*minor p q i j+v*minor r s i j) -
      minor (u • p+v • r) (u • q+v • s) i j =
      u*v*minor (p-r) (q-s) i j := by simp [minor]; ring

theorem compatible_iff_minors (A B : Mat n) :
    Compatible A B ↔ ∀ i j, minor (A 0-B 0) (A 1-B 1) i j = 0 := by
  constructor
  · rintro (h|⟨t,ht⟩) i j
    · simp [h,minor]
    · exact minor_zero_of_dependent t ht i j
  · intro h
    by_cases e : A 0=B 0
    · exact Or.inl e
    · exact Or.inr (multiple_of_all_minors (sub_ne_zero.mpr e) h)

theorem balanced_final_pair {u v : ℝ} {A B : Mat n} (hu : 0 < u) (hv : 0 < v)
    (hf : u • A 0+v • B 0=0)
    (hm : ∀ i j, u*minor (A 0) (A 1) i j + v*minor (B 0) (B 1) i j=0) : Compatible A B := by
  rw [compatible_iff_minors]
  intro i j
  have e := minor_defect u v (A 0) (A 1) (B 0) (B 1) i j
  rw [hm,hf] at e
  have ez : u*v*minor (A 0-B 0) (A 1-B 1) i j = 0 := by simpa [minor] using e.symm
  exact (mul_eq_zero.mp ez).resolve_left (ne_of_gt (mul_pos hu hv))

theorem minor_at_join {u v : ℝ} {A B C : Mat n} (h : Compatible A B) (hu : 0<u) (hv : 0<v)
    (hm : (u+v) • C=u • A+v • B) (i j : Fin n) :
    (u+v)*minor (C 0) (C 1) i j = u*minor (A 0) (A 1) i j+v*minor (B 0) (B 1) i j := by
  have e := minor_defect u v (A 0) (A 1) (B 0) (B 1) i j
  have a : (u+v) • C 0 = u • A 0 + v • B 0 := congrFun hm 0
  have b : (u+v) • C 1 = u • A 1 + v • B 1 := congrFun hm 1
  rw [(compatible_iff_minors _ _).mp h i j,←a,←b,mul_zero] at e
  have scaled : minor ((u+v) • C 0) ((u+v) • C 1) i j =
      (u+v)*((u+v)*minor (C 0) (C 1) i j) := by simp [minor]; ring
  rw [scaled] at e
  exact mul_left_cancel₀ (ne_of_gt (add_pos hu hv)) (sub_eq_zero.mp e).symm

end TruthMines.Results.FourWellLaminateCompletion
end
