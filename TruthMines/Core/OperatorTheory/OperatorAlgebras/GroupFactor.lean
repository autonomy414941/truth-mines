module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.GroupTrace
public import Mathlib.Algebra.Group.Conj

/-!
# When the group von Neumann algebra is a factor

The center of `L(Γ)` is `L(Γ) ∩ L(Γ)'`. It consists of scalars exactly when every conjugacy class
of `Γ` other than `{1}` is infinite.

## References

* F. J. Murray, J. von Neumann, *On rings of operators IV*, Ann. of Math. 44 (1943), Section 5.3.
* M. Takesaki, *Theory of Operator Algebras I*, Proposition V.7.9.
-/

@[expose] public section

noncomputable section

open Set

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

variable {Γ : Type*} [Group Γ]

theorem leftTranslation_mem_groupVonNeumann (g : Γ) : leftTranslation g ∈ groupVonNeumann Γ :=
  (mem_groupVonNeumann_iff Γ _).mpr fun h => (leftTranslation_commute_rightTranslation g h).symm

/-- An operator commutes with `L(Γ)` exactly when it commutes with every left translation. -/
theorem mem_commutant_groupVonNeumann_iff
    (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    T ∈ (groupVonNeumann Γ).commutant ↔
      ∀ g : Γ, leftTranslation g * T = T * leftTranslation g := by
  refine ⟨fun h g => VonNeumannAlgebra.mem_commutant_iff.mp h _
    (leftTranslation_mem_groupVonNeumann g), fun h => ?_⟩
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun S hS => ?_
  refine commute_of_mem_centralizers ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact (mem_groupVonNeumann_iff Γ S).mp hS g
  · rintro _ ⟨g, rfl⟩
    exact h g

/-- The symbol `T δ_1` of a central element of `L(Γ)` is constant on conjugacy classes. -/
theorem apply_pointMass_one_conj {T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hT : T ∈ groupVonNeumann Γ) (hT' : T ∈ (groupVonNeumann Γ).commutant) (g h : Γ) :
    T (pointMass 1) (g * h * g⁻¹) = T (pointMass 1) h := by
  have hl := congrArg (fun R : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 =>
    R (pointMass 1) (g * h)) ((mem_commutant_groupVonNeumann_iff T).mp hT' g)
  have hr := congrArg (fun R : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 =>
    R (pointMass 1) (g * h)) ((mem_groupVonNeumann_iff Γ T).mp hT g⁻¹)
  simp only [mul_apply_eq_comp, leftTranslation_apply, rightTranslation_apply,
    leftTranslation_pointMass, rightTranslation_pointMass, inv_mul_cancel_left, mul_one, one_mul,
    inv_inv] at hl hr
  rw [hr, hl]

/-- **Murray–von Neumann factor criterion.** `L(Γ)` has trivial center if and only if every
conjugacy class of `Γ` other than that of the unit is infinite. -/
theorem groupVonNeumann_center_trivial_iff :
    (∀ T ∈ groupVonNeumann Γ, T ∈ (groupVonNeumann Γ).commutant → ∃ c : ℂ, T = c • 1) ↔
      ∀ g : Γ, g ≠ 1 → (conjugatesOf g).Infinite := by
  classical
  constructor
  · intro hfactor g hg hfin
    let C : Finset Γ := hfin.toFinset
    have hC (k h : Γ) : k * h * k⁻¹ ∈ C ↔ h ∈ C := by
      rw [hfin.mem_toFinset, hfin.mem_toFinset]
      change IsConj g _ ↔ IsConj g _
      have hk : IsConj h (k * h * k⁻¹) := isConj_iff.mpr ⟨k, rfl⟩
      exact ⟨fun h' => h'.trans hk.symm, fun h' => h'.trans hk⟩
    have hmem : ∑ h ∈ C, leftTranslation h ∈ groupVonNeumann Γ :=
      sum_mem fun h _ => leftTranslation_mem_groupVonNeumann h
    have hcomm : ∑ h ∈ C, leftTranslation h ∈ (groupVonNeumann Γ).commutant := by
      refine (mem_commutant_groupVonNeumann_iff _).mpr fun k => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_equiv (MulAut.conj k).toEquiv (fun h => (hC k h).symm) fun h _ => ?_
      rw [← leftTranslation_mul, ← leftTranslation_mul]
      simp
    obtain ⟨c, hc⟩ := hfactor _ hmem hcomm
    have hgC : g ∈ C := hfin.mem_toFinset.mpr mem_conjugatesOf_self
    have h := congrArg (fun R => groupTrace (leftTranslation g⁻¹ * R)) hc
    have hscalar : leftTranslation g⁻¹ * (c • 1) = c • leftTranslation g⁻¹ := by
      ext f k
      simp
    rw [hscalar, map_smul, groupTrace_leftTranslation, ite_eq_right (inv_ne_one.mpr hg)] at h
    simp [Finset.mul_sum, ← leftTranslation_mul, groupTrace_leftTranslation, inv_mul_eq_one,
      hgC] at h
  · intro hicc T hT hT'
    refine ⟨T (pointMass 1) 1, groupVonNeumann_ext hT
      ((groupVonNeumann Γ).toStarSubalgebra.smul_mem (one_mem _) _) ?_⟩
    ext h
    by_cases hh : h = 1
    · simp [hh, pointMass_apply]
    · have hzero : T (pointMass 1) h = 0 := by
        by_contra hne
        have hs : Summable fun k : Γ => ‖T (pointMass 1) k‖ ^ (2 : ENNReal).toReal :=
          (memℓp_gen_iff (by norm_num)).mp (T (pointMass 1)).2
        have : Infinite (conjugatesOf h) := (hicc h hh).to_subtype
        have hsub : Summable fun _ : conjugatesOf h =>
            ‖T (pointMass 1) h‖ ^ (2 : ENNReal).toReal := by
          refine (hs.subtype (conjugatesOf h)).congr ?_
          rintro ⟨k, hk⟩
          obtain ⟨c, rfl⟩ := isConj_iff.mp hk
          exact congrArg (fun z : ℂ => ‖z‖ ^ (2 : ENNReal).toReal)
            (apply_pointMass_one_conj hT hT' c h)
        rw [summable_const_iff] at hsub
        exact hne (by simpa using hsub)
      simp [hzero, hh, pointMass_apply]

end TruthMines.Core.OperatorTheory.OperatorAlgebras
