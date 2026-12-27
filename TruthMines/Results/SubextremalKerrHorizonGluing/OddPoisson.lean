module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundScalar

/-!
# A Poisson inverse for the two Cartesian components of an invariant covector
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.OddPoisson


/- The two components of a half-turn invariant covector are odd. On this
subspace the only harmonic function vanishes, so there is no mean to choose.
We retain the invertible shifted Laplacian on the complementary subspace. -/

variable {s : ℕ}

def operator (s : ℕ) : SphereH (s+2) →L[ℝ] SphereH s :=
  oneSubSphereLapCLM s - (oddProjH s).comp (sphereIncl (s+2) s (by omega))

lemma apply_odd (s : ℕ) (u : SphereH (s+2)) (hu : halfTurnCLM (s+2) u = -u) :
    operator s u = -sphereLapH s u := by
  simp only [operator, oneSubSphereLapCLM, oddProjH, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    halfTurnCLM_sphereIncl, hu, map_neg]
  module

lemma odd_of_image (s : ℕ) (u : SphereH (s+2))
    (h : halfTurnCLM s (operator s u) = -operator s u) :
    halfTurnCLM (s+2) u = -u := by
  apply (oneSubSphereLapEquiv s).injective
  simp only [operator, sub_apply, ContinuousLinearMap.comp_apply,
    map_sub, halfTurnCLM_oddProjH, neg_sub, sub_neg_eq_add] at h
  rw [oneSubSphereLapEquiv_apply, oneSubSphereLapEquiv_apply,
    ← halfTurnCLM_oneSubSphereLapCLM, map_neg]
  exact add_right_cancel (h.trans (sub_eq_neg_add _ _))

lemma injective (s : ℕ) (u : SphereH (s+2)) (h : operator s u = 0) : u = 0 := by
  have hu := odd_of_image s u (by rw [h, map_zero, neg_zero])
  rw [apply_odd s u hu, neg_eq_zero] at h
  obtain ⟨c, hc⟩ := harmonic_constant s u h
  have ht : halfTurnCLM (s+2) u = u := by
    rw [hc, map_smul, halfTurnCLM_smooth]
    rfl
  rw [ht] at hu
  calc
    u = (1/2:ℝ) • (u+u) := by module
    _ = 0 := by rw [add_eq_zero_iff_eq_neg.mpr hu, smul_zero]

def equiv (s : ℕ) : SphereH (s+2) ≃L[ℝ] SphereH s :=
  continuousLinearEquivOfCompactPerturbation (oneSubSphereLapEquiv s)
    (L := operator s) (K := -((oddProjH s).comp (sphereIncl (s+2) s (by omega))))
    (by rw [operator, oneSubSphereLapEquiv_toCLM, sub_eq_add_neg])
    (((isCompactOperator_sphereIncl (by omega : s < s+2)).clm_comp (oddProjH s)).neg)
    (injective s)

def solve (s : ℕ) : SphereH s →L[ℝ] SphereH (s+2) :=
  -((equiv s).symm.toContinuousLinearMap.comp (oddProjH s))

theorem spec (u : SphereH s) :
    halfTurnCLM (s+2) (solve s u) = -solve s u ∧ sphereLapH s (solve s u) = oddProjH s u := by
  have ht : operator s (solve s u) = -oddProjH s u := by
    change equiv s (-((equiv s).symm (oddProjH s u))) = _
    rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
  have hu := odd_of_image s (solve s u) (by rw [ht, map_neg, halfTurnCLM_oddProjH])
  rw [apply_odd s _ hu] at ht
  exact ⟨hu, neg_injective ht⟩

end TruthMines.SubextremalKerrHorizonGluing.OddPoisson
