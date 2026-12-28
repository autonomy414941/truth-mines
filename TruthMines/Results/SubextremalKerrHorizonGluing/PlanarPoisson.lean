module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundScalar
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereSubstitution

/-!
# The two planar Poisson inverses
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.OddPoisson

/-! ## A Poisson inverse for the two Cartesian components of an invariant covector -/

section OddPoisson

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

end OddPoisson

/-! ## The round Poisson equation on an open stereographic disk -/

open Superposition
variable {s : ℕ} {p : Pt2}

/-- Unfold any finite word of coordinate derivatives before completing. -/
lemma iter_evaluation (dirs : List Bool) (h : dirs.length + 2 ≤ s)
    (u : SphereH s) (b : Bool) (hp : p ∈ openBox2) :
    iterPDeriv dirs (evalChartH s (by omega) u b) p =
      evalIterOpenBox s dirs h u b p := by
  induction dirs generalizing p with
  | nil =>
    have hb := openBox2_subset_box2 hp
    rw [iterPDeriv, evalChartH_eq_box s _ _ b hb, evalIterOpenBox, dite_eq_left hb]
  | cons d ds ih =>
    have hd : ds.length + 3 ≤ s := by simpa using h
    have he : iterPDeriv ds (evalChartH s (by omega) u b) =ᶠ[𝓝 p]
        evalIterOpenBox s ds (by omega) u b := by
      filter_upwards [isOpen_openBox2.mem_nhds hp] with q hq
      exact ih _ hq
    have hf := hasFDerivAt_and_contDiffOn_evalIterOpenBox.1 s ds hd u b p hp
    cases d <;> simp only [iterPDeriv, pderivDir, Bool.false_eq_true, ↓reduceIte, pderivX, pderivY,
      he.fderiv_eq (𝕜 := ℝ), hf.fderiv, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]

lemma word_eval (dirs : List Bool) (h : dirs.length + 2 ≤ s)
    (u : SphereH s) (b : Bool) (hp : p ∈ openBox2) :
    iterPDeriv dirs (evalChartH s (by omega) u b) p =
      evalIterPDerivCLM s dirs h b p (openBox2_subset_box2 hp) u := by
  rw [iter_evaluation dirs h u b hp, evalIterOpenBox, dite_eq_left (openBox2_subset_box2 hp)]

lemma lap_eval (hs : 2 ≤ s) (u : SphereH (s+2)) (b : Bool) (hp : p ∈ openBox2) :
    evalChartH s hs (sphereLapH s u) b p =
      ((1+normSq2 p)^2/4) *
        (pderivX (pderivX (evalChartH (s+2) (by omega) u b)) p +
          pderivY (pderivY (evalChartH (s+2) (by omega) u b)) p) := by
  let D := fun d : Bool => evalIterPDerivCLM (s+2) [d,d] (by simp; omega) b p
    (openBox2_subset_box2 hp)
  have he : (eval hs b p).comp (sphereLapH s) =
      ((1+normSq2 p)^2/4) • (D true + D false) := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    simp only [ContinuousLinearMap.comp_apply, sphereLapH_smooth, eval_smooth, D,
      add_apply, smul_apply, smul_eq_mul, evalIterPDerivCLM_smooth]
    exact (killL_comm_and_sphereLap_chart f b p).2.2.2
  have hv := DFunLike.congr_fun he u
  rw [ContinuousLinearMap.comp_apply, eval_apply, smul_apply, add_apply, smul_eq_mul] at hv
  rw [hv]
  have eq (d : Bool) : D d u = pderivDir d (pderivDir d
      (evalChartH (s+2) (by omega) u b)) p :=
    (word_eval [d,d] (by simp; omega) u b hp).symm
  rw [eq true, eq false]
  rfl

end TruthMines.SubextremalKerrHorizonGluing.OddPoisson
