module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OddPoisson
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereNonlinear

/-!
# The round Poisson equation on an open stereographic disk
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.OddPoisson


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
