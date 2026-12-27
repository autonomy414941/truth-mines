module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereComposition

/-!
# Continuous substitution and the separating evaluation maps
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Superposition


variable {s : ℕ}

lemma exists_eval (hs : 2 ≤ s) (b : Bool) (p : Pt2) :
    ∃ L : SphereH s →L[ℝ] ℝ, ∀ u, L u = evalChartH s hs u b p := by
  classical
  by_cases h : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  · exact ⟨evalIterPDerivCLM s [] hs b p h, fun u => (evalChartH_eq_box s hs u b h).symm⟩
  · have hp : 4 < normSq2 p := lt_of_not_ge fun h' => h (mem_box2_of_normSq2_le_four h')
    have ht : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
      apply mem_box2_of_normSq2_le_four
      rw [normSq2_stereoTransition2 (by linarith), div_le_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    refine ⟨evalIterPDerivCLM s [] hs (!b) _ ht, fun u => ?_⟩
    rw [evalChartH, dite_eq_right h]

def eval (hs : 2 ≤ s) (b : Bool) (p : Pt2) : SphereH s →L[ℝ] ℝ :=
  (exists_eval hs b p).choose

lemma eval_apply (hs : 2 ≤ s) (b : Bool) (p : Pt2) (u : SphereH s) :
    eval hs b p u = evalChartH s hs u b p := (exists_eval hs b p).choose_spec u

@[simp] lemma eval_smooth (hs : 2 ≤ s) (b : Bool) (p : Pt2) (f : SmoothSphereFn) :
    eval hs b p (smoothToSphereH s f) = f.chart b p := by
  rw [eval_apply, evalChartH_smooth]

lemma eval_ext (hs : 2 ≤ s) {u v : SphereH s}
    (h : ∀ b p, eval hs b p u = eval hs b p v) : u = v := by
  apply sub_eq_zero.mp
  apply eq_zero_of_evalChartH_eq_zero hs
  intro b p _
  rw [← eval_apply, map_sub, h, sub_self]

variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

lemma exists_lift (hs : 5 ≤ s) (hF : ContDiff ℝ smoothOrder F) :
    ∃ N : (I → SphereH s) → SphereH s, Continuous N ∧
      ∀ u b p, eval (by omega) b p (N u) = F (fun i => eval (by omega) b p (u i)) := by
  classical
  let i := level (I := I) s
  let _ : TopologicalSpace (I → SmoothSphereFn) := TopologicalSpace.induced i inferInstance
  have hi : IsDenseInducing i :=
    ⟨⟨rfl⟩, DenseRange.piMap (f := fun _ : I => smoothToSphereH s)
      (fun _ => denseRange_smoothToSphereH s)⟩
  let g := fun a => smoothToSphereH s (compose hF a)
  have ex : ∀ u, ∃ v, Tendsto g (comap i (𝓝 u)) (𝓝 v) := by
    intro u
    have := hi.comap_nhds_neBot u
    apply compose_high s (by omega) hF
    rw [max_eq_right hs]
    intro j
    exact ⟨u j, ((continuous_apply j).tendsto u).comp tendsto_comap⟩
  refine ⟨hi.extend g, hi.continuous_extend ex, ?_⟩
  intro u b p
  have := hi.comap_nhds_neBot u
  obtain ⟨v,hv⟩ := ex u
  rw [hi.extend_eq_of_tendsto hv]
  have ht : Tendsto i (comap i (𝓝 u)) (𝓝 u) := tendsto_comap
  have he := (eval (s := s) (by omega) b p).continuous
  have h₁ := (he.tendsto v).comp hv
  have h₂ := (hF.continuous.tendsto (fun j => eval (by omega) b p (u j))).comp
    (tendsto_pi_nhds.mpr fun j => (he.tendsto _).comp (((continuous_apply j).tendsto u).comp ht))
  apply tendsto_nhds_unique h₁
  simpa only [Function.comp_def, g, i, level, eval_smooth, compose, values] using! h₂

def lift (hs : 5 ≤ s) (hF : ContDiff ℝ smoothOrder F) : (I → SphereH s) → SphereH s :=
  (exists_lift hs hF).choose

lemma continuous_lift (hs : 5 ≤ s) (hF : ContDiff ℝ smoothOrder F) :
    Continuous (lift hs hF) := (exists_lift hs hF).choose_spec.1

@[simp] lemma eval_lift (hs : 5 ≤ s) (hF : ContDiff ℝ smoothOrder F)
    (u : I → SphereH s) (b : Bool) (p : Pt2) :
    eval (by omega) b p (lift hs hF u) = F (fun i => eval (by omega) b p (u i)) :=
  (exists_lift hs hF).choose_spec.2 u b p

end TruthMines.SubextremalKerrHorizonGluing.Superposition
