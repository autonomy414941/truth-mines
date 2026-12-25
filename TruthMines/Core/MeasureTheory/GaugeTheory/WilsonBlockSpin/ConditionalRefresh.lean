module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.HaarRefresh
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.SourceMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing

/-! # Conditional Haar regeneration for the actual finite Wilson law

A set of distinct links meeting each elementary plaquette in at most one
link has an exactly factorized conditional action. Each local weight has
a uniformly positive Haar component, even at arbitrary finite coupling.
The resulting contraction of coordinate-centered observables is independent
of the size of the other lattice directions.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Function Set
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockMixing
open WilsonPolymer WilsonGradient
variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The independent sets of the actual plaquette-neighbor link graph,
expressed using its four marked occurrences. Repeated occurrences of
the same link on a thin torus are allowed. -/
def FaceIndependent (S : Finset (Link4D L)) : Prop :=
  ∀ (p : Plaquette4D L) (i j : Fin 4), plaquetteEdge p i ∈ S →
    plaquetteEdge p j ∈ S → plaquetteEdge p i = plaquetteEdge p j

private theorem continuous_integrable_compact' {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_assemble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset (Link4D L)) (F : GaugeConfig N L → E)
    (hF : Integrable F (configHaar N L)) :
    (∫ U, F U ∂configHaar N L) =
      ∫ v : ChordLinkSub S → SUN N, ∫ u : ForestLinkSub S → SUN N,
        F (assembleForestChordCfg S u v) ∂forestHaar N S ∂chordHaar N S := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (InForest S)
  have hmp : MeasurePreserving e (configHaar N L) ((forestHaar N S).prod (chordHaar N S)) := by
    unfold configHaar forestHaar chordHaar
    exact measurePreserving_piEquivPiSubtypeProd _ _
  have he (p : (ForestLinkSub S → SUN N) × (ChordLinkSub S → SUN N)) :
      e.symm p = assembleForestChordCfg S p.1 p.2 := by
    funext d
    by_cases hd : d ∈ S
    · rw [assembleForestChordCfg_mem S _ _ hd]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
        (fun _ : Link4D L => SUN N) (InForest S) p hd
    · rw [assembleForestChordCfg_notMem S _ _ hd]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
        (fun _ : Link4D L => SUN N) (InForest S) p hd
  rw [← hmp.symm.integral_comp' F]
  have hI : Integrable (fun p => F (e.symm p)) ((forestHaar N S).prod (chordHaar N S)) :=
    hmp.symm.integrable_comp_of_integrable hF
  rw [integral_prod_symm _ hI]
  simp_rw [he]

private theorem continuous_assemble_left (S : Finset (Link4D L)) (v : ChordLinkSub S → SUN N) :
    Continuous (fun u : ForestLinkSub S → SUN N => assembleForestChordCfg S u v) := by
  apply continuous_pi
  intro d
  by_cases h : d ∈ S
  · simp_rw [assembleForestChordCfg_mem S _ _ h]
    exact continuous_apply (⟨d,h⟩ : ForestLinkSub S)
  · simp_rw [assembleForestChordCfg_notMem S _ _ h]
    exact continuous_const

private theorem assemble_update (S : Finset (Link4D L)) (u : ForestLinkSub S → SUN N)
    (v : ChordLinkSub S → SUN N) (i : ForestLinkSub S) (a : SUN N) :
    assembleForestChordCfg S (Function.update u i a) v =
      Function.update (assembleForestChordCfg S u v) i.val a := by
  funext d
  by_cases h : d ∈ S
  · rw [assembleForestChordCfg_mem S _ _ h]
    by_cases hd : d = i.val
    · subst d; simp
    · rw [Function.update_of_ne hd, assembleForestChordCfg_mem S _ _ h,
        Function.update_of_ne (fun he : (⟨d,h⟩ : ForestLinkSub S) = i => hd (congrArg Subtype.val he))]
  · rw [assembleForestChordCfg_notMem S _ _ h, Function.update_of_ne
      (fun he : d = i.val => h (by rw [he]; exact i.property)), assembleForestChordCfg_notMem S _ _ h]

private theorem sourceFaces_disjoint (S : Finset (Link4D L)) (hS : FaceIndependent S)
    {i j : ForestLinkSub S} (hij : i ≠ j) :
    Disjoint (sourceFaces ({i.val} : Finset (Link4D L)))
      (sourceFaces ({j.val} : Finset (Link4D L))) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨a,ha⟩ := (mem_sourceFaces _ _).mp hp
  obtain ⟨c,hc⟩ := (mem_sourceFaces _ _).mp hq
  rw [Finset.mem_singleton] at ha hc
  apply hij
  apply Subtype.ext
  rw [← ha, ← hc]
  exact hS p a c (ha ▸ i.property) (hc ▸ j.property)

private theorem sourceFaces_eq_biUnion (S : Finset (Link4D L)) :
    sourceFaces S = (Finset.univ : Finset (ForestLinkSub S)).biUnion
      (fun i => sourceFaces ({i.val} : Finset (Link4D L))) := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,ha⟩ := (mem_sourceFaces _ _).mp hp
    exact Finset.mem_biUnion.mpr ⟨⟨plaquetteEdge p a,ha⟩,Finset.mem_univ _,
      (mem_sourceFaces _ _).mpr ⟨a,Finset.mem_singleton_self _⟩⟩
  · intro hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a,ha⟩ := (mem_sourceFaces _ _).mp hi
    exact (mem_sourceFaces _ _).mpr ⟨a,by simpa using Finset.mem_singleton.mp ha ▸ i.property⟩

private theorem defect_on_other_faces (S : Finset (Link4D L)) (u : ForestLinkSub S → SUN N)
    (v : ChordLinkSub S → SUN N) {p : Plaquette4D L}
    (hp : p ∉ sourceFaces S) :
    plaquetteActionDefect (assembleForestChordCfg S u v) p =
      plaquetteActionDefect (assembleForestChordCfg S (fun _ => 1) v) p := by
  unfold plaquetteActionDefect
  rw [plaquetteHolonomy_eq_of_edge_agreement]
  intro a
  have h : plaquetteEdge p a ∉ S := fun h => hp ((mem_sourceFaces _ _).mpr ⟨a,h⟩)
  simp only [assembleForestChordCfg_notMem S _ _ h]

private theorem defect_on_single_face (S : Finset (Link4D L)) (hS : FaceIndependent S)
    (u : ForestLinkSub S → SUN N) (v : ChordLinkSub S → SUN N) (i : ForestLinkSub S)
    {p : Plaquette4D L} (hp : p ∈ sourceFaces ({i.val} : Finset (Link4D L))) :
    plaquetteActionDefect (assembleForestChordCfg S u v) p =
      plaquetteActionDefect (Function.update (assembleForestChordCfg S (fun _ => 1) v) i.val (u i)) p := by
  obtain ⟨a,ha⟩ := (mem_sourceFaces _ _).mp hp
  rw [Finset.mem_singleton] at ha
  unfold plaquetteActionDefect
  rw [plaquetteHolonomy_eq_of_edge_agreement]
  intro c
  by_cases hc : plaquetteEdge p c ∈ S
  · have he : plaquetteEdge p c = i.val := (hS p c a hc (ha ▸ i.property)).trans ha
    rw [he, Function.update_self, assembleForestChordCfg_mem S _ _ i.property]
  · have hn : plaquetteEdge p c ≠ i.val := fun h => hc (h ▸ i.property)
    rw [Function.update_of_ne hn, assembleForestChordCfg_notMem S _ _ hc,
      assembleForestChordCfg_notMem S _ _ hc]

private def conditionalWeight (S : Finset (Link4D L)) (β : ℝ)
    (v : ChordLinkSub S → SUN N) (i : ForestLinkSub S) : C(SUN N, ℝ) where
  toFun a := Real.exp (-β * ∑ p ∈ sourceFaces ({i.val} : Finset (Link4D L)),
    plaquetteActionDefect (Function.update (assembleForestChordCfg S (fun _ => 1) v) i.val a) p)
  continuous_toFun := by
    apply Real.continuous_exp.comp
    apply continuous_const.mul
    apply continuous_finsetSum
    intro p _
    apply (continuous_plaquetteActionDefect p).comp
    apply continuous_pi
    intro e
    by_cases h : e = i.val
    · subst e
      have he : (fun a => Function.update (assembleForestChordCfg S (fun _ => 1) v) i.val a i.val) =
          (id : SUN N → SUN N) := by funext a; simp
      rw [he]; exact continuous_id
    · simp_rw [Function.update_of_ne h]
      exact continuous_const

private def outsideWeight (S : Finset (Link4D L)) (β : ℝ)
    (v : ChordLinkSub S → SUN N) : ℝ :=
  Real.exp (-β * ∑ p ∈ Finset.univ \ sourceFaces S,
    plaquetteActionDefect (assembleForestChordCfg S (fun _ => 1) v) p)

private theorem boltzmannWeight_factor (S : Finset (Link4D L)) (hS : FaceIndependent S) (β : ℝ)
    (u : ForestLinkSub S → SUN N) (v : ChordLinkSub S → SUN N) :
    boltzmannWeight β (assembleForestChordCfg S u v) =
      outsideWeight S β v * ∏ i : ForestLinkSub S, conditionalWeight S β v i (u i) := by
  have hsum : (∑ p : Plaquette4D L, plaquetteActionDefect (assembleForestChordCfg S u v) p) =
      (∑ p ∈ Finset.univ \ sourceFaces S,
        plaquetteActionDefect (assembleForestChordCfg S (fun _ => 1) v) p) +
        ∑ i : ForestLinkSub S, ∑ p ∈ sourceFaces ({i.val} : Finset (Link4D L)),
          plaquetteActionDefect (Function.update (assembleForestChordCfg S (fun _ => 1) v) i.val (u i)) p := by
    have hout : (∑ p ∈ Finset.univ \ sourceFaces S,
        plaquetteActionDefect (assembleForestChordCfg S u v) p) =
        (∑ p ∈ Finset.univ \ sourceFaces S,
          plaquetteActionDefect (assembleForestChordCfg S (fun _ => 1) v) p) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact defect_on_other_faces S u v (Finset.mem_sdiff.mp hp).2
    have hin : (∑ p ∈ sourceFaces S, plaquetteActionDefect (assembleForestChordCfg S u v) p) =
        ∑ i : ForestLinkSub S, ∑ p ∈ sourceFaces ({i.val} : Finset (Link4D L)),
          plaquetteActionDefect (Function.update (assembleForestChordCfg S (fun _ => 1) v) i.val (u i)) p := by
      rw [sourceFaces_eq_biUnion S, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro p hp
        exact defect_on_single_face S hS u v i hp
      · intro i _ j _ hij
        exact sourceFaces_disjoint S hS hij
    rw [← hout, ← hin, Finset.sum_sdiff (Finset.subset_univ (sourceFaces S))]
  have hAct : wilsonAction β (assembleForestChordCfg S u v) =
      β * ∑ p : Plaquette4D L, plaquetteActionDefect (assembleForestChordCfg S u v) p := rfl
  rw [boltzmannWeight, hAct, hsum, ← neg_mul, mul_add, Real.exp_add]
  change Real.exp _ * Real.exp _ = _
  rw [show Real.exp (-β * ∑ p ∈ Finset.univ \ sourceFaces S,
      plaquetteActionDefect (assembleForestChordCfg S (fun _ => 1) v) p) = outsideWeight S β v from rfl]
  congr 1
  simp only [conditionalWeight, ContinuousMap.coe_mk]
  rw [← Real.exp_sum, Finset.mul_sum]

/-- Uniform Haar regeneration fraction at arbitrary finite real Wilson
coupling; no strong-coupling assumption is used. -/
def wilsonHaarFraction (β : ℝ) : ℝ := Real.exp (-24 * |β|)

theorem wilsonHaarFraction_pos (β : ℝ) : 0 < wilsonHaarFraction β := Real.exp_pos _

theorem wilsonHaarFraction_le_one (β : ℝ) : wilsonHaarFraction β ≤ 1 := by
  unfold wilsonHaarFraction
  apply Real.exp_le_one_iff.mpr
  have h : 0 ≤ 24 * |β| := by positivity
  linarith

private theorem conditionalWeight_bounds (hN : 1 ≤ N) (S : Finset (Link4D L)) (β : ℝ)
    (v : ChordLinkSub S → SUN N) (i : ForestLinkSub S) (a : SUN N) :
    Real.exp (-12 * |β|) ≤ conditionalWeight S β v i a ∧
      conditionalWeight S β v i a ≤ Real.exp (12 * |β|) := by
  let A := sourceFaces ({i.val} : Finset (Link4D L))
  let U := Function.update (assembleForestChordCfg S (fun _ => 1) v) i.val a
  have hcard : A.card ≤ 6 := by simpa [A] using card_sourceFaces_le ({i.val} : Finset (Link4D L))
  have hn : 0 ≤ ∑ p ∈ A, plaquetteActionDefect U p :=
    Finset.sum_nonneg fun p _ => (plaquetteActionDefect_bounds hN U p).1
  have hu : ∑ p ∈ A, plaquetteActionDefect U p ≤ 12 := by
    calc
      _ ≤ ∑ _p ∈ A, (2 : ℝ) := Finset.sum_le_sum fun p _ => (plaquetteActionDefect_bounds hN U p).2
      _ ≤ 12 := by simp; exact_mod_cast (by omega : A.card * 2 ≤ 12)
  have hb : |(-β) * ∑ p ∈ A, plaquetteActionDefect U p| ≤ 12 * |β| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hn, mul_comm _ (∑ _ ∈ _, _)]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg β)
  change _ ≤ Real.exp (-β * ∑ p ∈ A, plaquetteActionDefect U p) ∧ _ ≤ _
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr (abs_le.mp hb).2⟩
  linarith [(abs_le.mp hb).1]

private theorem conditionalWeight_minor (hN : 1 ≤ N) (S : Finset (Link4D L)) (β : ℝ)
    (v : ChordLinkSub S → SUN N) (i : ForestLinkSub S) (a : SUN N) :
    wilsonHaarFraction β * (∫ g, conditionalWeight S β v i g ∂sunHaar N) ≤
      conditionalWeight S β v i a := by
  have hm : (∫ g, conditionalWeight S β v i g ∂sunHaar N) ≤ Real.exp (12 * |β|) := by
    have h := integral_mono (μ := sunHaar N) (continuous_integrable_compact' (conditionalWeight S β v i).continuous)
      (integrable_const (Real.exp (12 * |β|)))
      (fun g => (conditionalWeight_bounds hN S β v i g).2)
    simpa [Measure.real] using h
  calc
    _ ≤ wilsonHaarFraction β * Real.exp (12 * |β|) :=
      mul_le_mul_of_nonneg_left hm (wilsonHaarFraction_pos β).le
    _ = Real.exp (-12 * |β|) := by rw [wilsonHaarFraction, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := (conditionalWeight_bounds hN S β v i a).1

private theorem conditional_centered_numerator_bound (hN : 1 ≤ N)
    (S : Finset (Link4D L)) (hS : FaceIndependent S) (β M : ℝ)
    (F : C(GaugeConfig N L, ℂ)) (hM : ∀ U, ‖F U‖ ≤ M)
    (hF : ∀ e ∈ S, ∀ U, (∫ a, F (Function.update U e a) ∂sunHaar N) = 0)
    (v : ChordLinkSub S → SUN N) :
    ‖∫ u : ForestLinkSub S → SUN N,
      F (assembleForestChordCfg S u v) * (boltzmannWeight β (assembleForestChordCfg S u v) : ℂ)
        ∂forestHaar N S‖ ≤
      M * (1 - wilsonHaarFraction β) ^ S.card *
        ∫ u : ForestLinkSub S → SUN N, boltzmannWeight β (assembleForestChordCfg S u v)
          ∂forestHaar N S := by
  let f : C(ForestLinkSub S → SUN N, ℂ) :=
    ⟨fun u => F (assembleForestChordCfg S u v), F.continuous.comp (continuous_assemble_left S v)⟩
  let w := conditionalWeight S β v
  let z (i : ForestLinkSub S) := ∫ a, w i a ∂sunHaar N
  let C := outsideWeight S β v
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hcenter (i : ForestLinkSub S) (u : ForestLinkSub S → SUN N) :
      (∫ a, f (Function.update u i a) ∂sunHaar N) = 0 := by
    change (∫ a, F (assembleForestChordCfg S (Function.update u i a) v) ∂sunHaar N) = _
    simp_rw [assemble_update]
    exact hF i.val i.property _
  have hB := norm_integral_weighted_centered_le f w (wilsonHaarFraction β) M
    (wilsonHaarFraction_pos β).le (wilsonHaarFraction_le_one β) (fun _ => hM _)
    (fun i a => (Real.exp_pos _).le) (conditionalWeight_minor hN S β v) hcenter
  have hmass : (∫ u : ForestLinkSub S → SUN N, boltzmannWeight β (assembleForestChordCfg S u v)
      ∂forestHaar N S) = C * ∏ i, z i := by
    simp_rw [boltzmannWeight_factor S hS β, ← show C = outsideWeight S β v from rfl]
    rw [integral_const_mul]
    change _ = _
    rw [forestHaar, integral_fintype_prod_eq_prod]
  rw [hmass]
  have hfactor : (fun u : ForestLinkSub S → SUN N =>
      F (assembleForestChordCfg S u v) * (boltzmannWeight β (assembleForestChordCfg S u v) : ℂ)) =
      fun u => (C : ℂ) * (f u * ∏ i, (w i (u i) : ℂ)) := by
    funext u
    rw [boltzmannWeight_factor S hS β, Complex.ofReal_mul, Complex.ofReal_prod]
    change f u * ((C : ℂ) * ∏ i, (w i (u i) : ℂ)) = _
    ring
  rw [hfactor, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
  have hcard : Fintype.card (ForestLinkSub S) = S.card := by
    let E : ForestLinkSub S ≃ ↥S :=
      { toFun := fun x => ⟨x.val,x.property⟩
        invFun := fun x => ⟨x.val,x.property⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    exact (Fintype.card_congr E).trans (Fintype.card_coe S)
  change ‖(∫ u, f u * (∏ j, (w j (u j) : ℂ)) ∂forestHaar N S)‖ ≤ _ at hB
  rw [hcard] at hB
  calc
    _ ≤ C * (M * (1 - wilsonHaarFraction β) ^ S.card * ∏ i, z i) :=
      mul_le_mul_of_nonneg_left hB hC
    _ = _ := by ring

/-- The finite-volume perimeter contraction theorem in its
coordinate-centered form. The expectation is of the native normalized
Wilson Gibbs measure, not a surrogate product measure. -/
theorem norm_wilsonExpectation_centered_le (hN : 1 ≤ N)
    (S : Finset (Link4D L)) (hS : FaceIndependent S) (β M : ℝ)
    (F : C(GaugeConfig N L, ℂ)) (hM : ∀ U, ‖F U‖ ≤ M)
    (hF : ∀ e ∈ S, ∀ U, (∫ a, F (Function.update U e a) ∂sunHaar N) = 0) :
    ‖∫ U, F U ∂wilsonMeasure N L β‖ ≤ M * (1 - wilsonHaarFraction β) ^ S.card := by
  let G (U : GaugeConfig N L) := F U * (boltzmannWeight β U : ℂ)
  let W : GaugeConfig N L → ℝ := boltzmannWeight β
  let Z := partitionFunction N L β
  let A := M * (1 - wilsonHaarFraction β) ^ S.card
  have hZ : 0 < Z := partitionFunction_pos N L β
  have hG : Integrable G (configHaar N L) :=
    continuous_integrable_compact' (F.continuous.mul (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)))
  have hW : Integrable W (configHaar N L) := continuous_integrable_compact' (continuous_boltzmannWeight β)
  have hiG := integral_assemble S G hG
  have hiW := integral_assemble S W hW
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (InForest S)
  have hmp : MeasurePreserving e (configHaar N L) ((forestHaar N S).prod (chordHaar N S)) := by
    unfold configHaar forestHaar chordHaar
    exact measurePreserving_piEquivPiSubtypeProd _ _
  have he (p : (ForestLinkSub S → SUN N) × (ChordLinkSub S → SUN N)) :
      e.symm p = assembleForestChordCfg S p.1 p.2 := by
    funext d
    by_cases hd : d ∈ S
    · rw [assembleForestChordCfg_mem S _ _ hd]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
        (fun _ : Link4D L => SUN N) (InForest S) p hd
    · rw [assembleForestChordCfg_notMem S _ _ hd]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
        (fun _ : Link4D L => SUN N) (InForest S) p hd
  have hGprod := hmp.symm.integrable_comp_of_integrable hG
  have hWprod := hmp.symm.integrable_comp_of_integrable hW
  have hz : (∫ U, W U ∂configHaar N L) = Z := rfl
  have hnum : ‖∫ U, G U ∂configHaar N L‖ ≤ A * Z := by
    rw [hiG, ← hz, hiW]
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    apply integral_mono
    · have hh := hGprod.integral_prod_right
      simpa only [Function.comp_apply, he] using hh.norm
    · have hh := hWprod.integral_prod_right
      simpa only [Function.comp_apply, he] using hh.const_mul A
    · exact conditional_centered_numerator_bound hN S hS β M F hM hF
  rw [integral_wilsonMeasure_complex, wilsonExpectationC]
  simp_rw [mul_comm (↑(boltzmannWeight β _) : ℂ)]
  change ‖(∫ U, G U ∂configHaar N L) / (Z : ℂ)‖ ≤ A
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  exact (div_le_iff₀ hZ).mpr hnum

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockMixing
