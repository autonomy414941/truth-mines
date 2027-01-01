module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Polyakov
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Adjacent-slice fundamental Polyakov increment

Use the native nonabelian Stokes ordered product on the wrapping rectangle
and the existing unitary Hilbert--Schmidt product defect estimate. This
retains all plaquette occurrences, rather than treating the winding paths
as independent edges.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

open _root_.MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.LinearAlgebra
open scoped BigOperators Matrix

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem halfTrace_conj (G A : SUN 2) :
    halfTrace (G * A * G⁻¹) = halfTrace A := by
  unfold halfTrace
  change (G.1 * A.1 * (G⁻¹).1).trace.re / 2 = _
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  change (((G⁻¹ * G).1 * A.1).trace.re / 2) = _
  rw [inv_mul_cancel]
  simp

private theorem hsNormSq_defect (A : SUN 2) :
    hsNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ)-A.1) = 4*(1-halfTrace A) := by
  rw [← hsNormSq_neg, neg_sub,
    unitary_hsNormSq_sub_one_eq_two_mul_defect (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1]
  norm_num [halfTrace]
  ring

private theorem hsNormSq_mapped_prod (l : List (SUN 2)) :
    (l.prod).1 = (l.map Subtype.val).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.prod_cons, List.map_cons, Submonoid.coe_mul, ih]

/-- The normalized trace difference is bounded by the actual unitary
relative defect. -/
theorem halfTrace_sub_sq_le (A B : SUN 2) :
    (halfTrace A - halfTrace B)^2 ≤ 2*(1-halfTrace (A*B⁻¹)) := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
  have hE : ((1 : Matrix (Fin 2) (Fin 2) ℂ)-(A*B⁻¹).1)*B.1 = B.1-A.1 := by
    rw [sub_mul, one_mul]
    change B.1 - (A*B⁻¹*B).1 = _
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have h := hsNormSq_mul_right_unitary
    ((1 : Matrix (Fin 2) (Fin 2) ℂ)-(A*B⁻¹).1) hU
  rw [hE, hsNormSq_defect] at h
  have hr (z : ℂ) : z.re^2 ≤ ‖z‖^2 := by
    rw [Complex.sq_norm]
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  have hh : 2*(halfTrace A-halfTrace B)^2 ≤ hsNormSq (B.1-A.1) := by
    simp only [halfTrace, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re,
      hsNormSq, Matrix.sub_apply]
    have h0 := hr (B.1 0 0 - A.1 0 0)
    have h1 := hr (B.1 1 1 - A.1 1 1)
    simp only [Complex.sub_re] at h0 h1
    nlinarith [sq_nonneg ((B.1 0 0).re-(A.1 0 0).re-
      ((B.1 1 1).re-(A.1 1 1).re)), sq_nonneg ‖B.1 0 1 - A.1 0 1‖,
      sq_nonneg ‖B.1 1 0 - A.1 1 0‖]
  linarith

omit [∀ μ, NeZero (L μ)] in
/-- Exact multisurface defect bound for the one-time-step wrapping rectangle. -/
theorem temporalRectangle_defect_le (U : GaugeConfig 2 L) (x : Site4D L)
    {d : Fin 4} (hd : 0 < d) (n : ℕ) :
    1-halfTrace (rectangleHolonomy U x 0 d 1 n) ≤
      (n:ℝ) * ∑ j ∈ Finset.range n,
        (1-halfTrace (plaquetteHolonomy U ⟨(shiftSiteN x d j,0,d),hd⟩)) := by
  let F (j : ℕ) : SUN 2 := straightHolonomy U d j x *
    plaquetteHolonomy U ⟨(shiftSiteN x d j,0,d),hd⟩ * (straightHolonomy U d j x)⁻¹
  let l := (List.range n).map F
  have hrect : rectangleHolonomy U x 0 d 1 n = l.prod := by
    rw [rectangleHolonomy_eq_ordered_surface_product U x hd]
    simp [l, F, List.range_succ, shiftSiteN_zero, straightHolonomy]
  have hU : ∀ M ∈ l.map Subtype.val, M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    intro M hM
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hM
    exact (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1
  have h := unitary_hsNormSq_one_sub_listProd_le (l.map Subtype.val) hU
  rw [← hsNormSq_mapped_prod, ← hrect, hsNormSq_defect] at h
  have hsum0 (f : ℕ → ℝ) (m : ℕ) :
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_range_succ, ih]
  have hsum : ((l.map Subtype.val).map (fun M => hsNormSq (1-M))).sum =
      4 * ∑ j ∈ Finset.range n,
        (1-halfTrace (plaquetteHolonomy U ⟨(shiftSiteN x d j,0,d),hd⟩)) := by
    simp only [List.map_map, l, Function.comp_def, hsNormSq_defect, F, halfTrace_conj]
    rw [hsum0, Finset.mul_sum]
  rw [hsum] at h
  simp only [l, List.length_map, List.length_range] at h
  linarith

omit [∀ μ, NeZero (L μ)] in
private theorem shiftSiteN_winds (x : Site4D L) (d : Fin 4) :
    shiftSiteN x d (L d) = x := by
  funext i
  by_cases hi : i=d
  · subst i; simp [shiftSiteN_coord]
  · simp [shiftSiteN_coord, hi]

omit [∀ μ, NeZero (L μ)] in
/-- True pointwise adjacent-slice fundamental winding-trace square bound. -/
theorem windingTrace_adjacent_sq_le (U : GaugeConfig 2 L) (x : Site4D L)
    {d : Fin 4} (hd : 0 < d) :
    (windingTrace d (shiftSite x 0) U - windingTrace d x U)^2 ≤
      2*(L d:ℝ)*∑ j ∈ Finset.range (L d),
        (1-halfTrace (plaquetteHolonomy U ⟨(shiftSiteN x d j,0,d),hd⟩)) := by
  let G := U (x,0)
  let A := G * straightHolonomy U d (L d) (shiftSite x 0) * G⁻¹
  let B := straightHolonomy U d (L d) x
  have hrect : rectangleHolonomy U x 0 d 1 (L d) = A*B⁻¹ := by
    simp [rectangleHolonomy, A, B, G, straightHolonomy, shiftSiteN_succ, shiftSiteN_zero,
      shiftSiteN_winds]
  have h := halfTrace_sub_sq_le A B
  rw [← hrect] at h
  have hh := temporalRectangle_defect_le U x hd (L d)
  simp only [A, B, halfTrace_conj, windingTrace] at h ⊢
  linarith

/-- Finite-cylinder adjacent second moment. Translation invariance of the
actual Wilson law replaces each strip plaquette expectation by one temporal
plaquette expectation. -/
theorem windingTrace_adjacent_expectation_le (β : ℝ) (x : Site4D L)
    {d : Fin 4} (hd : 0 < d) :
    wilsonExpectation 2 L β (fun U =>
      (windingTrace d (shiftSite x 0) U - windingTrace d x U)^2) ≤
        2*(L d:ℝ)^2 * wilsonExpectation 2 L β
          (fun U => 1-halfTrace (plaquetteHolonomy U ⟨(x,0,d),hd⟩)) := by
  let e (y : Site4D L) (U : GaugeConfig 2 L) :=
    1-halfTrace (plaquetteHolonomy U ⟨(y,0,d),hd⟩)
  have hc (y : Site4D L) : Continuous (e y) :=
    continuous_const.sub (continuous_halfTrace.comp (continuous_plaquetteHolonomy _))
  have ht (y : Site4D L) : wilsonExpectation 2 L β (e y) = wilsonExpectation 2 L β (e x) := by
    rw [← wilsonExpectation_translateConfig β (y-x) (F := e x) (hc x)]
    simp only [e, plaquetteHolonomy_translateConfig, translatePlaquetteEquiv_mk]
    rw [show x+(y-x)=y by abel]
  have hi (y : Site4D L) : Integrable (e y) (wilsonMeasure 2 L β) :=
    (hc y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : Integrable (fun U : GaugeConfig 2 L =>
      (windingTrace d (shiftSite x 0) U - windingTrace d x U)^2) (wilsonMeasure 2 L β) :=
    (((continuous_windingTrace d (shiftSite x 0)).sub (continuous_windingTrace d x)).pow 2
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono hdiff
    ((integrable_finsetSum _ (fun j _ => hi (shiftSiteN x d j))).const_mul (2*(L d:ℝ)))
    (fun U => windingTrace_adjacent_sq_le U x hd)
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi (shiftSiteN x d j))] at hh
  simp_rw [integral_wilsonMeasure, ht] at hh
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  change _ ≤ 2*(L d:ℝ)^2 * wilsonExpectation 2 L β (e x)
  convert hh using 1; ring

end TruthMines.Results.YangMills4DMassGap.PolyakovCeiling
