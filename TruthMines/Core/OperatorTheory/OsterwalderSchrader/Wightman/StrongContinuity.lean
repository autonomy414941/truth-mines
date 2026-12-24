module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Representation
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Cyclicity

/-! # Strong continuity in the actual affine Poincare parameters -/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped SchwartzMap Topology

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

theorem Poincare.ext_apply {g h : Poincare} (he : ∀ x, g.apply x = h.apply x) : g = h := by
  have ht : g.translation = h.translation := by simpa [Poincare.apply] using he 0
  have hl : g.lorentz.linear = h.lorentz.linear := by
    apply ContinuousLinearEquiv.ext
    funext x
    apply add_right_cancel (b := g.translation)
    simpa [Poincare.apply, ← ht] using he x
  rcases g with ⟨⟨Rg,mg,pg,fg⟩,a⟩
  rcases h with ⟨⟨Rh,mh,ph,fh⟩,b⟩
  change a = b at ht
  change Rg = Rh at hl
  subst b
  subst Rh
  rfl

theorem Poincare.identity_comp (g : Poincare) :
    Poincare.identity.comp g = g := by apply Poincare.ext_apply; intro x; simp

theorem Poincare.comp_identity (g : Poincare) :
    g.comp Poincare.identity = g := by apply Poincare.ext_apply; intro x; simp

theorem Poincare.comp_assoc (g h k : Poincare) :
    (g.comp h).comp k = g.comp (h.comp k) := by
  apply Poincare.ext_apply
  intro x
  simp

theorem Poincare.comp_inverse (g : Poincare) : g.comp g.inverse = Poincare.identity := by
  apply Poincare.ext_apply
  intro x
  simp

private theorem Poincare.comp_relative (g h : Poincare) : g.comp (g.inverse.comp h) = h := by
  rw [← Poincare.comp_assoc, Poincare.comp_inverse, Poincare.identity_comp]

private theorem diagonalMap_tendsto {ι : Type*} {l : Filter ι} (n : ℕ)
    (R : ι → Euclidean4 ≃L[ℝ] Euclidean4)
    (hR : Tendsto (fun i => (R i).toContinuousLinearMap) l
      (𝓝 (ContinuousLinearMap.id ℝ Euclidean4))) :
    Tendsto (fun i => (ContinuousLinearEquiv.piCongrRight
        (fun _ : Fin n => R i)).toContinuousLinearMap) l
      (𝓝 (ContinuousLinearMap.id ℝ (Fin n → Euclidean4))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hR ε hε)] with i hi
  rw [dist_eq_norm] at hi ⊢
  apply lt_of_le_of_lt _ hi
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  change ‖R i (x j) - x j‖ ≤ _
  calc
    _ ≤ ‖(R i).toContinuousLinearMap - ContinuousLinearMap.id ℝ Euclidean4‖ * ‖x j‖ :=
      ((R i).toContinuousLinearMap - ContinuousLinearMap.id ℝ Euclidean4).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)

theorem actTest_tendsto_identity {ι : Type*} {l : Filter ι} (g : ι → Poincare)
    (hR : Tendsto (fun i => (g i).lorentz.linear.symm.toContinuousLinearMap) l
      (𝓝 (ContinuousLinearMap.id ℝ Euclidean4)))
    (ha : Tendsto (fun i => (g i).translation) l (𝓝 0)) (n : ℕ) (f : Test n) :
    Tendsto (fun i => actTest (g i) n f) l (𝓝 f) := by
  have hlin := linear_pullback_tendsto
    (fun i => ContinuousLinearEquiv.piCongrRight
      (fun _ : Fin n => (g i).lorentz.linear.symm))
    (diagonalMap_tendsto n (fun i => (g i).lorentz.linear.symm) hR) f
  have hshift0 : Continuous (fun a : Euclidean4 => (fun _ : Fin n => a)) :=
    continuous_pi fun _ => continuous_id
  have hshift : Tendsto (fun i => fun _ : Fin n => (g i).translation) l (𝓝 0) := by
    exact (hshift0.tendsto 0).comp ha
  exact translate_tendsto hlin hshift

variable {W : DistributionFamily} (d : Axioms W)

theorem unitary_tendsto_identity {ι : Type*} {l : Filter ι} (g : ι → Poincare)
    (hR : Tendsto (fun i => (g i).lorentz.linear.symm.toContinuousLinearMap) l
      (𝓝 (ContinuousLinearMap.id ℝ Euclidean4)))
    (ha : Tendsto (fun i => (g i).translation) l (𝓝 0)) (z : Hilbert (positivity d)) :
    Tendsto (fun i => unitary d (g i) z) l (𝓝 z) := by
  have hp (p : Polynomial) : Tendsto (fun i => unitary d (g i) (quantize (positivity d) p))
      l (𝓝 (quantize (positivity d) p)) := by
    induction p using Finsupp.induction_linear with
    | zero =>
        simp only [map_zero]
        exact tendsto_const_nhds
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | single x a =>
        have ht := (testVector_continuous (positivity d) x.degree).tendsto x.test |>.comp
          (actTest_tendsto_identity g hR ha x.degree x.test)
        have h := (tendsto_const_nhds (x:=a)).smul ht
        have hz (i : ι) :
            unitary d (g i) (quantize (positivity d) (Finsupp.single x a)) =
              a • testVectorLinear (positivity d) x.degree (actTest (g i) x.degree x.test) := by
          rw [unitary_quantize, actPolynomial_single]
          change quantize (positivity d) (Finsupp.single (x.act (g i)) a) = _
          have he : Finsupp.single (x.act (g i)) a = a • basis (x.act (g i)) := by simp [basis]
          rw [he, map_smul]
          rfl
        have he : quantize (positivity d) (Finsupp.single x a) =
            a • testVectorLinear (positivity d) x.degree x.test := by
          have hh : Finsupp.single x a = a • basis x := by simp [basis]
          rw [hh, map_smul]
          rfl
        rw [he]
        exact h.congr' (Eventually.of_forall fun i => by rw [← he]; exact (hz i).symm)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨y, hy, hyε⟩ := Metric.mem_closure_iff.mp
    ((denseRange_quantize (positivity d)) z) (ε/3) (by positivity)
  obtain ⟨p,rfl⟩ := hy
  filter_upwards [Metric.tendsto_nhds.1 (hp p) (ε/3) (by positivity)] with i hi
  calc
    dist (unitary d (g i) z) z ≤ dist (unitary d (g i) z)
        (unitary d (g i) (quantize (positivity d) p)) +
        dist (unitary d (g i) (quantize (positivity d) p)) z := dist_triangle _ _ _
    _ ≤ dist z (quantize (positivity d) p) +
        (dist (unitary d (g i) (quantize (positivity d) p)) (quantize (positivity d) p) +
          dist (quantize (positivity d) p) z) := by
          rw [(unitary d (g i)).isometry.dist_eq]
          exact add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by
      have hyε' := hyε
      rw [dist_comm] at hyε'
      linarith

/-- Inverse-linear and translation coordinates give the ordinary affine
group topology (the inverse-linear coordinate is equivalent to the
linear coordinate on the general linear group). -/
instance : TopologicalSpace Poincare :=
  TopologicalSpace.induced (fun g : Poincare => (g.lorentz.linear.symm.toContinuousLinearMap,g.translation)) inferInstance

theorem unitary_strong_continuous (z : Hilbert (positivity d)) :
    Continuous (fun g : Poincare => unitary d g z) := by
  rw [continuous_iff_continuousAt]
  intro g
  let h : Poincare → Poincare := fun k => g.inverse.comp k
  have hc : Continuous (fun g : Poincare =>
      (g.lorentz.linear.symm.toContinuousLinearMap,g.translation)) := continuous_induced_dom
  have hR : Tendsto (fun k => (h k).lorentz.linear.symm.toContinuousLinearMap)
      (𝓝 g) (𝓝 (ContinuousLinearMap.id ℝ Euclidean4)) := by
    have hcomp : Continuous (fun k : Poincare =>
        k.lorentz.linear.symm.toContinuousLinearMap.comp g.lorentz.linear.toContinuousLinearMap) :=
      (continuous_id.clm_comp continuous_const).comp hc.fst
    have h0 : g.lorentz.linear.symm.toContinuousLinearMap.comp
        g.lorentz.linear.toContinuousLinearMap = ContinuousLinearMap.id ℝ Euclidean4 := by
      ext x
      simp
    have hx := hcomp.tendsto g
    rw [h0] at hx
    apply hx.congr'
    filter_upwards [] with k
    ext x
    rfl
  have ha : Tendsto (fun k => (h k).translation) (𝓝 g) (𝓝 0) := by
    have hc' : Continuous (fun k : Poincare => g.lorentz.linear.symm (k.translation-g.translation)) :=
      g.lorentz.linear.symm.continuous.comp (hc.snd.sub continuous_const)
    simpa [h, Poincare.comp, Poincare.inverse, Lorentz.inverse, sub_eq_add_neg, map_add] using hc'.tendsto g
  have ht := ((unitary d g).continuous.tendsto z).comp (unitary_tendsto_identity d h hR ha z)
  exact ht.congr' (Eventually.of_forall fun k => by
    simp [Function.comp_def, unitary_comp, h, Poincare.comp_relative])

theorem translation_unitary_continuous (z : Hilbert (positivity d)) :
    Continuous (fun a : Euclidean4 => unitary d (Poincare.translate a) z) := by
  apply (unitary_strong_continuous d z).comp
  apply continuous_induced_rng.2
  exact (continuous_const (y:=Lorentz.identity.linear.symm.toContinuousLinearMap)).prodMk (continuous_id (X:=Euclidean4))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
