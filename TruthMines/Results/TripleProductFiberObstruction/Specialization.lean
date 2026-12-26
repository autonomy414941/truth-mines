/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.ClosedOrbit
import TruthMines.Results.TripleProductFiberObstruction.AngularDensity
import TruthMines.Results.TripleProductFiberObstruction.Exhaustion
import TruthMines.Results.TripleProductFiberObstruction.Forward
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# From the Plancherel comparison to singular parameter values

The approximants need not have the symmetry of the limit. Work on
each angular channel separately. Use full support twice, then angular
inversion, before restricting at the first coordinate of a zeta slice.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory Filter Chart
open scoped Classical
open scoped Topology

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Label} {ν : Measure Y}

variable [TopologicalSpace Y] [LocallyCompactSpace Y] {D : InducingData}

private lemma rotate_continuous (a : Circle) : Continuous (rotate a) :=
  (continuous_const.mul continuous_fst).prodMk continuous_snd

private lemma output_rotate [ν.IsOpenPosMeasure] (hμ : ae μ = ae reference)
    (c : Channel) {w : Table μ ν} (hw : Stable (w c)) {d : Data D Y} (h : Delivered d w)
    (u : Y) (a : Circle) :
    (fun p => output D d.A d.B d.h (rotate a p) c u) =
      fun p => output D d.A d.B d.h p c u := by
  have : Measure.IsHaarMeasure reference := by unfold reference; infer_instance
  have hc := output_continuous d c
  apply Measure.eq_of_ae_eq (μ := reference) _
    (hc.comp ((rotate_continuous a).prodMk continuous_const))
    (hc.comp (continuous_id.prodMk continuous_const))
  rw [← hμ]
  have ho := delivered_ae d c h
  filter_upwards [hw a,ho,ae_rotate hμ a ho] with p hp he he'
  have hq : (fun y => output D d.A d.B d.h (rotate a p) c y) =
      fun y => output D d.A d.B d.h p c y := by
    apply Measure.eq_of_ae_eq (μ := ν) _
      (hc.comp (continuous_const.prodMk continuous_id))
      (hc.comp (continuous_const.prodMk continuous_id))
    filter_upwards [he,he'] with y hy hy'
    exact hy'.symm.trans (by rw [hp]; exact hy)
  exact congrFun hq u

omit [TopologicalSpace Y] [LocallyCompactSpace Y] in
private lemma initial {W : Probes D} {T : Test}
    (ht : ∀ p L t, forward D W T p L t = if L = 0 ∧ t ∈ window T.R then 1 else 0)
    (hμ : ae μ = ae reference) {b : Multiplicity ν} {v : Table μ ν}
    (hv : Input D W T b v) (c : Channel) : Stable (v c) := by
  intro a
  filter_upwards [hv c,ae_rotate hμ a (hv c)] with p hp ha
  rw [ha,hp]
  have he : forward D W T (rotate a p) c.L = forward D W T p c.L := by
    funext t
    rw [ht,ht]
  rw [he]

public theorem shell_eq [ν.IsOpenPosMeasure] {W : Probes D} {T : Test}
    (ht : ∀ p L t, forward D W T p L t = if L = 0 ∧ t ∈ window T.R then 1 else 0)
    (hμ : ae μ = ae reference) {d : Data D Y} (hd : Produced D W T μ ν d)
    (x y : Circle) (s : Side) (L : ℤ) (t : Kˣ) (u : Y) :
    shell D d.A d.B d.h (y,s) L t u = shell D d.A d.B d.h (x,s) L t u := by
  obtain ⟨b,v,w,hv,hw,h⟩ := hd
  have hs := stable_orbit hμ (initial ht hμ hv) hw
  have hc (p : Label) : Continuous (fun t => shell D d.A d.B d.h p L t u) :=
    (shell_continuous d.A d.B d.h L).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  refine congrFun (angular_injective (hc (y,s)) (hc (x,s)) L ?_) t
  intro m χ
  have he := congrFun (output_rotate hμ ⟨L,m,χ⟩ (hs _) h u (y/x)) (x,s)
  simpa only [rotate,div_mul_cancel,output] using he

public theorem information_eq (D : InducingData) (x y : Circle) (s : Side) :
    info D (y,s) = info D (x,s) := by
  simpa [rotate] using info_rotate D (y/x) (x,s)

public lemma null_of_finite_fibers {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {μ : Measure (Circle × X)}
    (hμ : ae μ = ae ((Measure.haar : Measure Circle).prod ν))
    {S : Set (Circle × X)} (hf : ∀ s : X, {y | (y,s) ∈ S}.Finite)
    (A : Set (Circle × X)) (hA : MeasurableSet A) (hAS : A ⊆ S) : μ A = 0 := by
  let : Nontrivial Circle := ⟨1, -1, fun h => by
    have := congrArg (fun x : Circle => (x : ℂ)) h
    norm_num at this⟩
  apply Measure.ae_le_iff_absolutelyContinuous.mp hμ.le
  rw [Measure.prod_apply_symm hA]
  have h0 (s : X) : Measure.haar ((fun x => (x,s)) ⁻¹' A) = 0 :=
    measure_mono_null (fun _ hy => hAS hy) ((hf s).measure_zero _)
  simp [h0]

public theorem zeta_eq [ν.IsOpenPosMeasure] {W : Probes D} {T : Test}
    (ht : ∀ p L t, forward D W T p L t = if L = 0 ∧ t ∈ window T.R then 1 else 0)
    (hμ : ae μ = ae reference) {d : Data D Y} (hd : Produced D W T μ ν d)
    {Z : Type} [MeasurableSpace Z] (slice : Slice Z Y)
    (x y : Circle) (s : Side) :
    zeta d slice (y,s) = zeta d slice (x,s) := by
  unfold zeta
  simp_rw [shell_eq ht hμ hd x y s,information_eq D x y s]

end TruthMines.Results.TripleProductFiberObstruction
