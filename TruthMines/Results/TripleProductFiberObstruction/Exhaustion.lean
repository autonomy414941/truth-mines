/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Assembly
public import TruthMines.Results.TripleProductFiberObstruction.ShellContinuity
public import TruthMines.Results.TripleProductFiberObstruction.UnitsCoordinates
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Taking an angular coefficient after compact exhaustion

Pull out the actual continuous function on the spectral torus, also
at singular parameters. Passing to subsequences in the two nested L²
spaces only requires convergence in the single channel being tested.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Filter Topology

variable {U : Type} [TopologicalSpace U] {D : InducingData}
  (d : Data D U) (c : Channel)

public lemma output_continuous [LocallyCompactSpace U] :
    Continuous (fun x : Label × U => output D d.A d.B d.h x.1 c x.2) := by
  let f (x : Label × U) (z : Units₀) :=
    (c.χ.char.toHom z.val : ℂ) * shell D d.A d.B d.h x.1 c.L (point c.m z) x.2
  have hf : Continuous (Function.uncurry f) :=
    ((continuous_char c.χ.char).comp continuous_snd).mul
      ((shell_continuous d.A d.B d.h c.L).comp
        ((continuous_fst.comp continuous_fst).prodMk
          (((continuous_point c.m).comp continuous_snd).prodMk
            (continuous_snd.comp continuous_fst))))
  have H := continuousOn_integral_of_compact_support (μ := unitMass) (f := f)
    (s := Set.univ) isCompact_univ hf.continuousOn (by simp)
  exact continuousOn_univ.mp H

private lemma output_eventually {r : ℕ → SectionLift U} (h : Exhausts d.h r) (p : Label) (u : U) :
    ∀ᶠ n in atTop, output D d.A d.B (r n) p c u = output D d.A d.B d.h p c u := by
  have hc := (isCompact_univ.image (continuous_point c.m)).prod (isCompact_singleton (x := u))
  filter_upwards [shell_eventually d.A d.B d.h c.L hc r h.1 h.2] with n hn
  unfold output angularIntegral
  apply integral_congr_ae
  filter_upwards with z
  rw [hn p (point c.m z) u ⟨⟨z,Set.mem_univ z,rfl⟩,rfl⟩]

variable [MeasurableSpace U] {μ : Measure Label} {ν : Measure U}

public lemma delivered_ae {w : Table μ ν} (h : Delivered d w) :
    ∀ᵐ p ∂μ, ∀ᵐ u ∂ν, w c p u = output D d.A d.B d.h p c u := by
  obtain ⟨r,s,he,h⟩ := h
  obtain ⟨ht,ha⟩ := h c
  obtain ⟨l,hl,hp⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hp,ae_all_iff.mpr ha] with p hpt hpa
  obtain ⟨k,hk,hu⟩ := (tendstoInMeasure_of_tendsto_Lp hpt).exists_seq_tendsto_ae
  filter_upwards [hu,ae_all_iff.mpr hpa] with u hut hua
  have hev := (hl.tendsto_atTop.comp hk.tendsto_atTop).eventually
    (output_eventually d c he p u)
  have hs : ∀ᶠ i in atTop, s (l (k i)) c p u = output D d.A d.B d.h p c u :=
    hev.mono fun i hi => (hua _).trans hi
  exact tendsto_nhds_unique hut (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hs))

end TruthMines.Results.TripleProductFiberObstruction.Chart
