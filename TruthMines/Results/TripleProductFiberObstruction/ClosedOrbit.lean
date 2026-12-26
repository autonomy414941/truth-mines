/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Operators
import TruthMines.Results.TripleProductFiberObstruction.Characters
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# A closed subspace for the entire algebra

Use each rotation of the moving circle separately. The actual density on
the torus need not be rotation invariant. Its null sets suffice. For the
Hankel step the rotation on the input is the inverse rotation on the output.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory Filter
open scoped Topology

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Label} {ν : Measure Y}

local instance : Measure.IsHaarMeasure reference := by
  unfold reference
  infer_instance

@[expose] public def rotate (a : Circle) (p : Label) : Label := (a * p.1, p.2)

public lemma ae_rotate (hμ : ae μ = ae reference) (a : Circle)
    {P : Label → Prop} (h : ∀ᵐ p ∂μ, P p) : ∀ᵐ p ∂μ, P (rotate a p) := by
  rw [hμ] at h ⊢
  have hm := (measurePreserving_mul_left reference (a,1)).quasiMeasurePreserving
  convert hm.ae h using 1
  funext p
  change P (a * p.1, p.2) = P (a * p.1, 1 * p.2)
  rw [one_mul]

private lemma ae_invert (hμ : ae μ = ae reference)
    {P : Label → Prop} (h : ∀ᵐ p ∂μ, P p) : ∀ᵐ p ∂μ, P p⁻¹ := by
  rw [hμ] at h ⊢
  exact (quasiMeasurePreserving_inv reference).ae h

private lemma same_product (a : Circle) (p : Label) :
    twists (rotate a p) 0 * twists (rotate a p) 1 = twists p 0 * twists p 1 := by
  unfold twists
  rw [inducing_mul, inducing_mul]
  rfl

public lemma info_rotate (D : InducingData) (a : Circle) (p : Label) :
    info D (rotate a p) = info D p := by
  have hc := determinant_fiber D.root (same_product a p)
  have ht : gamma D (twists (rotate a p)) = gamma D (twists p) := by
    funext dual χ s
    exact gamma_fiber D (same_product a p) dual χ s
  unfold info
  rw [ht, hc]
  rfl

/-- Almost everywhere invariance, not a choice of representatives. -/
@[expose] public def Stable (v : Sections μ ν) : Prop :=
  ∀ a : Circle, ∀ᵐ p ∂μ, v (rotate a p) = v p

private lemma initial (hμ : ae μ = ae reference) {v : Sections μ ν}
    (h : Matched v) : Stable v := by
  obtain ⟨f,hf⟩ := h
  intro a
  filter_upwards [hf, ae_rotate hμ a hf] with p hp ha
  exact ha.trans hp.symm

private lemma stable_add (hμ : ae μ = ae reference) {v w : Sections μ ν}
    (hv : Stable v) (hw : Stable w) : Stable (v+w) := by
  intro a
  have h := Lp.coeFn_add v w
  filter_upwards [h, ae_rotate hμ a h, hv a, hw a] with p hp ha hvp hwp
  exact ha.trans ((congrArg₂ (· + ·) hvp hwp).trans hp.symm)

private lemma stable_smul (hμ : ae μ = ae reference) {v : Sections μ ν}
    (c : ℂ) (hv : Stable v) : Stable (c • v) := by
  intro a
  have h := Lp.coeFn_smul c v
  filter_upwards [h, ae_rotate hμ a h, hv a] with p hp ha hvp
  exact ha.trans ((congrArg (c • ·) hvp).trans hp.symm)

private lemma stable_generator (D : InducingData) (hμ : ae μ = ae reference)
    {T : Operator μ ν} (hT : Generator D μ ν T) {v : Sections μ ν}
    (hv : Stable v) : Stable (T v) := by
  intro u
  cases hT with
  | scalar B h =>
    filter_upwards [h v, ae_rotate hμ u (h v), hv u] with p hp hu hve
    rw [hu,hp,hve,info_rotate]
  | hankel a b ξ τ hτ h =>
    filter_upwards [h v, ae_rotate hμ u (h v), ae_invert hμ (hv u⁻¹)] with p hp hu hve
    have hi : (rotate u p)⁻¹ = rotate u⁻¹ p⁻¹ := by
      ext <;> simp [rotate,mul_comm]
    apply Lp.ext
    filter_upwards [hp,hu] with y hy hy'
    rw [hy', hy, hi, hve, hankel_fiber D (same_product u p)]
    rfl

private lemma stable_word (D : InducingData) (hμ : ae μ = ae reference) {T : Operator μ ν}
    (hw : T ∈ Algebra.adjoin ℂ {T | Generator D μ ν T}) :
    ∀ v : Sections μ ν, Stable v → Stable (T v) := by
  induction hw using Algebra.adjoin_induction with
  | mem T hT => exact fun _ hv => stable_generator D hμ hT hv
  | algebraMap c =>
    intro v hv
    rw [ContinuousLinearMap.algebraMap_apply]
    exact stable_smul hμ c hv
  | add T S _ _ ht hs => exact fun v hv => stable_add hμ (ht v hv) (hs v hv)
  | mul T S _ _ ht hs => exact fun v hv => ht _ (hs v hv)

public theorem stable_orbit (D : InducingData) (hμ : ae μ = ae reference)
    {v w : Sections μ ν} (hv : Matched v) (hw : w ∈ closedOrbit D v) : Stable w := by
  obtain ⟨s,hs,hw'⟩ := mem_closure_iff_seq_limit.mp hw
  obtain ⟨l,_,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hw').exists_seq_tendsto_ae
  intro a
  have h (n : ℕ) : ∀ᵐ p ∂μ, s (l n) (rotate a p) = s (l n) p := by
    obtain ⟨T,hT,he⟩ := hs (l n)
    rw [← he]
    exact stable_word D hμ hT v (initial hμ hv) a
  filter_upwards [hl,ae_rotate hμ a hl,ae_all_iff.mpr h] with p hp ha he
  exact tendsto_nhds_unique (ha.congr he) hp

end TruthMines.Results.TripleProductFiberObstruction
