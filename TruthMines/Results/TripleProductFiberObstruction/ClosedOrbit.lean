/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Assembly
import TruthMines.Results.TripleProductFiberObstruction.VectorIntertwining
import TruthMines.Results.TripleProductFiberObstruction.ReflectChannel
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

open MeasureTheory Filter Chart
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

/-- Invariance of the L² class for each rotation separately. -/
@[expose] public def Stable (v : Sections μ ν) : Prop :=
  ∀ a : Circle, ∀ᵐ p ∂μ, v (rotate a p) = v p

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

private lemma stable_closed (hμ : ae μ = ae reference) :
    IsClosed {v : Sections μ ν | Stable v} := by
  apply isClosed_of_closure_subset
  intro w hw'
  obtain ⟨v,hv,hw⟩ := mem_closure_iff_seq_limit.mp hw'
  obtain ⟨l,_,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  intro a
  have h (n : ℕ) : ∀ᵐ p ∂μ, v (l n) (rotate a p) = v (l n) p := hv _ a
  filter_upwards [hl,ae_rotate hμ a hl,ae_all_iff.mpr h] with p hp ha he
  exact tendsto_nhds_unique (ha.congr he) hp

variable {D : InducingData}

private lemma stable_frame (hμ : ae μ = ae reference) {v w : Table μ ν}
    (hv : ∀ c, Stable (v c)) (h : FrameStep D v w) (c : Channel) : Stable (w c) := by
  obtain ⟨d,B,he⟩ := h c
  intro a
  have hd : ∀ᵐ p ∂μ, ∀ n, v (d n) (rotate a p) = v (d n) p :=
    ae_all_iff.mpr fun n => hv _ a
  filter_upwards [hd,he,ae_rotate hμ a he] with p hp he ha
  apply Lp.ext
  filter_upwards [he,ha] with u hu hv
  rw [hv,hu,info_rotate]
  simp_rw [hp]

private lemma stable_moves (hμ : ae μ = ae reference) {v w : Table μ ν}
    (hv : ∀ c, Stable (v c)) (h : VectorStep D v w ∨ HankelStep D v w ∨ FrameStep D v w)
    (c : Channel) : Stable (w c) := by
  rcases h with h|h|h
  · obtain ⟨B,hB⟩ := vector_action h
    intro a
    filter_upwards [hB c,ae_rotate hμ a (hB c),hv c a] with p hp ha he
    rw [ha,hp,he]
  · obtain ⟨d,hd⟩ := reflect_channel h (ae_invert hμ) c
    intro a
    filter_upwards [hd,ae_rotate hμ a hd,ae_invert hμ (hv d a⁻¹)] with p hp ha he
    have hi : (rotate a p)⁻¹ = rotate a⁻¹ p⁻¹ := by
      ext <;> simp [rotate,mul_comm]
    rw [ha,hp,hi,he,rotate,symbol_equal D c.χ (a*p.1) p.1 p.2]
  · exact stable_frame hμ hv h c

public theorem stable_orbit (hμ : ae μ = ae reference) {v w : Table μ ν}
    (hv : ∀ c, Stable (v c)) (hw : w ∈ assembled D v) : ∀ c, Stable (w c) := by
  let V : Submodule ℂ (Table μ ν) :=
    { carrier := {v | ∀ c, Stable (v c)}
      zero_mem' := by
        intro c a
        have hz := Lp.coeFn_zero (Multiplicity ν) 2 μ
        filter_upwards [hz,ae_rotate hμ a hz] with p hp ha
        exact ha.trans hp.symm
      add_mem' := fun ha hb c => stable_add hμ (ha c) (hb c)
      smul_mem' := fun z _ ha c => stable_smul hμ z (ha c) }
  have hc : IsClosed (V : Set (Table μ ν)) := by
    have he : (V : Set (Table μ ν)) =
        ⋂ c, (fun v : Table μ ν => v c) ⁻¹' {v | Stable v} := by
      ext v
      rw [Set.mem_iInter]
      rfl
    rw [he]
    exact isClosed_iInter fun c => (stable_closed hμ).preimage (continuous_apply c)
  exact hw V hc hv (fun _ ha _ => stable_moves hμ ha)

end TruthMines.Results.TripleProductFiberObstruction
