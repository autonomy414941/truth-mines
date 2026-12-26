/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement
import TruthMines.Results.TripleProductFiberObstruction.Symbol
import TruthMines.Results.TripleProductFiberObstruction.ExactResponse
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Sharpness with a nonzero test

Apply the unitary generator to the constant vector on the unramified
Mellin channel. Its output in the multiplicity space is the unit-modulus
symbol. Pair against this same vector and normalize, using only the side
variables in the choice of the test. Read the common Euler ratio on the
cyclic packet from this normalized observation.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory Filter

private abbrev ν := spectralMeasure Unit
private def χ : Unit → BaseChar := fun _ => 1

private lemma hχ (i : Unit) (t : groundˣ) : ‖((χ i).toHom t : ℂ)‖ = 1 := norm_one

local instance : IsFiniteMeasure reference := by unfold reference; infer_instance
local instance : NeZero reference := by unfold reference; infer_instance
local instance : IsFiniteMeasure ν := by unfold ν spectralMeasure; infer_instance
local instance : NeZero ν := by unfold ν spectralMeasure; infer_instance

private lemma refl_inv : MeasurePreserving Inv.inv reference reference :=
  (Measure.measurePreserving_inv (Measure.haar : Measure Circle)).prod
    (Measure.measurePreserving_inv (Measure.haar : Measure Side))

private lemma unit_lp_ne_zero {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [NeZero μ]
    {v : Lp ℂ 2 μ} (hv : ∀ᵐ y ∂μ, ‖v y‖ = 1) : v ≠ 0 := by
  rintro rfl
  obtain ⟨y,h₁,h₂⟩ := (hv.and (Lp.coeFn_zero ℂ 2 μ)).exists
  rw [h₂, Pi.zero_apply,norm_zero] at h₁
  exact zero_ne_one h₁

private lemma normalizer {g : Multiplicity ν} (hg : g ≠ 0) :
    ∃ u : Multiplicity ν →L[ℂ] ℂ, u g = 1 := by
  have hn : (‖g‖ : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg))
  refine ⟨((‖g‖ : ℂ)^2)⁻¹ • innerSL ℂ g,?_⟩
  change ((‖g‖ : ℂ)^2)⁻¹ * inner ℂ g g = 1
  rw [inner_self_eq_norm_sq_to_K]
  exact inv_mul_cancel₀ hn

private lemma tests (D : InducingData) :
    ∃ u : Side → Multiplicity ν →L[ℂ] ℂ, ∀ (p : Label) (f : Multiplicity ν),
      (∀ᵐ y ∂ν, f y = symbol D χ p y) → u p.2 f = 1 := by
  have hn (p : Label) (y : Mellin Unit) : ‖symbol D χ p y‖ = 1 :=
    multiplier_norm D _ _ _ _ _ (hχ y.1)
  have hm (s : Side) : MemLp (symbol D χ (1,s)) 2 ν :=
    (memLp_const (1 : ℂ)).congr_norm (symbol_measurable D χ _).aestronglyMeasurable
      (.of_forall fun y => norm_one.trans (hn _ y).symm)
  let g (s : Side) := (hm s).toLp _
  have he (s : Side) : ∀ᵐ y ∂ν, g s y = symbol D χ (1,s) y := (hm s).coeFn_toLp
  have hg (s : Side) : g s ≠ 0 := by
    apply unit_lp_ne_zero
    filter_upwards [he s] with y hy
    rw [hy,hn]
  choose u hu using fun s => normalizer (hg s)
  refine ⟨u,?_⟩
  rintro ⟨x,s⟩ f h
  have hfg : f = g s := by
    apply Lp.ext
    filter_upwards [he s,h] with y hy hf
    rw [hy,hf]
    have hprod : twists (x,s) 0 * twists (x,s) 1 = twists (1,s) 0 * twists (1,s) 1 := by
      unfold twists
      rw [inducing_mul, inducing_mul]
    exact hankel_fiber D hprod _ _ _
  rw [hfg]
  exact hu s

public theorem attainment (D : InducingData) (hD : HasHankel D) : Attains D := by
  obtain ⟨T,hT,h⟩ := hD Unit χ hχ reference refl_inv
  let c : Multiplicity ν := Lp.const 2 ν (1 : ℂ)
  let v : Sections reference ν := Lp.const 2 reference c
  have hc : ∀ᵐ y ∂ν, c y = 1 := Lp.coeFn_const 2 ν (1 : ℂ)
  have hv : ∀ᵐ p ∂reference, v p = c := Lp.coeFn_const 2 reference c
  have hc0 : c ≠ 0 := unit_lp_ne_zero (hc.mono fun _ he => by rw [he,norm_one])
  have hv0 : v ≠ 0 := by
    intro e
    rw [e] at hv
    obtain ⟨p,hp,hp'⟩ := (hv.and (Lp.coeFn_zero (Multiplicity ν) 2 reference)).exists
    exact hc0 (hp.symm.trans hp')
  have hy : MeasurePreserving Inv.inv ν ν :=
    (Measure.measurePreserving_inv (Measure.count : Measure Unit)).prod
      (Measure.measurePreserving_inv (Measure.haar : Measure (Circle × Circle)))
  obtain ⟨u,hu⟩ := tests D
  refine ⟨v,T v,ContinuousMap.const Label 1,hv0,⟨fun _ => c,hv⟩,?_,h v,?_,fun _ => rfl,?_⟩
  · apply subset_closure
    exact ⟨T.toLinearIsometry.toContinuousLinearMap, Algebra.subset_adjoin hT, rfl⟩
  · refine ⟨fun _ => T v,u,tendsto_const_nhds,?_⟩
    filter_upwards [h v,refl_inv.quasiMeasurePreserving.ae hv] with p hp hpc
    have hvp : u p.2 (T v p) = 1 := by
      apply hu
      filter_upwards [hp,hy.quasiMeasurePreserving.ae hc] with y h₁ h₂
      rw [h₁,hpc,h₂,mul_one]
    simp only [hvp,ContinuousMap.const_apply,tendsto_const_nhds]
  · intro k
    obtain ⟨r,w,β,f,x,hx,he⟩ := simultaneous D.root k
    refine ⟨(r,1,1),w,β,f,x,hx,fun i => ?_⟩
    simpa only [successes,Set.mem_ofPred_eq,twists,ContinuousMap.const_apply,one_mul] using he i

end TruthMines.Results.TripleProductFiberObstruction
