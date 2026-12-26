/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.ConstantWave
public import TruthMines.Results.TripleProductFiberObstruction.Forward
public import TruthMines.Results.TripleProductFiberObstruction.Statement.Assembly

/-!
# Projection of the input onto the trivial angular character

This scalar frame operation just retains the zero channel. In that
channel the forward integral is a nonzero multiple of the vector test.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped Classical

variable {D : InducingData} {W : Probes D} {T : Test}
  {U : Type} [MeasurableSpace U] {ν : Measure U}

private lemma origin_integral (T : Test) :
    angularIntegral origin (fun t => if (0 : ℤ) = 0 ∧ t ∈ window T.R then 1 else 0) ≠ 0 := by
  let A : Set Units₀ := Subtype.val ⁻¹' window T.R
  have ho : IsOpen A := (window_open T.R).preimage continuous_subtype_val
  have hn : (1 : Units₀) ∈ A := one_mem_window _
  have he (x : Units₀) :
      (origin.χ.char.toHom x.val : ℂ) *
      (if (0 : ℤ) = 0 ∧ point origin.m x ∈ window T.R then 1 else 0) =
      A.indicator (fun _ => (1 : ℂ)) x := by
    change (1 : ℂ) * (if (0 : ℤ) = 0 ∧ point 0 x ∈ window T.R then 1 else 0) = _
    simp [Set.indicator,A,point]
  rw [show angularIntegral origin
      (fun t => if (0 : ℤ) = 0 ∧ t ∈ window T.R then 1 else 0) =
      ∫ x, A.indicator (fun _ => (1 : ℂ)) x ∂unitMass from
    integral_congr_ae (.of_forall he)]
  rw [integral_indicator ho.measurableSet,setIntegral_const,Complex.real_smul,mul_one]
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (ho.measure_pos unitMass ⟨_,hn⟩).ne'
    (measure_ne_top _ _)).ne'

private lemma retain_origin (v : Table reference ν) (b : Multiplicity ν)
    (h : ∀ᵐ p ∂reference, v origin p = b) : FrameStep D v (single b) := by
  intro c
  let e : (ℕ → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  refine ⟨fun _ => origin,fun _ _ => if c = origin then e else 0,?_⟩
  filter_upwards [h,single_ae b c] with p hp hc
  rw [hc,hp]
  by_cases he : c = origin
  · rw [ite_eq_left he,ite_eq_left he]
    exact .of_forall fun _ => rfl
  · rw [ite_eq_right he,ite_eq_right he]
    exact Lp.coeFn_zero ℂ 2 ν

public lemma origin_input
    (ht : ∀ p L t, forward D W T p L t = if L = 0 ∧ t ∈ window T.R then 1 else 0)
    (b : Multiplicity ν) :
    ∃ (a : Multiplicity ν) (v : Table reference ν),
      Input D W T a v ∧ FrameStep D v (single b) ∧
      ∀ᵐ p ∂reference, v origin p = b := by
  let C (c : Channel) :=
    angularIntegral c (fun t => if c.L = 0 ∧ t ∈ window T.R then 1 else 0)
  let a := (C origin)⁻¹ • b
  let v : Table reference ν := fun c => Lp.const 2 reference (C c • a)
  have h (c : Channel) : ∀ᵐ p ∂reference, v c p = C c • a :=
    Lp.coeFn_const 2 reference _
  have he : ∀ᵐ p ∂reference, v origin p = b := by
    filter_upwards [h origin] with p hp
    exact hp.trans (smul_inv_smul₀ (origin_integral T) _)
  refine ⟨a,v,?_,retain_origin v b he,he⟩
  intro c
  filter_upwards [h c] with p hp
  have hφ : forward D W T p c.L = fun t => if c.L = 0 ∧ t ∈ window T.R then 1 else 0 :=
    funext (ht _ _)
  rw [hφ]
  exact hp

end TruthMines.Results.TripleProductFiberObstruction.Chart
