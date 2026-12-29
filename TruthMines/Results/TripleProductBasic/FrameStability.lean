/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrameLevels

/-!
# Local constancy along every nearby presentation

The last coordinate is forced by the ambient data. Once the six
orders are fixed, compatibility is a closed condition and the
predicted value is locally constant even off that closed subset.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

open Filter Topology IsUltrametricDist
variable {X : Type} [TopologicalSpace X]

variable {F : Bundle v} {b : Physical v} (h : Extends F b) (hs : bundleSmooth v F)
  {p : X → Ambient v} {r : X → Rotation v} {w : X → Angles v} {g : X → Groups v}

include hs in
private lemma stable_prolong (T κ : Levels) (hw : Continuous w) {d : X → LocalField v}
    (hd : Continuous d) (hg : Continuous g) :
    IsLocallyConstant (fun y => prolong F T κ (w y) (d y) (g y)) := by
  unfold prolong
  by_cases hi : 0 ≤ T ∧ 0 ≤ κ
  · simp only [ite_eq_left hi]
    exact (IsLocallyConstant.const _).mul
      ((hs _ _).comp_continuous (hw.prodMk (hd.prodMk hg)))
  · simp only [ite_eq_right hi]
    exact IsLocallyConstant.const _

include h hs

public lemma Extends.stable (hp : Continuous p) (hg : Continuous g) (hw : Continuous w)
    (hr : Continuous r) (x : X) (hx : p x ∈ openOrbit v) :
    ∀ᶠ y in 𝓝 x, (∃ T κ d, p y = turn v (coordinates v T κ (w y) d) (r y)) →
      b (p y) (g y) = b (p x) (g x) := by
  let a (y : X) := turn v (p y) (r y)⁻¹
  let D (y : X) := (a y).2 top
  have ha : Continuous a := continuous_turn hp hr.inv
  have hd : Continuous D := (continuous_apply top).comp ha.snd
  have h₀ : a x ∈ openOrbit v := by
    obtain ⟨T,κ,u,d,s,he⟩ := hx
    exact ⟨T,κ,u,d,s * (r x)⁻¹,by rw [← turn_mul]; exact congrArg (fun p => turn v p _) he⟩
  obtain ⟨T,κ,ht⟩ := fixed_levels ha x h₀
  let c (y : X) := coordinates v T κ (w y) (D y)
  have hc : Continuous c := continuous_coordinates T κ hw hd
  have hst : ∀ᶠ y in 𝓝 x, a y = c y → a x = c x := by
    by_cases he : a x = c x
    · exact Eventually.of_forall fun _ _ => he
    · filter_upwards [(isClosed_eq ha hc).isOpen_compl.mem_nhds he] with y hy
      exact fun hn => (hy hn).elim
  have hf := stable_prolong hs T κ hw hd (((continuous_block v).comp hr).mul hg)
  filter_upwards [ht,hst,(IsLocallyConstant.iff_eventually_eq _).mp hf x] with y hy hi hv
  rintro ⟨T',κ',d,hp'⟩
  have h' : a y = coordinates v T' κ' (w y) d := by
    dsimp only [a]
    rw [hp',turn_mul,mul_inv_cancel,turn_one]
  obtain ⟨rfl,rfl⟩ := hy T' κ' (w y) d h'
  have hd' : D y = d := by rw [show D y = (a y).2 top from rfl,h',coordinate_top]
  subst d
  have he : p x = turn v (c x) (r x) := by
    rw [← hi h']
    dsimp only [a]
    rw [turn_mul,inv_mul_cancel,turn_one]
  rw [hp',h.1,he]
  exact hv.trans (h.1 _ _ _ _ _ _).symm

end Geometry

end TruthMines.Results.TripleProductBasic
