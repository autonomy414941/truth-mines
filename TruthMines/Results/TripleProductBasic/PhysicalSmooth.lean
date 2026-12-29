/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Glue

/-!
# Topology and smoothness of the physical extension
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Continuity of the rotations, embeddings and normalized tensors

Use the product topology of the ambient coordinate space.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

open Filter Topology IsUltrametricDist
variable {X : Type} [TopologicalSpace X]

private lemma continuous_component (v : FinPlace K) (i : B) :
    Continuous (fun r : Rotation v => (r.1 i).val.val) :=
  Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))

private lemma continuous_blocks (v : FinPlace K) (i : B) :
    Continuous (fun r : Rotation v => (block v r i).val) := by
  apply continuous_matrix
  intro a b
  induction a using Fin.cases
  · simp only [block_first]
    exact continuous_const
  · induction b using Fin.cases
    · simp only [block_left]
      exact continuous_const
    · rename_i j l
      simp only [block_lower]
      exact (continuous_component v i).matrix_elem j l

public lemma continuous_block (v : FinPlace K) : Continuous (block v) := by
  apply continuous_pi
  intro i
  rw [Units.continuous_iff]
  refine ⟨continuous_blocks v i,?_⟩
  have h := (continuous_blocks v i).comp (continuous_inv (G := Rotation v))
  simpa only [Function.comp_def,block_inv,Pi.inv_apply] using h

public lemma continuous_turn {p : X → Ambient v} (hp : Continuous p)
    {r : X → Rotation v} (hr : Continuous r) :
    Continuous (fun x => turn v (p x) (r x)) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact ((continuous_component v i).comp hr.inv).matrix_mulVec ((continuous_apply i).comp hp.fst)
  · have he : Continuous (fun x => (r x).2.val.val) :=
      Units.continuous_val.comp (continuous_subtype_val.comp hr.snd)
    have ht : Continuous (fun x => tensorMatrix v (r x)) := by
      apply continuous_matrix
      intro a b
      simp only [tensorMatrix,Matrix.of_apply]
      apply continuous_finsetProd
      intro i _
      exact ((continuous_component v i).comp hr).matrix_elem _ _
    exact he.smul (hp.snd.matrix_vecMul ht)

private lemma continuous_single (c : Corner) {f : X → LocalField v} (hf : Continuous f) :
    Continuous (fun x => Pi.single c (f x) : X → Tensor v) := by
  apply continuous_pi
  intro a
  simp only [Pi.single_apply]
  by_cases h : a = c
  · simp only [ite_eq_left h]; exact hf
  · simp only [ite_eq_right h]; exact continuous_const

public lemma continuous_coordinates (T κ : Levels) {w : X → Angles v} (hw : Continuous w)
    {d : X → LocalField v} (hd : Continuous d) :
    Continuous (fun x => coordinates v T κ (w x) (d x)) := by
  apply Continuous.prodMk continuous_const
  apply (continuous_single top hd).add
  apply continuous_finsetSum
  intro i _
  exact continuous_single (tip i) (continuous_const.mul (Units.continuous_val.comp
    (continuous_subtype_val.comp ((continuous_apply i).comp hw))))

end Geometry

end

/-!
## Local persistence of normalized row and fiber orders

An incompatible alignment stays impossible near the given pair.
At a compatible alignment six open spheres fix all signed orders.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

open Filter Topology IsUltrametricDist
variable {X : Type} [TopologicalSpace X]

private lemma locally_fixed {f : X → LocalField v} (hf : Continuous f)
    {x : X} {m : ℤ} (hx : ‖f x‖ = v.step ^ (-m)) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ = v.step ^ (-m) := by
  have hs := isOpen_sphere (0 : LocalField v) (zpow_pos v.step_pos (-m)).ne'
  have h := (hs.preimage hf).mem_nhds (x := x) (by simpa using hx)
  simpa only [Filter.eventually_iff,Set.preimage,Metric.sphere,Set.mem_ofPred_eq,dist_zero_right] using h

public lemma fixed_levels {p : X → Ambient v} (hp : Continuous p) (x : X)
    (hx : p x ∈ openOrbit v) :
    ∃ T κ : Levels, ∀ᶠ y in 𝓝 x, ∀ (T' κ' : Levels) w d,
      p y = coordinates v T' κ' w d → T' = T ∧ κ' = κ := by
  obtain ⟨T,κ,w,d,r,h⟩ := hx
  refine ⟨T,κ,?_⟩
  have hc (i : B) (j : Fin 2) : Continuous (fun y => (p y).1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hp.fst)
  by_cases he : ∀ i, (p x).1 i 1 = 0
  swap
  · push Not at he
    obtain ⟨i,hi⟩ := he
    filter_upwards [(hc i 1).continuousAt.eventually_ne hi] with y hy
    intro T' κ' w' d' he'
    exact (hy (by rw [he']; rfl)).elim
  rw [h] at he
  have hr := aligned_of_row he
  have he₁ : ∀ᶠ y in 𝓝 x, ∀ i : B, ‖(p y).1 i 0‖ = v.step ^ (-(T i)) := by
    refine eventually_all.mpr fun i => locally_fixed (hc i 0) ?_
    rw [h,hr.row_norm]
  have he₂ : ∀ᶠ y in 𝓝 x, ∀ i : B, ‖(p y).2 (tip i)‖ = v.step ^ (-(κ i)) := by
    refine eventually_all.mpr fun i => locally_fixed ((continuous_apply (tip i)).comp hp.snd) ?_
    simp only [Function.comp_apply,h,hr.tip_norm]
  filter_upwards [he₁,he₂] with y h₁ h₂
  intro T' κ' w' d' hy
  rw [hy] at h₁ h₂
  constructor
  · funext i
    have ht : ‖power v (T' i)‖ = v.step ^ (-(T i)) := h₁ i
    rw [norm_power] at ht
    exact neg_injective ((zpow_right_strictMono₀ v.one_lt_step).injective ht)
  · funext i
    have hk := h₂ i
    rw [coordinate_tip,norm_entry] at hk
    exact neg_injective ((zpow_right_strictMono₀ v.one_lt_step).injective hk)

end Geometry

end

/-!
## Local constancy along every nearby presentation

The last coordinate is forced by the ambient data. Once the six
orders are fixed, compatibility is a closed condition and the
predicted value is locally constant even off that closed subset.
-/

section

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

end

/-!
## Descent of smoothness in the ambient topology

The compact space of rotations and angular variables gives one
neighborhood that works for all choices at once. No topology is
defined by reference to a chosen reduction.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

open Filter Topology IsUltrametricDist
variable {X : Type} [TopologicalSpace X]

private lemma tube {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (x : X) (P : X × Y → Prop)
    (h : ∀ a : Y, ∀ᶠ z in 𝓝 (x,a), P z) : ∀ᶠ y in 𝓝 x, ∀ a, P (y,a) := by
  let S := {z | P z}
  have he : ({x} : Set X) ×ˢ (Set.univ : Set Y) ⊆ interior S := by
    rintro ⟨y,a⟩ ⟨hy,_⟩
    change y = x at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h a)
  obtain ⟨A,B,hA,_,ha,hb,hu⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior he
  filter_upwards [hA.mem_nhds (ha (Set.mem_singleton x))] with y hy
  exact fun a => interior_subset (hu ⟨hy,hb (Set.mem_univ a)⟩)

public lemma Extends.smooth {F : Bundle v} {b : Physical v} (h : Extends F b)
    (hs : bundleSmooth v F) : physicalSmooth v b := by
  let : CompactSpace ↥(finitePlaceIntegralSubgroup 2 v) :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact 2 v)
  rw [physicalSmooth,IsLocallyConstant.iff_eventually_eq]
  intro x
  let P (z : (↥(openOrbit v) × Groups v) × (Angles v × Rotation v)) :=
    (∃ T κ d, z.1.1.val = turn v (coordinates v T κ z.2.1 d) z.2.2) →
      b z.1.1.val z.1.2 = b x.1.val x.2
  have hP (a : Angles v × Rotation v) : ∀ᶠ z in 𝓝 (x,a), P z :=
    h.stable hs (continuous_subtype_val.comp continuous_fst.fst) continuous_fst.snd
      continuous_snd.fst continuous_snd.snd (x,a) x.1.property
  filter_upwards [tube x P hP] with y hy
  obtain ⟨T,κ,w,d,r,hp⟩ := y.1.property
  exact hy (w,r) ⟨T,κ,d,hp⟩

end Geometry

end

end TruthMines.Results.TripleProductBasic
