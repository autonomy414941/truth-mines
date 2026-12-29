/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Orbital
import Mathlib.Tactic.FinCases

/-!
# Local constancy, normalization and integral support
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Smoothness in the chart

The compact ambiguity may couple the last coordinate to the other
variables, so local constancy is checked jointly.
-/

section

open scoped Classical

public lemma smooth_cut {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsClopen s)
    {f : X → ℂ} (hf : IsLocallyConstant f) : IsLocallyConstant (s.indicator f) := by
  rw [IsLocallyConstant.iff_exists_open] at *
  intro x
  by_cases ht : x ∈ s
  · obtain ⟨U,hu,hx,he⟩ := hf x
    refine ⟨s ∩ U,hs.2.inter hu,⟨ht,hx⟩,?_⟩
    intro y hy
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem hy.1,he y hy.2]
  · refine ⟨sᶜ,hs.1.isOpen_compl,ht,?_⟩
    intro y hy
    rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem hy]

private lemma smooth_disk (n : ℤ) : IsLocallyConstant (disk v n) :=
  smooth_cut (IsUltrametricDist.isClopen_closedBall (0 : LocalField v)
    (zpow_pos v.step_pos n).ne') (IsLocallyConstant.const 1)

private lemma smooth_band (n : ℤ) : IsLocallyConstant (band v n) :=
  ((IsLocallyConstant.const _).mul (smooth_disk v n)).sub
    ((IsLocallyConstant.const _).mul (smooth_disk v (n+1)))

public lemma joint_continuous (x : Base) :
    Continuous (fun z : Domain v => joint v x z.1 z.2.1 z.2.2) := by
  apply continuous_snd.snd.add
  apply continuous_finsetSum
  intro i _
  have hw : Continuous (fun z : Domain v => (z.1 i).val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_fst))
  exact (continuous_const.mul hw).mul ((continuous_apply i).comp continuous_snd.fst)

private lemma smooth_shape (r : Raw) :
    IsLocallyConstant (fun z : Domain v => r.shapeFunction v z.1 z.2.1 z.2.2) := by
  by_cases he : r.early
  · simp only [Raw.shapeFunction,ite_eq_left he]
    exact (smooth_band v _).comp_continuous (joint_continuous v r.point)
  · simp only [Raw.shapeFunction,ite_eq_right he]
    exact (smooth_disk v _).comp_continuous continuous_snd.snd

public lemma smooth_box (J : Orders) : IsClopen (box v J) := by
  constructor
  · exact isClosed_set_pi (fun _ _ => Metric.isClosed_closedBall)
  · apply isOpen_set_pi (Set.finite_univ)
    intro i _
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos v.step_pos (J i : ℤ)).ne'

private lemma smooth_profile (A : Weights) (r : Raw) :
    IsLocallyConstant (fun z : Domain v => r.profile v A z.1 z.2.1 z.2.2) := by
  let f : Domain v → Triple v := fun z => z.2.1
  have hf : Continuous f := continuous_snd.fst
  have hs := smooth_cut ((smooth_box v r.J).preimage hf)
    ((IsLocallyConstant.const (r.amplitude v A)).mul (smooth_shape v r))
  convert hs using 1
  funext z
  by_cases hy : z.2.1 ∈ box v r.J <;> simp [Raw.profile,Set.indicator,f,hy]

public lemma basic_smooth (A : Weights) : smooth v (basic v A) := by
  intro x
  unfold basic
  induction pool x using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (smooth_profile v A a.val).add ih

end

/-!
## Normalization on the integral open orbit

Only the empty table contributes at order zero. Its Weyl signs
are forced, so the value is one with no rescaling.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)

private def origin : Base := ⟨0,0,0,0⟩
private def emptyRaw : Raw := (0,1)

private lemma empty_count (i a : B) : Table.count 0 i a = 0 := by
  simp [Table.count,Table.margin,Table.tri,Table.single,Table.wedge,Table.pair]

private lemma empty_wt (i a : B) : emptyRaw.wt i a = descentExponents a := by
  change Table.count 0 i a + descentExponents a = _
  rw [empty_count,zero_add]

private lemma empty_anchor : emptyRaw.anchor := by
  have ho : emptyRaw.ordered := by
    rw [Raw.ordered_iff]
    intro i
    simp only [empty_wt]
    decide
  refine ⟨emptyRaw.usable_of_ordered ho (fun i => ?_),?_⟩
  · rw [Raw.u,empty_wt]
    exact Nat.zero_le _
  · simp [emptyRaw,Table.n,Table.tri]

private def firstAtom : Atom := ⟨emptyRaw,empty_anchor⟩

private lemma empty_tail (i : B) : emptyRaw.tail i = 0 := by
  rw [Raw.tail,Raw.u,Raw.v,empty_wt,empty_wt]
  exact Nat.zero_sub _

private lemma empty_alloc (i : B) : emptyRaw.alloc i = 0 :=
  Nat.eq_zero_of_le_zero (((emptyRaw.safe empty_anchor.1).limit i).trans_eq (empty_tail i))

private lemma empty_shift : emptyRaw.shift = 0 := by
  simp [Raw.shift,size,empty_alloc]

private lemma empty_point : emptyRaw.point = origin := by
  have hk (i : B) : emptyRaw.1.k i = 0 := by simp [emptyRaw,Table.k,Table.single]
  have hl (i : B) : emptyRaw.1.l i = 0 := by simp [emptyRaw,Table.l,Table.pair]
  simp [Raw.point,empty_alloc,empty_tail,empty_shift,hk,hl,origin,Pi.zero_def]

private lemma unique_zero (a : Atom) (ha : a.val.point = origin) : a = firstAtom := by
  have ht : a.val.1 = 0 := by
    funext b
    have he := entry_limit a.property b
    rw [ha,show origin.mass = 0 by simp [origin,Base.mass]] at he
    exact Nat.eq_zero_of_le_zero he
  apply Subtype.ext
  refine Prod.ext ht ?_
  change a.val.2 = 1
  funext i
  apply Equiv.ext
  intro j
  have hu := (a.val.orders a.property.1 i).2.2.1
  have hv := (a.val.orders a.property.1 i).2.2.2.2
  have hs := a.val.shift_sum i
  rw [ha] at hu hv
  simp only [origin,Pi.zero_apply,Raw.u,Raw.v,Raw.wt,ht,empty_count,zero_add,
    descentExponents] at hu hv
  unfold descentExponents at hs
  change a.val.2 i j = j
  fin_cases j <;> apply Fin.ext <;> simp <;> omega

private lemma pool_origin : pool origin = {firstAtom} := by
  ext a
  rw [mem_pool,Finset.mem_singleton]
  exact ⟨unique_zero a,fun h => h.symm ▸ empty_point⟩

public lemma basic_standard (A : Weights) : standard v (basic v A) := by
  intro w y d hy hd
  change basic v A origin w y d = 1
  rw [basic,pool_origin,Finset.sum_singleton]
  change emptyRaw.profile v A w y d = 1
  have he : ¬emptyRaw.early := by rw [emptyRaw.early_iff empty_anchor.1,empty_shift]; omega
  have hj (i : B) : emptyRaw.J i = 0 := by simp [Raw.J,empty_point,origin]
  have hb : y ∈ box v emptyRaw.J := by simpa [mem_box,hj] using hy
  have hm : emptyRaw.modulator A = 1 := by
    simp [Raw.modulator,emptyRaw,parity,Table.k,Table.l,Table.single,Table.pair]
  simp [Raw.profile,hb,Raw.shapeFunction,he,disk_apply,hd,Raw.amplitude,hm,
    empty_shift,empty_point,origin,hj]

end

/-!
## Support on the integral model

The coupling used at a negative level is harmless for integrality.
Each summand in the shift of the final coordinate belongs to the
integer ring even when the lower unipotent itself does not.
-/

section

open IsUltrametricDist
open scoped Classical

public lemma translate_bound {t : LocalField v} {C : ℝ} (ht : ‖t‖ ≤ C) (x : LocalField v) :
    ‖x+t‖ ≤ C ↔ ‖x‖ ≤ C := by
  constructor
  · intro h
    have hn : ‖-t‖ ≤ C := by rwa [norm_neg]
    simpa using (norm_add_le_max (x+t) (-t)).trans (max_le h hn)
  · intro h
    exact (norm_add_le_max _ _).trans (max_le h ht)

private lemma shape_support (r : Raw) (h : r.Usable) (w : Angles v)
    (y : Triple v) (d : LocalField v) (hy : y ∈ box v r.J)
    (hs : r.shapeFunction v w y d ≠ 0) : ‖d‖ ≤ 1 := by
  by_cases he : r.early
  · have hn : r.level + 1 ≤ 0 := by
      have := (r.initial h he).1
      unfold Raw.level
      omega
    have ht : ‖∑ i, fiber v r.point w i * y i‖ ≤ 1 := by
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro i _
      rw [norm_mul,norm_fiber]
      apply (mul_le_mul_of_nonneg_left ((mem_box v _ _).mp hy i)
        (zpow_pos v.step_pos _).le).trans
      rw [← zpow_natCast,← zpow_add₀ v.step_pos.ne']
      apply zpow_le_one_of_nonpos₀ v.one_lt_step.le
      have := Raw.slice_cutoff h he i
      omega
    apply (translate_bound v ht d).mp
    change ‖joint v r.point w y d‖ ≤ 1
    by_contra! hd
    have h₁ := lt_of_le_of_lt (zpow_le_one_of_nonpos₀ v.one_lt_step.le
      (show r.level ≤ 0 by omega)) hd
    have h₂ := lt_of_le_of_lt (zpow_le_one_of_nonpos₀ v.one_lt_step.le hn) hd
    exact hs (by simp [Raw.shapeFunction,he,band,disk_apply,h₁.not_ge,h₂.not_ge])
  · by_contra hd
    exact hs (by simp [Raw.shapeFunction,he,disk_apply,hd])

public lemma profile_box {r : Raw} {A : Weights} {w : Angles v}
    {y : Triple v} {d : LocalField v} (hn : r.profile v A w y d ≠ 0) :
    y ∈ box v r.J ∧ r.shapeFunction v w y d ≠ 0 := by
  unfold Raw.profile at hn
  split at hn
  next hy => exact ⟨hy,right_ne_zero_of_mul hn⟩
  next => exact (hn rfl).elim

public lemma basic_support (A : Weights) : supported v (basic v A) := by
  intro x w y d hn
  obtain ⟨a,ha,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hy,ht⟩ := profile_box v hh
  rw [← (mem_pool x a).mp ha]
  refine ⟨a.val.integral a.property.1,shape_support v a.val a.property.1 w y d hy ht,?_⟩
  intro i
  rw [norm_mul,norm_power]
  apply (mul_le_mul_of_nonneg_right ((mem_box v _ _).mp hy i)
    (zpow_pos v.step_pos _).le).trans
  rw [← zpow_natCast,← zpow_add₀ v.step_pos.ne']
  apply zpow_le_one_of_nonpos₀ v.one_lt_step.le
  have := (a.val.J_bounds i).2
  omega

end

end TruthMines.Results.TripleProductBasic
