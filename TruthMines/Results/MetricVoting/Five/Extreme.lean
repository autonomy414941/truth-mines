module

public import TruthMines.Results.MetricVoting.Five.Rows
import TruthMines.Results.MetricVoting.Four.Alternatives
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid tests and finite separation

At a fixed lottery a violating bias can be chosen by maximizing the gap and
then a strictly convex function on its maximizers. A finite subcover of the
lottery simplex lets us use the sparse alternative on the resulting tests.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

private theorem compact_simplex :
    IsCompact {x : C → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  let S := Set.Icc (0 : C → ℝ) 1
  have he : {x : C → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} =
      S ∩ {x | ∑ i, x i = (1:ℝ)} := by
    ext x
    exact ⟨fun ⟨h,e⟩ => ⟨⟨h,fun i => (single_le_sum (f := x) (fun j _ => h j)
      (mem_univ i)).trans_eq e⟩,e⟩,fun ⟨⟨h,_⟩,e⟩ => ⟨h,e⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

private theorem compact_normalized : IsCompact {x | Normalized x} := by
  have he : {x | Normalized x} =
      {x : C → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} ∩ ⋃ i, {x | x i = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq,Normalized,Set.mem_inter_iff,Set.mem_iUnion]
    tauto
  rw [he]
  exact compact_simplex.inter_right (isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_apply i) continuous_const)

private theorem continuous_suffix (r : C → ℕ) (j : C) :
    Continuous (fun x => suffix r x j) :=
  Continuous.finset_inf'_apply (s := univ.filter fun k => r j ≤ r k) (f := fun i (x : C → ℝ) => x i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩ (fun i _ => continuous_apply i)

private theorem continuous_drop (r : C → ℕ) : Continuous (drop r) :=
  Continuous.finset_sup'_apply (f := fun i (x : C → ℝ) => x i - suffix r x i)
    univ_nonempty (fun i _ => (continuous_apply i).sub (continuous_suffix r i))

variable {V : Type} [Fintype V] {P : V → C → ℕ} {L : ℝ}

private theorem extreme (p : Lottery C) (h : ∃ t, Normalized t ∧ ¬ Pass L P p t) :
    ∃ x, Normalized x ∧ Rigid P x ∧ ¬ Pass L P p x := by
  obtain ⟨t,ht,ht'⟩ := h
  let F (x : C → ℝ) := ∑ j, p.prob j * score L P x j
  let G (x : C → ℝ) := ∑ j, (x j)^2
  have cf : Continuous F :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetSum _
      fun v _ => (continuous_suffix _ _).sub (continuous_const.mul (continuous_drop _)))
  have cg : Continuous G :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
  obtain ⟨u,hu,hu'⟩ := compact_normalized.exists_isMaxOn ⟨t,ht⟩ cf.continuousOn
  have hm : ∀ a, Normalized a → F a ≤ F u := fun _ ha => hu' ha
  obtain ⟨x,⟨hx,hx'⟩,hg⟩ := (compact_normalized.inter_right
    (isClosed_eq cf (continuous_const (y := F u)))).exists_isMaxOn ⟨u,hu,rfl⟩ cg.continuousOn
  change F x = F u at hx'
  refine ⟨x,hx,?_,not_le.mpr (((not_le.mp ht').trans_le (hm t ht)).trans_eq hx'.symm)⟩
  intro y z hy hz hmid hs hd
  have ee : F y + F z = 2 * F x := by
    unfold F score
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add,← sum_add_distrib,mul_left_comm]
    apply congrArg (p.prob j * ·)
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold entry
    rw [sub_add_sub_comm,← mul_add,hs,hd]
    ring
  have ey : F y = F u := by linarith [hm y hy,hm z hz]
  have ez : F z = F u := by linarith
  have hgy : G y ≤ G x := hg (show y ∈ _ ∩ _ from ⟨hy,ey⟩)
  have hgz : G z ≤ G x := hg (show z ∈ _ ∩ _ from ⟨hz,ez⟩)
  have hsq : ∑ i, (y i - z i)^2 = 2 * (G y + G z - 2*G x) := by
    simp only [G,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show x i = (y i + z i)/2 by linarith [hmid i]]
    ring
  have hz' : ∑ i, (y i - z i)^2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  have hz'' := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz'
  exact funext fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp (hz'' i (mem_univ _)))

/-- If all lotteries fail, at most five rigid tests suffice to separate. -/
theorem separate (h : ¬ Feasible L P) :
    ∃ (s : Finset (C → ℝ)) (w : (C → ℝ) → ℝ), s.card ≤ 5 ∧
      (∀ x ∈ s, Normalized x ∧ Rigid P x) ∧ (∀ x ∈ s, 0 < w x) ∧
      ∀ j, 0 < ∑ x ∈ s, w x * score L P x j := by
  classical
  let I := {x : C → ℝ // Normalized x ∧ Rigid P x}
  let U (x : I) := {p : C → ℝ | 0 < ∑ j, p j * score L P x.val j}
  have ho : ∀ x, IsOpen (U x) := fun x => isOpen_lt continuous_const
    (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)
  have hc : {p : C → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} ⊆ ⋃ x, U x := by
    rintro p ⟨hp,he⟩
    let q : Lottery C := ⟨p,hp,he⟩
    have hh : ∃ t, Normalized t ∧ ¬ Pass L P q t := by
      by_contra! hh
      exact h ⟨q,fun _ => pass_of_normalized hh⟩
    obtain ⟨x,hx,hr,hf⟩ := extreme q hh
    exact Set.mem_iUnion.mpr ⟨⟨x,hx,hr⟩,not_le.mp hf⟩
  obtain ⟨t,ht⟩ := compact_simplex.elim_finite_subcover U ho hc
  let A (x : ↥t) (j : C) := score L P x.val.val j
  have hn : ¬ ∃ p : Lottery C, ∀ x ∈ (univ : Finset ↥t), ∑ j, p.prob j * A x j ≤ 0 := by
    rintro ⟨p,hp⟩
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht (show p.prob ∈ _ from ⟨p.nonneg,p.total⟩))
    obtain ⟨hxt,hx'⟩ := Set.mem_iUnion.mp hx
    exact (not_le.mpr hx') (hp ⟨x,hxt⟩ (mem_univ _))
  obtain ⟨s,w,_,hs,hw,hcol⟩ := Four.sparse_alternative A univ hn
  let f (x : ↥t) : C → ℝ := x.val.val
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  let W (x : C → ℝ) := ∑ y ∈ s, if f y = x then w y else 0
  have he (y) (hy : y ∈ s) : W (f y) = w y := by
    simp only [W,hi.eq_iff]
    exact (sum_ite_eq' _ _ _).trans (ite_eq_left hy)
  refine ⟨s.image f,W,card_image_le.trans (by simpa [C,TwoLevel.Names] using hs),?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.val.property
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [he y hy]
    exact hw y hy
  intro j
  rw [sum_image hi.injOn]
  simpa only [sum_congr rfl (fun y hy => congrArg (· * score L P (f y) j) (he y hy))]
    using hcol j

end TruthMines.MetricVoting.Five
