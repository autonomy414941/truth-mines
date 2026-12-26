module

public import TruthMines.Results.NullFaceAttachment.Basic
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Continuation of a local inverse along a path with compact lift bounds -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

/-- An interior lift based at p₀. The source neighborhood is fixed
in advance, so other sheets of a local homeomorphism are permitted. -/
structure Lift (f : Event → Event) (O : Set Event) (p₀ : Event)
    (γ : ℝ → Event) (s : ℝ) (q : ℝ → Event) : Prop where
  start : q 0 = p₀
  cont : ContinuousOn q (Icc 0 s)
  loc : MapsTo q (Icc 0 s) O
  eqn : ∀ t ∈ Icc (0 : ℝ) s, f (q t) = γ t

variable {O : Set Event} {f : Event → Event} {p₀ : Event} {γ q : ℝ → Event} {a b : ℝ}

lemma Lift.restrict (h : Lift f O p₀ γ b q) (hle : a ≤ b) : Lift f O p₀ γ a q :=
  let hs : Icc 0 a ⊆ Icc 0 b := Icc_subset_Icc le_rfl hle
  ⟨h.start, h.cont.mono hs, h.loc.mono_left hs, fun t ht => h.eqn t (hs ht)⟩

lemma Lift.first (hf : p₀ ∈ O) (h0 : f p₀ = γ 0) :
    Lift f O p₀ γ 0 (fun _ => p₀) :=
  ⟨rfl, continuousOn_const, fun _ _ => hf, by simp [h0]⟩

lemma Lift.extend (h : Lift f O p₀ γ a q) (hγ : Continuous γ) (ha : 0 ≤ a) (hab : a ≤ b)
    (e : Chart) (he : f = e) (he' : e.source ⊆ O) (hp : q a ∈ e.source)
    (hj : MapsTo γ (Icc a b) e.target) :
    ∃ w, Lift f O p₀ γ b w := by
  let w := fun t => if t ≤ a then q t else e.symm (γ t)
  have hL : EqOn w q (Icc 0 a) := fun _ ht => ite_eq_left ht.2
  have hR : EqOn w (e.symm ∘ γ) (Icc a b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|ht
    · rw [hL (right_mem_Icc.mpr ha),comp_apply,← h.eqn a (right_mem_Icc.mpr ha),he,e.left_inv hp]
    exact ite_eq_right ht.not_ge
  have hd : Icc 0 b = Icc 0 a ∪ Icc a b := (Icc_union_Icc_eq_Icc ha hab).symm
  refine ⟨w,(hL (left_mem_Icc.mpr ha)).trans h.start,?_,?_,?_⟩
  · rw [hd]
    exact (h.cont.congr hL).union_of_isClosed
      ((e.continuousOn_symm.comp hγ.continuousOn hj).congr hR) isClosed_Icc isClosed_Icc
  · intro t ht
    rw [hd] at ht
    rcases ht with ht|ht
    · rw [hL ht]; exact h.loc ht
    rw [hR ht]; exact he' (e.map_target (hj ht))
  · intro t ht
    rw [hd] at ht
    rcases ht with ht|ht
    · rw [hL ht]; exact h.eqn t ht
    rw [hR ht,comp_apply,he,e.right_inv (hj ht)]

lemma lift_unit (hO : IsOpen O) (hl : IsLocalHomeomorphOn f O)
    (hγ : Continuous γ) (hf : p₀ ∈ O) (h0 : f p₀ = γ 0)
    {K : Set Event} (hc : IsCompact K) (hs : K ⊆ O)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ q, Lift f O p₀ γ t q → q t ∈ K) :
    ∃ w, Lift f O p₀ γ 1 w := by
  let B : Set (ℝ × Event) := Icc (0:ℝ) 1 ×ˢ K
  let A := {p ∈ B | f p.2 = γ p.1}
  have hB : IsCompact B := isCompact_Icc.prod hc
  have hA : IsCompact A := by
    have hg : ContinuousOn (γ ∘ Prod.fst) B := (hγ.comp continuous_fst).continuousOn
    have hf' : ContinuousOn (f ∘ Prod.snd) B :=
      hl.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hs hp.2)
    exact hB.of_isClosed_subset (hB.isClosed.isClosed_eq hf' hg) (fun _ hp => hp.1)
  have hl' : ∀ x : O, ∃ e : Chart, x.val ∈ e.source ∧ f = e ∧ e.source ⊆ O := by
    intro x
    obtain ⟨e,hx,he⟩ := hl x x.property
    exact ⟨e.restr O,⟨hx,mem_interior_iff_mem_nhds.mpr (hO.mem_nhds x.property)⟩,
      he, fun _ hr => interior_subset hr.2⟩
  choose e het he hsub using hl'
  let D := fun x : O => (γ ⁻¹' (e x).target) ×ˢ (e x).source
  have ho (x : O) : IsOpen (D x) :=
    ((e x).open_target.preimage hγ).prod (e x).open_source
  have hu : A ⊆ ⋃ x, D x := by
    rintro ⟨t,p⟩ ⟨⟨_,hp⟩,hg⟩
    let x : O := ⟨p,hs hp⟩
    refine mem_iUnion.mpr ⟨x,?_,het x⟩
    change γ t ∈ (e x).target
    rw [← show f p = γ t from hg,he x]
    exact (e x).map_source (het x)
  obtain ⟨δ,hδ,hδ'⟩ := lebesgue_number_lemma_of_metric hA ho hu
  let t := Icc.addNSMul (show (0:ℝ) ≤ 1 by norm_num) (δ/2)
  have ht : Monotone t := Icc.monotone_addNSMul _ (half_pos hδ).le
  have ht' : ∀ n : ℕ, ∃ q, Lift f O p₀ γ (t n) q := by
    intro n
    induction n with
    | zero => rw [show (t 0 : ℝ) = 0 from Icc.addNSMul_zero _]; exact ⟨_, Lift.first hf h0⟩
    | succ n ih =>
      obtain ⟨q,hq⟩ := ih
      have hj := (t n).property
      have hj' := h _ hj _ hq
      have ha : ((t n : ℝ),q (t n)) ∈ A :=
        ⟨⟨hj,hj'⟩,hq.eqn _ (right_mem_Icc.mpr hj.1)⟩
      obtain ⟨x,hx⟩ := hδ' _ ha
      have hn : (t n : ℝ) ≤ t (n+1) := ht n.le_succ
      refine hq.extend hγ hj.1 hn (e x) (he x) (hsub x) (hx (mem_ball_self hδ)).2 ?_
      intro r hr
      have hr' : r ∈ Icc (0:ℝ) 1 :=
        ⟨hj.1.trans hr.1,hr.2.trans (t (n+1)).property.2⟩
      have hr'' : (⟨r,hr'⟩ : Icc (0:ℝ) 1) ∈ Icc (t n) (t (n+1)) := hr
      have hrδ : |r - (t n : ℝ)| ≤ δ/2 :=
        Icc.abs_sub_addNSMul_le _ (half_pos hδ).le n hr''
      exact (hx (show (r,q (t n)) ∈ ball ((t n : ℝ),q (t n)) δ by
        rw [mem_ball,Prod.dist_eq,dist_self,max_lt_iff,Real.dist_eq]
        exact ⟨hrδ.trans_lt (half_lt_self hδ),hδ⟩)).1
  obtain ⟨n,hn⟩ := Icc.addNSMul_eq_right (show (0:ℝ) ≤ 1 by norm_num) (half_pos hδ)
  have hn' : (t n : ℝ) = 1 := hn n le_rfl
  exact hn' ▸ ht' n

end TruthMines.Results.NullFaceAttachment
