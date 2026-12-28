module

public import TruthMines.Results.FiveBody.Trigger

/-!
# Stopping at a triple or binary energy threshold
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

def Threshold (ι : Type*) :=
  {p : ι × ι // p.1 ≠ p.2} ⊕
  {p : ι × ι × ι // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

instance {ι : Type*} [Finite ι] : Finite (Threshold ι) := by
  unfold Threshold
  infer_instance

def gap {ι : Type*} {m : ι → ℝ} (hm : ∀ i, 0 < m i) (A v : ℝ)
    (q u : Config ι) : Threshold ι → ℝ
  | .inl p => binding hm q u p.1.1 p.1.2 + v^2
  | .inr p => diameter q p.1.1 p.1.2.1 p.1.2.2 - 2*A/v^2

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

def Safe (hm : ∀ i, 0 < m i) (A v : ℝ) (x y : Config ι) : Prop :=
  ∀ p, 0 ≤ gap hm A v x y p

namespace Safe

omit [Fintype ι] in
lemma lower {x y : Config ι} (h : Safe hm A v x y) {i j : ι} (hij : i ≠ j) :
    -(v^2) ≤ binding hm x y i j :=
  neg_le_iff_add_nonneg.mpr (h (.inl ⟨(i,j),hij⟩))

omit [Fintype ι] in
lemma spread {x y : Config ι} (h : Safe hm A v x y) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : 2*A/v^2 ≤ diameter x i j k :=
  sub_nonneg.mp (h (.inr ⟨(i,j,k),hij,hik,hjk⟩))

lemma guard {x y : Config ι} (h : Safe hm A v x y) (hd : 0 < d)
    (hs : 100*d ≤ 2*A/v^2) (hb : v^2 ≤ B) (hmass : ∀ i j, m i*m j ≤ B*d)
    (he : totalEnergy m x y ≤ B) : Function.Injective x → Guard hm d B x y :=
  fun hf => ⟨hd,(sq_nonneg _).trans hb,hmass,hf,he,
    fun _ _ hij => (neg_le_neg hb).trans (h.lower hij),
    fun _ _ _ hij hik hjk => hs.trans (h.spread hij hik hjk)⟩

end Safe

namespace Regular

lemma gap_cont (h : Regular m q u (Icc 0 T)) (p : Threshold ι) :
    ContinuousOn (fun t => gap hm A v (q t) (u t) p) (Icc 0 T) := by
  cases p with
  | inl p => exact (h.binding_cont p.2).add continuousOn_const
  | inr p => exact (h.diameter_cont _ _ _).sub continuousOn_const

theorem stopping (h : Regular m q u (Icc 0 T))
    (h₀ : ∀ p, 0 < gap hm A v (q 0) (u 0) p)
    (hh : ∃ t ∈ Icc 0 T, ∃ p, gap hm A v (q t) (u t) p ≤ 0) :
    ∃ b ∈ Ioc 0 T, (∀ t ∈ Icc 0 b, Safe hm A v (q t) (u t)) ∧
      ((∃ i j, i ≠ j ∧ binding hm (q b) (u b) i j = -(v^2)) ∨
       (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ diameter (q b) i j k = 2*A/v^2)) := by
  obtain ⟨b,hb,hs,p,he⟩ := first_contact
    (fun p t => gap hm A v (q t) (u t) p) (h.gap_cont) h₀ hh
  refine ⟨b,hb,hs,?_⟩
  cases p with
  | inl p => exact Or.inl ⟨_,_,p.2,eq_neg_of_add_eq_zero_left he⟩
  | inr p => exact Or.inr ⟨_,_,_,p.2.1,p.2.2.1,p.2.2.2,sub_eq_zero.mp he⟩

end Regular
end TruthMines.FiveBody
