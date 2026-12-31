module

public import TruthMines.Results.RationalTwists.Grid
public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormResidues

/-!
# Congruences and signs on a scaled grid

A predicate is stable if, outside O(N) exceptional cells of any
N by N grid, its value on scaled points in each cell depends only
on the residue class of the integer point. Finite Boolean operations
preserve this property.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

def scaled (X : ℝ) (p : Point) := X⁻¹ • realPt p

abbrev Test := ℝ → Point → Prop

def Stable (P : Test) :=
  ∃ (m K : ℕ), 0 < m ∧ ∀ (r : Finset ℤ) (d : ℝ), 0 < d → ∃ E : Finset Point,
    #E ≤ K * #r ∧ ∀ z ∈ r ×ˢ r, z ∉ E → ∀ X Y : ℝ, 0 < X → 0 < Y → ∀ p q : Point,
      scaled X p ∈ cell d z → scaled Y q ∈ cell d z → congr m p q → (P X p ↔ P Y q)

variable {P Q : Test}

lemma Stable.of_congr {m : ℕ} (hm : 0 < m)
    (h : ∀ X Y : ℝ, 0 < X → 0 < Y → ∀ p q : Point, congr m p q → (P X p ↔ P Y q)) :
    Stable P :=
  ⟨m,0,hm,fun _ _ _ => ⟨∅,by simp,fun _ _ _ X Y hx hy p q _ _ => h X Y hx hy p q⟩⟩

lemma Stable.const (b : Prop) : Stable (fun _ _ => b) :=
  Stable.of_congr one_pos (by intros; rfl)

lemma Stable.equiv (h : Stable P) (he : ∀ X : ℝ, 0 < X → ∀ p, P X p ↔ Q X p) :
    Stable Q := by
  obtain ⟨m,K,hm,h⟩ := h
  refine ⟨m,K,hm,?_⟩
  intro r d hd
  obtain ⟨E,hE,k⟩ := h r d hd
  refine ⟨E,hE,?_⟩
  intro z hz h' X Y hx hy p q hp hq hc
  rw [← he X hx,← he Y hy]
  exact k z hz h' X Y hx hy p q hp hq hc

lemma Stable.not (h : Stable P) : Stable (fun X p => ¬P X p) := by
  obtain ⟨m,K,hm,h⟩ := h
  refine ⟨m,K,hm,?_⟩
  intro r d hd
  obtain ⟨E,hE,k⟩ := h r d hd
  exact ⟨E,hE,fun z hz h' X Y hx hy p q hp hq hc =>
    not_congr (k z hz h' X Y hx hy p q hp hq hc)⟩

lemma Stable.and (h : Stable P) (k : Stable Q) : Stable (fun X p => P X p ∧ Q X p) := by
  obtain ⟨m,K,hm,h⟩ := h
  obtain ⟨n,L,hn,k⟩ := k
  refine ⟨m*n,K+L,by positivity,?_⟩
  intro r d hd
  obtain ⟨E,hE,h'⟩ := h r d hd
  obtain ⟨D,hD,k'⟩ := k r d hd
  refine ⟨E ∪ D,by rw [add_mul]; exact (card_union_le ..).trans (Nat.add_le_add hE hD),?_⟩
  intro z hz h₀ X Y hx hy p q hp hq hc
  rw [mem_union,not_or] at h₀
  exact and_congr (h' z hz h₀.1 X Y hx hy p q hp hq (hc.weaken (dvd_mul_right ..)))
    (k' z hz h₀.2 X Y hx hy p q hp hq (hc.weaken (dvd_mul_left ..)))

lemma Stable.or (h : Stable P) (k : Stable Q) : Stable (fun X p => P X p ∨ Q X p) :=
  (h.not.and k.not).not.equiv (by intros; tauto)

lemma Stable.any {α : Type} {s : Finset α} {R : α → Test} (h : ∀ i ∈ s, Stable (R i)) :
    Stable (fun X p => ∃ i ∈ s, R i X p) := by
  induction s using Finset.induction_on with
  | empty => simpa using Stable.const False
  | @insert i t hi ih =>
    rw [forall_mem_insert] at h
    simpa only [exists_mem_insert] using h.1.or (ih h.2)

private lemma corner {C : Curve} {d : ℝ} {z : Point} {x : ℝ × ℝ}
    (hd : 0 < d) (he : ¬touches C d z) (hx : x ∈ cell d z) :
    0 < C.evalEval (edge d z.1) (edge d z.2) * C.evalEval x.1 x.2 := by
  have h₁ := same_sign (eval_second C (edge d z.1)) hx.2 (fun y hy hy' =>
    he ⟨_,(edge_mem hd _).1,y,hy,hy'⟩)
  have h₂ := same_sign (eval_first C x.2) hx.1 (fun t ht ht' => he ⟨t,ht,_,hx.2,ht'⟩)
  exact signs_chain h₁ h₂

lemma stable_positive (C : Curve) :
    Stable (fun X p => 0 < C.evalEval (scaled X p).1 (scaled X p).2) := by
  by_cases hc : C = 0
  · subst C
    simpa using Stable.const False
  obtain ⟨K,h⟩ := grid_bound C hc
  refine ⟨1,K,one_pos,fun r d hd => ⟨touched C r d,h r d hd,?_⟩⟩
  intro z hz h' X Y hx hy p q hp hq _
  have he : ¬touches C d z := fun ht => h' (mem_filter.mpr ⟨hz,ht⟩)
  have h₁ := corner hd he hp
  have h₂ := corner hd he hq
  rw [mul_comm] at h₁
  rcases mul_pos_iff.mp (signs_chain h₁ h₂) with ⟨a,b⟩|⟨a,b⟩
  · exact iff_of_true a b
  exact iff_of_false a.not_gt b.not_gt

end RationalTwists
