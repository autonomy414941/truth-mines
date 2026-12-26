module

public import TruthMines.Results.SphericalPoints.Cuts

/-!
# Discrepancy on one line

Enclose each nonempty piece of the first grid by its extreme points.
Every node of the second grid between these extremes belongs to the piece.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace SphericalPoints.Mesh

variable {R : ℝ} {d : ℕ} {P : ℝ → Prop}

def count (G : Mesh R) (P : ℝ → Prop) : ℝ := #(G.nodes.filter P)

lemma count_nonneg (G : Mesh R) (P : ℝ → Prop) : 0 ≤ G.count P := by
  unfold count
  positivity

lemma compare_interval (G H : Mesh R)
    (hc : ∀ a b, P a → P b → ∀ t, a ≤ t → t ≤ b → P t) :
    G.h * G.count P ≤ H.h * H.count P + (G.h + H.h) := by
  rcases (G.nodes.filter P).eq_empty_or_nonempty with h|h
  · have hg : G.count P = 0 := by simp [count,h]
    have := G.pos
    have := H.pos
    have := H.count_nonneg P
    rw [hg,mul_zero]
    positivity
  obtain ⟨a,ha,hl⟩ := exists_min_image _ id h
  obtain ⟨b,hb,hr⟩ := exists_max_image _ id h
  obtain ⟨ha',hpa⟩ := mem_filter.mp ha
  obtain ⟨hb',hpb⟩ := mem_filter.mp hb
  have haR := (G.inside _ ha').1
  have hbR := (G.inside _ hb').2
  have hab : a ≤ b := hl _ hb
  have hu : G.nodes.filter P ⊆ clip G.nodes a b := fun t ht =>
    mem_clip.mpr ⟨(mem_filter.mp ht).1,hl _ ht,hr _ ht⟩
  have hv : clip H.nodes a b ⊆ H.nodes.filter P := by
    intro t ht
    obtain ⟨hm,h₁,h₂⟩ := mem_clip.mp ht
    exact mem_filter.mpr ⟨hm,hc _ _ hpa hpb _ h₁ h₂⟩
  have hg := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card hu)) G.pos.le
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card hv)) H.pos.le
  unfold count
  linarith [(abs_le.mp (G.approx a b haR hab hbR)).2,
    (abs_le.mp (H.approx a b haR hab hbR)).1]

lemma split_count (G : Mesh R) (P : ℝ → Prop) {r : ℝ → ℕ} (hr : ∀ t, r t ≤ 2*d) :
    G.count P = ∑ i ∈ range (2*d+1), G.count (fun t => P t ∧ r t = i) := by
  have hm : Set.MapsTo r (↑(G.nodes.filter P)) (↑(range (2*d+1))) :=
    fun t _ => mem_range.mpr (Nat.lt_succ_of_le (hr t))
  unfold count
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine sum_congr rfl fun i _ => congrArg (fun S : Finset ℝ => (#S:ℝ)) ?_
  ext t
  simp [and_assoc]

lemma compare (G H : Mesh R) (hp : Cuts d P) :
    G.h * G.count P ≤ H.h * H.count P + (2*(d:ℝ)+1)*(G.h+H.h) := by
  obtain ⟨r,hr,hc⟩ := hp.pieces
  rw [G.split_count _ hr,H.split_count _ hr,mul_sum,mul_sum]
  have he : (2*(d:ℝ)+1)*(G.h+H.h) = ∑ _i ∈ range (2*d+1), (G.h+H.h) := by
    simp [nsmul_eq_mul,mul_add]
  rw [he,← sum_add_distrib]
  exact sum_le_sum fun i _ =>
    compare_interval G H (fun a b ha hb => hc i a b ha.1 ha.2 hb.1 hb.2)

end SphericalPoints.Mesh
