module

public import TruthMines.Results.OddGirthOrder.Growth

/-!
# An interval reaching out from a new vertex

Truncate the interval in a ball of radius 274m at 500m steps in each
direction. If both ends correspond to actual exits, the first and last
41m+1 terms are all outside the ball of radius 191m. Otherwise there are
already too many terms for one side of the reference run and all the
newly removed vertices together.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.OddGirthOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} {S : Finset V}
    {g : ℕ → V} {n : ℕ} {x : V} {D : Finset V}

lemma exit_window (hg : Run G S (1000*m) g) (hm : 100 ≤ m) (hG : G.Connected)
    (hn : 2000*m ≤ n) (hx : g n ∈ D) (hd : D ⊆ disk G x (191*m)) (hs : D.card ≤ 300*m) :
    ∃ s z, z ≤ s+1000*m ∧ (∀ l, s ≤ l → l ≤ z → g l ∈ disk G x (274*m)) ∧
      ∀ F : Finset V, F.card ≤ 82*m → (∀ l, s ≤ l → l ≤ z → g l ∈ F ∨ g l ∈ D) → False := by
  have hc := mem_disk.mp (hd hx)
  have pl : ∃ a, 500*m+1 ≤ a ∨ 274*m < G.dist x (g (n-a)) := ⟨_, .inl le_rfl⟩
  have pr : ∃ b, 500*m+1 ≤ b ∨ 274*m < G.dist x (g (n+b)) := ⟨_, .inl le_rfl⟩
  let a := Nat.find pl
  let b := Nat.find pr
  have ha : a ≤ 500*m+1 := Nat.find_min' pl (.inl le_rfl)
  have hb : b ≤ 500*m+1 := Nat.find_min' pr (.inl le_rfl)
  have he : 500*m+1 ≤ a ∨ 274*m < G.dist x (g (n-a)) := Nat.find_spec pl
  have he' : 500*m+1 ≤ b ∨ 274*m < G.dist x (g (n+b)) := Nat.find_spec pr
  have ha' : 41*m+1 < a := by
    have h := hG.dist_triangle (u := x) (v := g n) (w := g (n-a))
    have h' := hg.dist_of_interval (i := n) (j := n-a) (r := a) (by omega) (by omega)
    omega
  have hb' : 41*m+1 < b := by
    have h := hG.dist_triangle (u := x) (v := g n) (w := g (n+b))
    have h' := hg.step n (n+b) (by omega)
    omega
  let s := n-a+1
  let z := n+b-1
  have hsz : s = n-a+1 ∧ z = n+b-1 := ⟨rfl, rfl⟩
  have hlen : z ≤ s+1000*m := by omega
  refine ⟨s, z, hlen, ?_, ?_⟩
  · intro l hl hl'
    apply mem_disk.mpr
    by_contra! h
    rcases le_total l n with heq | heq
    · have h₀ : a ≤ n-l := Nat.find_min' pl (.inr (by rwa [Nat.sub_sub_self heq]))
      omega
    · have h₀ : b ≤ l-n := Nat.find_min' pr (.inr (by rwa [Nat.add_sub_of_le heq]))
      omega
  · intro F hF hall
    have hsize := (hg.card_le hlen (U := F ∪ D)
      (fun i hi hi' ↦ mem_union.mpr (hall i hi hi'))).trans (card_union_le _ _)
    have hleft := he.resolve_left (by omega)
    have hright := he'.resolve_left (by omega)
    let L := Icc s (s+41*m)
    let R := Icc (z-41*m) z
    have hsub : (L ∪ R).image g ⊆ F := by
      intro y hy
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
      rcases mem_union.mp hl with hl | hl
      · have := mem_Icc.mp hl
        apply (hall l (by omega) (by omega)).resolve_right
        intro hlD
        have h₁ := mem_disk.mp (hd hlD)
        have h₂ := hg.dist_of_interval (i := l) (j := n-a) (r := 41*m+1)
          (by omega) (by omega)
        have h₃ := hG.dist_triangle (u := x) (v := g l) (w := g (n-a))
        omega
      · have := mem_Icc.mp hl
        apply (hall l (by omega) (by omega)).resolve_right
        intro hlD
        have h₁ := mem_disk.mp (hd hlD)
        have h₂ := hg.step l (n+b) (by omega)
        have h₃ := hG.dist_triangle (u := x) (v := g l) (w := g (n+b))
        omega
    have hdis : Disjoint (L.image g) (R.image g) := by
      refine disjoint_left.mpr ?_
      intro y hy hy'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      obtain ⟨j, hj, hj'⟩ := mem_image.mp hy'
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      exact hg.inj i j (by omega) (by omega) hj'.symm
    have h := card_le_card hsub
    rw [image_union, card_union_of_disjoint hdis] at h
    unfold L R at h
    rw [hg.card_image (by omega), hg.card_image (by omega)] at h
    omega

end TruthMines.Results.OddGirthOrder
