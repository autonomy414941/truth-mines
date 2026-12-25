module

public import TruthMines.Results.OddGirthOrder.Layer
public import TruthMines.Results.OddGirthOrder.Window

/-!
# Excluding runs near a changed ball

Most of the original deletion set in a ball consists of terms of the
reference run. After an exchange only its two outer portions can remain.
A shortcut between them would violate the bound on surplus vertices.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.OddGirthOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} {S T : Finset V}
    {b : V → Bool} {g : ℕ → V} {x : V}

namespace Patch

variable (P : Patch G S b m x) (H : Small G S b m)

local notation "c₀" => 2000*m

include P H in
private lemma separated {i j r : ℕ} (hr : r ≤ 191*m)
    (hi : 1000*m ≤ i) (hlo : i+r < j) (hhi : j+r+5*m ≤ i+1000*m) :
    2*r ≤ G.dist (P.ref i) (P.ref j) + 10*m := by
  by_contra! h
  let L := Icc (i-r) (i+r)
  let R := Icc j (j+5*m)
  have hdis : Disjoint (L.image P.ref) (R.image P.ref) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hz
    obtain ⟨n, hn, he⟩ := mem_image.mp hz'
    have := mem_Icc.mp hl
    have := mem_Icc.mp hn
    exact P.run.inj l n (by omega) (by omega) he.symm
  have hsub : (L ∪ R).image P.ref ⊆ S ∩ disk G (P.ref i) (2*r) := by
    intro w hw
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
    refine mem_inter.mpr ⟨P.run.mem l, mem_disk.mpr ?_⟩
    rcases mem_union.mp hl with hl | hl
    · have := mem_Icc.mp hl
      exact P.run.dist_of_interval (by omega) (by omega)
    · have := mem_Icc.mp hl
      have := P.run.step j l (by omega)
      exact (H.conn.dist_triangle (v := P.ref j)).trans (by omega)
  have hc := (card_le_card hsub).trans (H.sparse P.run hi (by omega))
  rw [image_union, card_union_of_disjoint hdis] at hc
  unfold L R at hc
  rw [P.run.card_image (by omega), P.run.card_image (by omega)] at hc
  omega

include P in
private lemma extra {t e : ℕ} (ht : t ≤ 427*m) (hc : (S ∩ disk G x (2*t)).card ≤ 2*t+e) :
    ((S ∩ disk G x (2*t)) \ ((Icc (c₀-t) (c₀+t)).image P.ref)).card ≤ e := by
  have hin : (Icc (c₀-t) (c₀+t)).image P.ref ⊆ S ∩ disk G x (2*t) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have := mem_Icc.mp hi
    refine mem_inter.mpr ⟨P.run.mem _, mem_disk.mpr ?_⟩
    have hd := P.run.dist_of_interval (i := 2000*m) (j := i) (r := t) (by omega) (by omega)
    rwa [P.center] at hd
  rw [card_sdiff_of_subset hin, P.run.card_image (by omega)]
  omega

include P H in
lemma no_passage (hg : Run G T (1000*m) g)
    {t r s z e : ℕ} (ht : t ≤ 427*m) (hr : 120*m ≤ r) (hr' : r ≤ P.radius)
    (htr : 2*t+r+5*m ≤ 1000*m)
    (hc : (S ∩ disk G x (2*t)).card ≤ 2*t+e)
    (D L : Finset V) (hlens : (2*t+r ≤ 720*m ∧ L = lens G m P.ref) ∨ L = univ)
    (hcost : D.card + (D ∩ L).card + 2*e ≤ r + 119*m) (hfew : (D ∩ L).card + e ≤ 114*m)
    (hlen : z ≤ s+1000*m)
    (hsize : ∀ F : Finset V, F.card ≤ t-60*m + e →
      (∀ l, s ≤ l → l ≤ z → g l ∈ F ∨ g l ∈ D) → False)
    (hwin : ∀ l, s ≤ l → l ≤ z → g l ∈ disk G x (2*t) ∧
      ((g l ∈ S ∧ g l ∉ disk G x P.radius) ∨ g l ∈ D)) : False := by
  let A := (Icc (c₀-t) (c₀-r/2-1)).image P.ref
  let B := (Icc (c₀+r/2+1) (c₀+t)).image P.ref
  let E := (S ∩ disk G x (2*t)) \ ((Icc (c₀-t) (c₀+t)).image P.ref)
  have hm := H.scale
  have hrhi : r ≤ 191*m := hr'.trans P.hi.le
  have he : E.card ≤ e := P.extra ht hc
  have ha : A.card ≤ t-60*m := by
    unfold A
    rw [P.run.card_image (by omega)]
    omega
  have hb : B.card ≤ t-60*m := by
    unfold B
    rw [P.run.card_image (by omega)]
    omega
  have hall (l : ℕ) (h₁ : s ≤ l) (h₂ : l ≤ z) : g l ∈ A ∨ g l ∈ B ∨ g l ∈ E ∪ D := by
    obtain ⟨hlx, hold | hnew⟩ := hwin l h₁ h₂
    · by_cases h : g l ∈ (Icc (c₀-t) (c₀+t)).image P.ref
      · obtain ⟨i, hi, eq⟩ := mem_image.mp h
        have := mem_Icc.mp hi
        by_cases hleft : i ≤ c₀-r/2-1
        · exact .inl (mem_image.mpr ⟨i, mem_Icc.mpr ⟨by omega, hleft⟩, eq⟩)
        by_cases hright : c₀+r/2+1 ≤ i
        · exact .inr (.inl (mem_image.mpr ⟨i, mem_Icc.mpr ⟨hright, by omega⟩, eq⟩))
        apply (hold.2 _).elim
        apply mem_disk.mpr
        have hd := P.run.dist_of_interval (i := 2000*m) (j := i) (r := r/2) (by omega) (by omega)
        rw [P.center, eq] at hd
        exact hd.trans (by omega)
      · exact .inr (.inr (mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hold.1, hlx⟩, h⟩)))
    · exact .inr (.inr (mem_union_right _ hnew))
  have hl : ((E ∪ D) ∩ L).card ≤ e + (D ∩ L).card := by
    have hsub : (E ∪ D) ∩ L ⊆ E ∪ (D ∩ L) := by
      intro w hw
      obtain ⟨h₁, h₂⟩ := mem_inter.mp hw
      rcases mem_union.mp h₁ with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨h, h₂⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right he _))
  have hw := card_union_le E D
  refine no_window (A := A) (B := B) (L := L) hg hm hr ?_ ?_ (by omega) (by omega)
    hlen ?_ ?_ hall
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    exact P.separated H hrhi (by omega) (by omega) (by omega)
  · intro a ha b hb y hy hy'
    rcases hlens with ⟨ht', rfl⟩ | rfl
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      refine mem_inter.mpr ⟨mem_disk.mpr ?_, mem_disk.mpr ?_⟩
      · have := P.run.dist_of_interval (i := 1820*m) (j := i) (r := (360*m-r)/2)
          (by omega) (by omega)
        exact (H.conn.dist_triangle (v := P.ref i)).trans (by omega)
      · have := P.run.dist_of_interval (i := 2180*m) (j := j) (r := (360*m-r)/2)
          (by omega) (by omega)
        exact (H.conn.dist_triangle (v := P.ref j)).trans (by omega)
    · exact mem_univ _
  · by_contra! h
    apply hsize (B ∪ E) ((card_union_le _ _).trans (Nat.add_le_add hb he))
    intro l hl hl'
    rcases (hall l hl hl').resolve_left (h l hl hl') with hB | hED
    · exact .inl (mem_union_left _ hB)
    · exact (mem_union.mp hED).imp_left (mem_union_right _)
  · by_contra! h
    apply hsize (A ∪ E) ((card_union_le _ _).trans (Nat.add_le_add ha he))
    intro l hl hl'
    rcases hall l hl hl' with hA | hB | hED
    · exact .inl (mem_union_left _ hA)
    · exact (h l hl hl' hB).elim
    · exact (mem_union.mp hED).imp_left (mem_union_right _)

end Patch

end TruthMines.Results.OddGirthOrder
