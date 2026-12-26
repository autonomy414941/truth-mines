module

public import TruthMines.Results.OddGirthOrder.Growth
import Mathlib.Tactic.Linarith

/-!
# Two overlapping balls

Fix a reference run through x, and two vertices u and v on it, each
180m indices from x. Applying the exchange argument to the growing
union bounds the overlap. In particular very few vertices at distance
greater than 120m from x are within distance 480m of both u and v.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.OddGirthOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} {S : Finset V}
    {b : V → Bool} {f : ℕ → V}

/-- Two balls of the same radius. -/
def pairDisk (G : SimpleGraph V) (u v : V) (j : ℕ) :=
  disk G u j ∪ disk G v j

lemma pair_mono {p q : ℕ} (u v : V) (h : p ≤ q) :
    pairDisk G u v p ⊆ pairDisk G u v q :=
  union_subset_union (disk_mono _ h) (disk_mono _ h)

namespace Small

variable (H : Small G S b m) (hf : Run G S (1000*m) f)

local notation "x₀" => f (2000*m)
local notation "u₀" => f (1820*m)
local notation "v₀" => f (2180*m)

include H hf in
lemma pair_cost {j : ℕ} (hj : j < 480*m) :
    (pairDisk G u₀ v₀ j).card + 2 * (S ∩ pairDisk G u₀ v₀ j).card ≤
      (pairDisk G u₀ v₀ (j+1)).card := by
  refine H.cost x₀ (pair_mono _ _ (by omega)) ?_ ?_
  · intro y hy
    rcases mem_union.mp hy with hu | hv
    · have h₁ := hf.dist_of_interval (i := 2000*m) (j := 1820*m) (r := 180*m)
        (by omega) (by omega)
      have := mem_disk.mp hu
      exact (H.conn.dist_triangle (v := u₀)).trans (by omega)
    · have h₁ := hf.dist_of_interval (i := 2000*m) (j := 2180*m) (r := 180*m)
        (by omega) (by omega)
      have := mem_disk.mp hv
      exact (H.conn.dist_triangle (v := v₀)).trans (by omega)
  · intro y z e hy
    rcases mem_union.mp hy with hu | hv
    · exact mem_union_left _ (disk_step H.conn e hu)
    · exact mem_union_right _ (disk_step H.conn e hv)

include hf in
private lemma before_meeting {j : ℕ} (hj : j < 360*m) :
    2*j ≤ (S ∩ pairDisk G u₀ v₀ j).card := by
  let L := Icc (1820*m-j/2) (1820*m+j/2)
  let R := Icc (2180*m-j/2) (2180*m+j/2)
  have hd : Disjoint (L.image f) (R.image f) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨l, hl, he⟩ := mem_image.mp hz'
    have h₁ := mem_Icc.mp hi
    have h₂ := mem_Icc.mp hl
    exact hf.inj i l (by omega) (by omega) he.symm
  have hc : 2*j ≤ (L.image f ∪ R.image f).card := by
    rw [card_union_of_disjoint hd]
    unfold L R
    rw [hf.card_image (by omega), hf.card_image (by omega)]
    omega
  apply hc.trans
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with hl | hr
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    have := mem_Icc.mp hi
    refine mem_inter.mpr ⟨hf.mem _, mem_union_left _ (mem_disk.mpr ?_)⟩
    exact (hf.dist_of_interval (r := j/2) (by omega) (by omega)).trans (by omega)
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    have := mem_Icc.mp hi
    refine mem_inter.mpr ⟨hf.mem _, mem_union_right _ (mem_disk.mpr ?_)⟩
    exact (hf.dist_of_interval (r := j/2) (by omega) (by omega)).trans (by omega)

include hf in
private lemma after_meeting {j : ℕ} (hl : 360*m ≤ j) (hu : j ≤ 480*m) :
    j+360*m ≤ (S ∩ pairDisk G u₀ v₀ j).card := by
  have h := hf.card_le (a := 1820*m-j/2) (z := 2180*m+j/2) (by omega)
    (U := S ∩ pairDisk G u₀ v₀ j) (by
      intro i hi hj
      refine mem_inter.mpr ⟨hf.mem i, ?_⟩
      by_cases hi' : i ≤ 2000*m
      · apply mem_union_left
        apply mem_disk.mpr
        exact (hf.dist_of_interval (r := j/2) (by omega) (by omega)).trans (by omega)
      · apply mem_union_right
        apply mem_disk.mpr
        exact (hf.dist_of_interval (r := j/2) (by omega) (by omega)).trans (by omega))
  omega

include H hf in
private lemma pair_lower {t : ℕ} (hl : 360*m ≤ t) (hu : t ≤ 480*m) :
    t^2 + 2*(360*m)*t ≤
      (pairDisk G u₀ v₀ t).card + (360*m)^2 + t + 360*m := by
  have h₁ := growth (g := fun r ↦ (pairDisk G u₀ v₀ r).card) 2 0
    (Nat.zero_le (360*m)) (by
      intro j _ hj
      have := H.pair_cost hf (j := j) (by omega)
      have := before_meeting hf hj
      omega)
  have h₂ := growth (g := fun r ↦ (pairDisk G u₀ v₀ r).card) 1 (360*m) hl (by
      intro j hj hj'
      have := H.pair_cost hf (j := j) (by omega)
      have := after_meeting hf hj (by omega)
      omega)
  nlinarith only [h₁, h₂, Nat.zero_le (pairDisk G u₀ v₀ 0).card]

include H hf in
/-- The central ball is contained in the overlap. -/
lemma central_subset (n : ℕ) :
    disk G x₀ n ⊆ disk G u₀ (n+360*m) ∩ disk G v₀ (n+360*m) := by
  intro z hz
  have hz' := mem_disk.mp hz
  have hu := hf.dist_of_interval (i := 1820*m) (j := 2000*m) (r := 180*m)
    (by omega) (by omega)
  have hv := hf.dist_of_interval (i := 2180*m) (j := 2000*m) (r := 180*m)
    (by omega) (by omega)
  exact mem_inter.mpr
    ⟨mem_disk.mpr ((H.conn.dist_triangle (v := x₀)).trans (by omega)),
     mem_disk.mpr ((H.conn.dist_triangle (v := x₀)).trans (by omega))⟩

include H hf in
lemma overlap_bound {n : ℕ} (hn : n ≤ 120*m) :
    (disk G u₀ (n+360*m) ∩ disk G v₀ (n+360*m)).card ≤
      (disk G x₀ n).card + 10220*m^2 := by
  have h₁ := H.ball_upper (hf.rich (n := 1820*m) (by omega)) (j := n+360*m) (by omega)
  have h₂ := H.ball_upper (hf.rich (n := 2180*m) (by omega)) (j := n+360*m) (by omega)
  have h₃ := H.pair_lower hf (t := n+360*m) (by omega) (by omega)
  unfold pairDisk at h₃
  have h₄ := card_union_add_card_inter (disk G u₀ (n+360*m)) (disk G v₀ (n+360*m))
  have h₅ := H.ball_lower (hf.rich (n := 2000*m) (by omega)) (j := n) (by omega)
  nlinarith only [h₁, h₂, h₃, h₄, h₅]

end Small

end TruthMines.Results.OddGirthOrder
