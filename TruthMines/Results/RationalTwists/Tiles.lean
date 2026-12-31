module

public import TruthMines.Results.RationalTwists.Area
public import TruthMines.Results.RationalTwists.Tests
public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormIntervals

/-!
# Disjoint cells with a fixed residue class

Use half-open cells for the count, and their closures for testing the
signs. Each cell has limiting density d²/m² in each residue class.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

def tileSide (m : ℕ) (d X : ℝ) (i a : ℤ) :=
  segment m a (edge d i * X) (edge d (i+1) * X)

def tile (m : ℕ) (d X : ℝ) (i : Point × Point) :=
  tileSide m d X i.1.1 i.2.1 ×ˢ tileSide m d X i.1.2 i.2.2

def location (d : ℝ) (u : ℝ × ℝ) : Point := (⌊u.1/d⌋,⌊u.2/d⌋)

variable {m : ℕ} {d X : ℝ}

lemma location_cell (hd : 0 < d) (u : ℝ × ℝ) : u ∈ cell d (location d u) :=
  ⟨slot_floor hd,slot_floor hd⟩

private lemma mem_side (hm : 0 < m) (hd : 0 < d) (hx : 0 < X) (i a b : ℤ) :
    b ∈ tileSide m d X i a ↔ b ≡ a [ZMOD (m : ℤ)] ∧ ⌊X⁻¹*(b : ℝ)/d⌋ = i := by
  rw [tileSide,mem_segment hm,Int.floor_eq_iff,le_div_iff₀ hd,div_lt_iff₀ hd,
    le_inv_mul_iff₀ hx,inv_mul_lt_iff₀ hx,edge,edge,Int.cast_add,Int.cast_one,
    mul_comm X,mul_comm X]

lemma mem_tile (hm : 0 < m) (hd : 0 < d) (hx : 0 < X) (i : Point × Point) (p : Point) :
    p ∈ tile m d X i ↔ location d (scaled X p) = i.1 ∧ congr m p i.2 := by
  simp only [tile,mem_product,mem_side hm hd hx,BinaryForms.congr,location,
    Prod.ext_iff,scaled,Prod.smul_fst,Prod.smul_snd,realPt,smul_eq_mul]
  tauto

private lemma side_limit (hm : 0 < m) (hd : 0 < d) (i a : ℤ) :
    Tendsto (fun X : ℝ => (#(tileSide m d X i a) : ℝ) / X) atTop (𝓝 (d/m)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  have he : edge d i * X ≤ edge d (i+1) * X := by
    rw [edge_succ]; gcongr; linarith
  have h := card_segment hm a he
  rw [Real.dist_eq,div_sub' hx.ne',abs_div,abs_of_pos hx,div_le_iff₀ hx,inv_mul_cancel₀ hx.ne']
  rw [show X * (d/m) = (edge d (i+1)*X-edge d i*X)/m by rw [edge_succ]; ring]
  exact h

lemma tile_density (hm : 0 < m) (hd : 0 < d) (i : Point × Point) :
    HasDensity (fun X => #(tile m d X i)) := by
  refine ⟨(d/m)*(d/m),?_⟩
  simp only [tile,card_product,Nat.cast_mul,sq,← div_mul_div_comm]
  exact (side_limit hm hd _ _).mul (side_limit hm hd _ _)

lemma tiles_density (hm : 0 < m) (hd : 0 < d) (s : Finset (Point × Point))
    (hs : ∀ i ∈ s, residue m i.2 = i.2) :
    HasDensity (fun X => #(s.biUnion (tile m d X))) := by
  refine (HasDensity.sum s (fun i _ => tile_density hm hd i)).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  have hi : Set.PairwiseDisjoint ↑s (tile m d X) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨h₁,h₂⟩ := (mem_tile hm hd hx i p).mp hp
    obtain ⟨h₃,h₄⟩ := (mem_tile hm hd hx j p).mp hp'
    apply hij
    refine Prod.ext (h₁.symm.trans h₃) ?_
    rw [← hs i hi,← hs j hj]
    exact (same_residue.mpr h₂).symm.trans (same_residue.mpr h₄)
  rw [card_biUnion hi,Nat.cast_sum]

lemma location_count (hd : 0 < d) (hx : 0 < X) (hu : 1 ≤ d*X) (z : Point) :
    Bound (fun p => location d (scaled X p) = z) (16*(d*X)^2) := by
  have hb (i : ℤ) : Bound (fun b : ℤ => ⌊X⁻¹*(b : ℝ)/d⌋ = i) (4*(d*X)) := by
    have hh := band one_pos 0 (edge d i*X) (show ((1:ℕ) : ℝ) ≤ d*X by simpa)
    simp only [Nat.cast_one,div_one] at hh
    apply hh.mono
    intro b he
    have hg : b ∈ tileSide 1 d X i 0 := (mem_side one_pos hd hx ..).mpr ⟨by simp [Int.ModEq],he⟩
    obtain ⟨_,h₁,h₂⟩ := (mem_segment one_pos).mp hg
    rw [edge_succ] at h₂
    exact ⟨by simp [Int.ModEq],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ((hb z.1).product (hb z.2)).weaken (le_of_eq (by ring)) |>.mono ?_
  exact fun p hp => ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩

end RationalTwists
