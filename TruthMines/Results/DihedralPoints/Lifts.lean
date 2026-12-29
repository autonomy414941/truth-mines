module

public import TruthMines.Results.DihedralPoints.Representatives

/-!
# Integral lifts of points in a fixed power class
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {f : Form} {k A : ℕ} {α F v : O f} {B : ℝ}

def Lift (k : ℕ) (F v α : O f) : Prop :=
  F * v^k = (denom f F : O f)^k * α

lemma Lift.rational (h : Lift k F v α) (hF : F ≠ 0) :
    embed f F * (embed f v / denom f F)^k = embed f α := by
  have hd : (denom f F : K f) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos _ hF).ne'
  have he := congrArg (embed f) h
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast] at he
  rw [div_pow, ← mul_div_assoc,div_eq_iff (pow_ne_zero _ hd),he,mul_comm]

lemma Lift.unique {β : O f} (h : Lift k F v α) (h' : Lift k F v β) (hF : F ≠ 0) :
    α = β := embed_injective f ((h.rational hF).symm.trans (h'.rational hF))

lemma Lift.norm (hk : 0 < k) (hF : Admissible k F A)
    {x y : ℤ} {z : ℕ} (h : Lift k F v (pack f x y)) (hp : Point f k x y z) :
    A * N f v = denom f F ^ 2 * z := by
  have e := congrArg (N f) h
  rw [N_mul,N_mul,N_pow,N_pow,N_nat,hF.norm,hp.norm] at e
  apply (Nat.pow_left_inj hk.ne').mp
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos f.ha f.hc)
  rw [mul_pow,mul_pow,← mul_assoc,e]
  ring

def Lifted (k : ℕ) (B : ℝ) (F v : O f) : Prop :=
  ∃ α, Signed f k B α ∧ Lift k F v α

lemma Lifted.ne_zero (h : Lifted k B F v) (hk : 0 < k)
    (hF : F ≠ 0) : v ≠ 0 := by
  obtain ⟨α,hα,h⟩ := h
  intro e
  apply embed_ne hα.ne_zero
  rw [← h.rational hF,e,map_zero,zero_div,zero_pow hk.ne',mul_zero]

def lifts (k : ℕ) (B : ℝ) (F : O f) : Finset (O f) :=
  (box f (denom f F ^ 2 * ⌊B⌋₊)).filter (Lifted k B F)

lemma mem_lifts (hk : 0 < k) (hF : Admissible k F A) :
    v ∈ lifts k B F ↔ Lifted k B F v := by
  refine mem_filter.trans (and_iff_right_of_imp ?_)
  rintro ⟨_,⟨x,y,z,hp,hB,rfl⟩,h⟩
  apply in_box
  refine (Nat.le_mul_of_pos_left _ hF.pos).trans ?_
  rw [h.norm hk hF hp]
  exact Nat.mul_le_mul_left _
    ((Nat.le_self_pow hk.ne' _).trans ((Nat.le_mul_of_pos_left _ f.hc).trans
      (Nat.le_floor hB)))

def points (k : ℕ) (B : ℝ) (F : O f) : Finset (O f) :=
  (signed f k B).filter (Represents k F)

lemma mem_points : α ∈ points k B F ↔ Signed f k B α ∧ Represents k F α := by
  simp [points]

theorem signed_sum (f : Form) (hk : 0 < k) (B : ℝ) :
    #(signed f k B) = ∑ p ∈ reps f k, #(points k B p.1) := by
  let g : O f × ℕ → Finset (O f) := fun p => points k B p.1
  have he : signed f k B = (reps f k).biUnion g := by
    ext x
    rw [mem_signed,mem_biUnion]
    refine ⟨fun h => ?_,fun ⟨_,_,hx⟩ => (mem_points.mp hx).1⟩
    obtain ⟨p,hp,ha⟩ := (unique_rep hk h).exists
    exact ⟨p,hp,mem_points.mpr ⟨h,ha⟩⟩
  rw [he]
  apply card_biUnion (t := g)
  intro p hp q hq hne
  refine disjoint_left.mpr ?_
  intro u hu hv
  obtain ⟨hs,ha⟩ := mem_points.mp hu
  exact hne ((unique_rep hk hs).unique ⟨hp,ha⟩ ⟨hq,(mem_points.mp hv).2⟩)

end DihedralPoints
