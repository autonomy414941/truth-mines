module

public import TruthMines.Results.AffineTriples.Allowance

/-! # Affine changes of variables and a decreasing diameter -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

def liftSet (X : ISet) (k r : ℤ) := X.image fun x => k*x+r

def lowerSet (X : ISet) (k r : ℤ) := (slice X k r).image fun x => x/k

theorem mem_lift {X : ISet} {k r x : ℤ} :
    x ∈ liftSet X k r ↔ ∃ z ∈ X, k*z+r = x := mem_image

theorem lift_lower (X : ISet) (k r : ℤ) :
    liftSet (lowerSet X k r) k r = slice X k r := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_lift.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have eq := Int.emod_add_mul_ediv u k
    rw [(mem_slice.mp hu).2, add_comm] at eq
    rwa [eq]
  · intro hx
    refine mem_lift.mpr ⟨x/k,mem_image_of_mem _ hx,?_⟩
    rw [add_comm, ← (mem_slice.mp hx).2]
    exact Int.emod_add_mul_ediv x k

theorem card_lift (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) :
    (liftSet X k r).card = X.card := by
  apply card_image_of_injective
  exact fun _ _ h => mul_left_cancel₀ hk (add_right_cancel h)

theorem wt_lift (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) :
    wt (liftSet X k r) = wt X := by rw [wt,card_lift X hk]; rfl

theorem wt_lower (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) :
    wt (lowerSet X k r) = wt (slice X k r) := by
  rw [← wt_lift (lowerSet X k r) hk r,lift_lower]

theorem hits_lift (X Y Z : ISet) {k i j l d e : ℤ} (hk : k ≠ 0)
    (h : k*e + 2*i+l = 3*j+d) :
    hits (liftSet X k i) (liftSet Y k j) (liftSet Z k l) d = hits X Y Z e := by
  unfold hits
  apply congrArg (Nat.cast : ℕ → ℝ)
  symm
  refine card_nbij' (fun (x,y,z) => (k*x+i,k*y+j,k*z+l))
    (fun (x,y,z) => ((x-i)/k,(y-j)/k,(z-l)/k)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨a,b,c,hp⟩ := mem_triples.mp hp
    exact mem_triples.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ b,mem_image_of_mem _ c,
      by linear_combination k*hp+h⟩
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨a,b,c,hp⟩ := mem_triples.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_lift.mp a
    obtain ⟨v,hv,rfl⟩ := mem_lift.mp b
    obtain ⟨w,hw,rfl⟩ := mem_lift.mp c
    simp only [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hk,mem_coe,mem_triples]
    refine ⟨hu,hv,hw,mul_left_cancel₀ hk ?_⟩
    linear_combination hp-h
  · rintro ⟨x,y,z⟩ _
    simp only [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hk]
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨a,b,c,_⟩ := mem_triples.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_lift.mp a
    obtain ⟨v,hv,rfl⟩ := mem_lift.mp b
    obtain ⟨w,hw,rfl⟩ := mem_lift.mp c
    simp only [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hk]

theorem defect_lift (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) :
    defect (liftSet X k r) = defect X := by
  rw [defect,wt_lift X hk,hits_lift X X X hk (e := 0) (by ring)]
  rfl

theorem goodD_lift (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) (h : GoodD X) :
    GoodD (liftSet X k r) := by
  unfold GoodD
  rw [defect_lift X hk,wt_lift X hk,← card_pos,card_lift X hk,card_pos]
  exact h

theorem extra_lift (X Y : ISet) {k i j d e : ℤ} (hk : k ≠ 0)
    (h : k*e + 2*i+i = 3*j+d) :
    extra (liftSet X k i) (liftSet Y k j) d = extra X Y e := by
  rw [extra, hits_lift X Y X hk h,wt_lift X hk,wt_lift Y hk,defect_lift X hk]
  rfl

theorem goodE_lift (X Y : ISet) {k i j d e : ℤ} (hk : k ≠ 0)
    (h : k*e + 2*i+i = 3*j+d) (g : GoodE X Y e) :
    GoodE (liftSet X k i) (liftSet Y k j) d := by
  rw [GoodE, extra_lift X Y hk h, wt_lift X hk,wt_lift Y hk]
  exact g

/-- A natural-valued diameter, including on the empty set. -/
def diam (X : ISet) := (X ×ˢ X).sup fun p => (p.1-p.2).natAbs

theorem diam_lift (X : ISet) {k : ℤ} (hk : 2 ≤ k) (r : ℤ) (hX : 1 < X.card) :
    diam X < diam (liftSet X k r) := by
  have hn := card_pos.mp (by omega : 0 < X.card)
  have ht : 0 < diam X := by
    obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp hX
    exact lt_of_lt_of_le (Int.natAbs_pos.mpr (sub_ne_zero.mpr he))
      (le_sup (b := (x,y)) (s := X ×ˢ X) (f := fun p => (p.1-p.2).natAbs) (mem_product.mpr ⟨hx,hy⟩))
  obtain ⟨⟨x,y⟩,hp,he⟩ := exists_mem_eq_sup (X ×ˢ X) (hn.product hn)
    (fun p => (p.1-p.2).natAbs)
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have sub : (k*x+r-(k*y+r)).natAbs ≤ diam (liftSet X k r) :=
    le_sup (b := (k*x+r,k*y+r)) (s := (liftSet X k r) ×ˢ (liftSet X k r)) (f := fun p => (p.1-p.2).natAbs)
      (mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩)
  change diam X = (x-y).natAbs at he
  rw [show k*x+r-(k*y+r) = k*(x-y) by ring,Int.natAbs_mul,← he] at sub
  exact lt_of_lt_of_le (by nlinarith only [ht,show 2 ≤ k.natAbs by omega]) sub

end TruthMines.Results.AffineTriples
