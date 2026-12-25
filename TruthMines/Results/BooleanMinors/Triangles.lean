module

public import TruthMines.Results.BooleanMinors.Walk

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
variable {G : Type} [Group G] {k : ℕ}

namespace Alphabet
variable (E : Alphabet G)

def count (i : Fin k) (x : Input k) := E.scale k * ∑ j, delta i j x

theorem pulse (i : Fin k) : Walk E i i (fun x => E.b ^ E.count i x) :=
  Walk.weight (fun _ => E.b) (E.scale k) (delta i) (fun j => .tap i j)

private theorem triangle_bits (a b c : Bit) :
    iv (a+b) - iv (b+c) + iv (c+a) = 2 * iv (a+b) * iv (a+c) := by
  revert a b c; decide

theorem triangle (g : G) (hg : ∀ i j : Fin k, Walk E i j (edge g i j)) (i l : Fin k) :
    Walk E i i (fun x => g ^ (2 * E.count i x * delta i l x)) := by
  let w := fun j x => 2 * delta i j x * delta i l x
  have hw (j) : Walk E i i (fun x => g ^ w j x) := by
    apply (((hg i j).join (hg l j).inv).join (hg l i)).same
    intro x
    simp only [Pi.mul_apply,Pi.inv_apply,edge]
    rw [delta_comm l j, ← zpow_sub, ← zpow_add]
    exact congrArg (fun z : ℤ => g^z) (triangle_bits _ _ _)
  apply (Walk.weight (fun _ => g) (E.scale k) w hw).same
  intro x
  unfold w count
  rw [← Finset.sum_mul,← Finset.mul_sum]
  congr 1; ring

def charge (i l : Fin k) (x : Input k) := (2 * E.count i x - 1) * delta i l x

theorem outbound (i l : Fin k) :
    Walk E i l (fun x => E.a ^ E.charge i l x) := by
  apply ((E.triangle E.a (.move) i l).join (Walk.move l i).inv).same
  intro x
  simp only [Pi.mul_apply, Pi.inv_apply, edge]
  rw [delta_comm l i, ← zpow_sub, charge,sub_mul,one_mul]

theorem inbound (i l : Fin k) :
    Walk E l i (fun x => E.c ^ E.charge i l x) := by
  apply ((Walk.cMove i l).inv.join (E.triangle E.c Walk.cMove i l)).same
  intro x
  simp only [Pi.mul_apply, Pi.inv_apply, edge]
  rw [← zpow_neg, ← zpow_add, charge,sub_mul,one_mul,sub_eq_neg_add]

theorem same_count (i l : Fin k) (x : Input k) (h : x i + x l = 0) :
    E.count l x = E.count i x := by
  have : x i = x l := by
    have := xorSwitch (x i) (x l)
    rw [h,zero_add] at this
    exact this.symm
  simp [count,delta,this]

theorem complement (i l : Fin k) (x : Input k) (h : x i + x l = 1) :
    E.count l x = E.scale k * k - E.count i x := by
  have he (j) : delta i j x + delta l j x = 1 := by
    have hc (a b c : Bit) : a+b = 1 → iv (a+c) + iv (b+c) = 1 := by
      revert a b c; decide
    exact hc _ _ _ h
  have hh : E.count i x + E.count l x = E.scale k * k := by
    unfold count
    rw [← mul_add,← Finset.sum_add_distrib]
    simp [he]
  omega

end Alphabet

end TruthMines.Results.BooleanMinors
