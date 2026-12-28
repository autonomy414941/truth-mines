module

public import TruthMines.Results.WilsonSlabOverlap.Heights
public import TruthMines.Results.WilsonSlabOverlap.Frames
public import TruthMines.Results.WilsonSlabOverlap.TwoPaths

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

variable {n : ℕ}

theorem reach_add (x : Site n) (a : Fin 4) (k l : ℕ) :
    reach (reach x a k) a l = reach x a (k+l) := by
  simp [reach,add_assoc]

theorem reach_comm (x : Site n) (a c : Fin 4) (k l : ℕ) :
    reach (reach x a k) c l = reach (reach x c l) a k := by
  induction l with
  | zero => simp
  | succ l ih => rw [reach_succ,ih,reach_succ,reach_shift]

def grid (o : Plane) (z : Site n) (s : Bool) (m i j : ℕ) :=
  reach (reach z (o.dir s) (i*m)) (o.dir (!s)) (j*m)

theorem grid_x (o : Plane) (z : Site n) (s : Bool) (m i j : ℕ) :
    grid o z s m (i+1) j = reach (grid o z s m i j) (o.dir s) m := by
  rw [grid,grid,reach_comm _ (o.dir (!s)) (o.dir s),reach_add,Nat.add_mul,one_mul]

theorem grid_y (o : Plane) (z : Site n) (s : Bool) (m i j : ℕ) :
    grid o z s m i (j+1) = reach (grid o z s m i j) (o.dir (!s)) m := by
  rw [grid,grid,reach_add,Nat.add_mul,one_mul]

theorem grid_diag (o : Plane) (z : Site n) (s : Bool) (m i : ℕ) :
    grid o z s m i i = grid o z true m i i := by
  cases s
  · exact reach_comm _ _ _ _ _
  · rfl

theorem grid_step (o : Plane) (z : Site n) (s : Bool) (m i j : ℕ) :
    grid o z s m (i+j) j = grid o (reach z (o.dir s) (i*m)) true m j j := by
  rw [← grid_diag _ _ s,grid,grid,reach_add,Nat.add_mul]

theorem grid_axis (o : Plane) (z : Site n) (s : Bool) (m i j : ℕ) :
    grid o z s m i j (o.dir s) = z (o.dir s) + ↑(i*m) ∧
    grid o z s m i j (o.dir (!s)) = z (o.dir (!s)) + ↑(j*m) := by
  simp only [grid,reach_other _ (o.dir_ne s).symm,reach_at,reach_other _ (o.dir_ne s),and_self]

theorem width_dir (o : Plane) (s : Bool) (x y : Site n) :
    width o x y = max (axisDist (x (o.dir s)) (y (o.dir s)))
      (axisDist (x (o.dir (!s))) (y (o.dir (!s)))) := by
  cases s
  · exact max_comm ..
  · rfl

theorem axis_nat (x : ZMod n) (k : ℕ) : axisDist x (x+k) ≤ k := by
  have h := axis_le (x:=x) (y:=x+k) (k:=-(k:ℤ)) (by simp)
  simpa using h

theorem mark_near (o : Plane) (z : Site n) (s : Bool) (m : ℕ) (p : Mark) :
    width o z (grid o z s m p.1 p.2) ≤ 96*m := by
  obtain ⟨h,h'⟩ := grid_axis o z s m p.1 p.2
  rw [width_dir _ s,h,h']
  exact max_le ((axis_nat _ _).trans (Nat.mul_le_mul_right _ (by omega)))
    ((axis_nat _ _).trans (Nat.mul_le_mul_right _ (by omega)))

variable [NeZero n]

theorem distant_axis (x : ZMod n) {m i j : ℕ} (hn : 112*m ≤ n)
    (hi : i ≤ 96) (hj : j ≤ 96) (h : i+16 ≤ j ∨ j+16 ≤ i) :
    16*m ≤ axisDist (n:=n) (x + (↑(i*m) : ZMod n)) (x + (↑(j*m) : ZMod n)) := by
  have hi' := Nat.mul_le_mul_right m hi
  have hj' := Nat.mul_le_mul_right m hj
  apply axis_lower (k:=↑(i*m)-(↑(j*m):ℤ))
  · simp
  · rcases h with h|h <;> have hh := Nat.mul_le_mul_right m h <;>
      rw [Nat.add_mul] at hh <;> omega
  · omega

theorem split_far (o : Plane) (z : Site n) (s : Bool) {m : ℕ} (hn : 112*m ≤ n)
    {p q : Mark} (ha : apart p q) :
    16*m ≤ width o (grid o z s m p.1 p.2) (grid o z s m q.1 q.2) := by
  obtain ⟨hp,hp'⟩ := grid_axis o z s m p.1 p.2
  obtain ⟨hq,hq'⟩ := grid_axis o z s m q.1 q.2
  rw [width_dir _ s,hp,hp',hq,hq']
  by_cases h : p.1.val + 16 ≤ q.1.val ∨ q.1.val + 16 ≤ p.1.val
  · exact le_max_of_le_left (distant_axis (n:=n) _ hn (by omega) (by omega) h)
  · unfold apart at ha
    exact le_max_of_le_right (distant_axis (n:=n) _ hn (by omega) (by omega) (by omega))

end TruthMines.Results.WilsonSlabOverlap
