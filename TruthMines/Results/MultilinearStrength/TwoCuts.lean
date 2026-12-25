module

public import TruthMines.Results.MultilinearStrength.Singletons

/-! The three cuts with two inputs on either side give products of
bilinear forms after expansion in the chosen coordinates. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open LinearMap Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I]

def twoForm (a : Idx I → Idx I → K) : Bil I K :=
  LinearMap.mk₂ K (fun x y : Space I K => ∑ i, ∑ j, coord x i * coord y j * a i j)
    (by intros; simp [add_mul,sum_add_distrib])
    (by intros; simp [mul_sum,mul_assoc])
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp [mul_sum,mul_left_comm,mul_assoc])

theorem two_eval (a : Idx I → Idx I → K) (x y : Space I K) :
    twoForm a x y = ∑ i, ∑ j, coord x i * coord y j * a i j := rfl

theorem atom_xy (T : Array4 I K) (a b : Idx I → Idx I → K)
    (h : ∀ i j k l, T ![i,j,k] l = a i j * b k l) : Atom (value T) := by
  refine .xy (twoForm a) (twoForm b) (fun x y z w => ?_)
  rw [two_eval,two_eval]
  simp only [value,h,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => by ring

theorem atom_xz (T : Array4 I K) (a b : Idx I → Idx I → K)
    (h : ∀ i j k l, T ![i,j,k] l = a i k * b j l) : Atom (value T) := by
  refine .xz (twoForm a) (twoForm b) (fun x y z w => ?_)
  rw [two_eval,two_eval]
  simp only [value,h,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem atom_xw (T : Array4 I K) (a b : Idx I → Idx I → K)
    (h : ∀ i j k l, T ![i,j,k] l = a j k * b i l) : Atom (value T) := by
  refine .xw (twoForm b) (twoForm a) (fun x y z w => ?_)
  rw [two_eval,two_eval]
  simp only [value,h,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring

end
end TruthMines.Results.MultilinearStrength
