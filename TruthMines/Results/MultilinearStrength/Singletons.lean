module

public import TruthMines.Results.MultilinearStrength.Coordinates

/-! A coordinate tensor supported on a singleton cut gives an atom. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open LinearMap Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I]

def oneForm (a : Idx I → K) : Space I K →ₗ[K] K :=
  ∑ i, a i • ((proj i).comp coord.toLinearMap)

theorem one_eval (a : Idx I → K) (x : Space I K) : oneForm a x = ∑ i, a i * coord x i := by
  simp [oneForm,LinearMap.sum_apply]

theorem atom_x (T : Array4 I K) (a : Idx I → K) (b : Idx I → Idx I → Idx I → K)
    (h : ∀ i j k l, T ![i,j,k] l = a i * b j k l) : Atom (value T) := by
  refine .x (oneForm a) (fun x y z w hx => ?_)
  have he : value T x y z w = oneForm a x *
      ∑ j, ∑ k, ∑ l, coord y j * coord z k * coord w l * b j k l := by
    rw [one_eval,sum_mul]
    simp only [value,h,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    ring
  rw [he,hx,zero_mul]

theorem atom_y (T : Array4 I K) (a : Idx I → K) (b : Idx I → Idx I → Idx I → K)
    (h : ∀ i j k l, T ![i,j,k] l = a j * b i k l) : Atom (value T) := by
  refine .y (oneForm a) (fun x y z w hy => ?_)
  refine sum_eq_zero fun i _ => ?_
  rw [← zero_mul (∑ k, ∑ l, coord x i * coord z k * coord w l * b i k l),
    ← hy,one_eval,sum_mul]
  simp only [h,mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem atom_z (T : Array4 I K) (a : Idx I → K) (b : Idx I → Idx I → Idx I → K)
    (h : ∀ i j k l, T ![i,j,k] l = a k * b i j l) : Atom (value T) := by
  refine .z (oneForm a) (fun x y z w hz => ?_)
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [← zero_mul (∑ l, coord x i * coord y j * coord w l * b i j l),
    ← hz,one_eval,sum_mul]
  simp only [h,mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem atom_w (T : Array4 I K) (a : Idx I → K) (b : Idx I → Idx I → Idx I → K)
    (h : ∀ i j k l, T ![i,j,k] l = b i j k * a l) : Atom (value T) := by
  refine .w (oneForm a) (fun x y z w hw => ?_)
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  rw [← zero_mul (coord x i * coord y j * coord z k * b i j k),← hw,one_eval,sum_mul]
  exact sum_congr rfl fun l _ => by rw [h]; ring

end
end TruthMines.Results.MultilinearStrength
