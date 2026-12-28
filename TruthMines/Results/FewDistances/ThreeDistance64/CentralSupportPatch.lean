module

public import TruthMines.Results.FewDistances.ThreeDistance64.SourceAngularPatch
public import TruthMines.Results.FewDistances.ThreeDistance64.CommonPositiveDirection

/-! # The large-radius exterior has a common positive projected direction -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A form killing the axis is determined by its evaluations on the
two base side directions. -/
theorem AxialChart.eval_of_killing_axis {P : Fin 3 → E} {U D : E}
    (C : AxialChart P U D) (f : StrongDual ℝ E) (hf : f (U-D)=0) (x : E) :
    f x=C.horizontal 0 x*f (P 0-P 2)+C.horizontal 1 x*f (P 1-P 2) := by
  have hh := congrArg (fun z : E => f z) (C.reconstruct x)
  simp only [map_add,map_smul,smul_eq_mul,hf,mul_zero,zero_add,Fin.sum_univ_three] at hh
  have hsum := C.horizontal_sum x
  rw [Fin.sum_univ_three] at hsum
  have hx := congrArg (fun s : ℝ => s*f (P 2)) hsum
  rw [map_sub,map_sub]
  linarith only [hh,hx]

/-- Positive support on a common base-plane direction puts all targets
on a single projected chain in the large-radius application. -/
theorem ExteriorPatch.exists_common_central_support_direction
    {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E} {R r : ℝ}
    (F : ExteriorPatch P U D S T R) (C : AxialChart P U D)
    (hR : 3*(r/2)<R) (hr : 0≤r) (hUD : ‖U-D‖=r) (hn : T.Nonempty) :
    ∃ (g : E → StrongDual ℝ E) (W : E), C.height W=0 ∧
      ∀ x∈T, ‖g x‖≤1 ∧ g x (U-D)=0 ∧ (∀ y∈S,g x y≤g x x) ∧
        R-r/2≤g x (x-(1/2 : ℝ) • (U+D)) ∧ 0<g x W := by
  classical
  let m := (1/2 : ℝ) • (U+D)
  have hOne (x : E) (hx : x∈T) : ∃ g : StrongDual ℝ E, ‖g‖≤1 ∧ g (U-D)=0 ∧
      (∀ y∈S,g y≤g x) ∧ R-r/2≤g (x-m) := by
    simpa only [m,hUD] using exists_two_anchor_support (x := x)
      F.upper_mem F.lower_mem F.diameter (F.upper_dist x hx) (F.lower_dist x hx)
  let g (x : E) : StrongDual ℝ E := if hx : x∈T then Classical.choose (hOne x hx) else 0
  have hg (x : E) (hx : x∈T) : ‖g x‖≤1 ∧ g x (U-D)=0 ∧
      (∀ y∈S,g x y≤g x x) ∧ R-r/2≤g x (x-m) := by
    simpa only [g,dite_eq_left hx] using Classical.choose_spec (hOne x hx)
  have hBelow (x : E) (hx : x∈T) (y : E) (hy : y∈T) : -(r/2)≤g x (y-m) := by
    have H := (dual_eval_le (g x) (hg x hx).1 (x-y)).trans
      (F.diameter x (F.target_mem x hx) y (F.target_mem y hy))
    rw [show y-m=(x-m)-(x-y) by abel,map_sub]
    linarith only [H,(hg x hx).2.2.2]
  let a (x : E) := g x (P 0-P 2)
  let b (x : E) := g x (P 1-P 2)
  have hThree (i : E) (hi : i∈T) (j : E) (hj : j∈T) (k : E) (hk : k∈T)
      (u v w : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (hw' : 0<u+v+w) :
      u*a i+v*a j+w*a k≠0 ∨ u*b i+v*b j+w*b k≠0 := by
    by_contra! H
    let Y : Fin 3 → E := ![i,j,k]
    let weight : Fin 3 → ℝ := ![u,v,w]
    have hy (l : Fin 3) : Y l∈T := by fin_cases l <;> assumption
    have hweight (l : Fin 3) : 0≤weight l := by fin_cases l <;> assumption
    have hweight' : 0<∑ l,weight l := by rw [Fin.sum_univ_three]; exact hw'
    let G (l n : Fin 3) := g (Y l) (Y n-m)
    have hDiag (l : Fin 3) : R-r/2≤G l l := (hg _ (hy l)).2.2.2
    have hOff (l n : Fin 3) : -(r/2)≤G l n := hBelow _ (hy l) _ (hy n)
    obtain ⟨n,hn⟩ := exists_positive_column_of_three_supports G weight hR (by positivity)
      hweight hweight' hDiag hOff
    let X := Y n-m
    rw [Fin.sum_univ_three] at hn
    change 0<u*g i X+v*g j X+w*g k X at hn
    have hZero : u*g i X+v*g j X+w*g k X=0 := by
      rw [C.eval_of_killing_axis (g i) (hg i hi).2.1,
        C.eval_of_killing_axis (g j) (hg j hj).2.1,C.eval_of_killing_axis (g k) (hg k hk).2.1]
      change u*(C.horizontal 0 X*a i+C.horizontal 1 X*b i) +
        v*(C.horizontal 0 X*a j+C.horizontal 1 X*b j) +
        w*(C.horizontal 0 X*a k+C.horizontal 1 X*b k)=0
      calc
        _ = C.horizontal 0 X*(u*a i+v*a j+w*a k)+
            C.horizontal 1 X*(u*b i+v*b j+w*b k) := by ring
        _ = _ := by rw [H.1,H.2,mul_zero,mul_zero,add_zero]
    rw [hZero] at hn
    exact (lt_irrefl _ hn)
  obtain ⟨y,hy⟩ := hn
  obtain ⟨u,v,hW⟩ := exists_positive_pair_of_no_three_cancelled T y hy a b hThree
  let W := u • (P 0-P 2)+v • (P 1-P 2)
  refine ⟨g,W,?_,?_⟩
  · simp only [W,map_add,map_smul,C.height_base,smul_zero,add_zero]
  · intro x hx
    refine ⟨(hg x hx).1,(hg x hx).2.1,(hg x hx).2.2.1,(hg x hx).2.2.2,?_⟩
    simpa only [W,map_add,map_smul,smul_eq_mul,a,b] using hW x hx

end TruthMines.FewDistances.ThreeDistance64
