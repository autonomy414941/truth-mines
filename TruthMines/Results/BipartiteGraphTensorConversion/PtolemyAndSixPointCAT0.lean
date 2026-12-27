module

public import TruthMines.Core.NumberTheory.Transcendence.Schanuel.CAT.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The known six-point Ptolemaic comparison used in the unrestricted
rate comparator. The proof uses two actual CAT(0) chords and Tomar's
minimum-weight matching argument (Theorem 3.1(2)). -/

public section

noncomputable section

namespace TruthMines.Results.BipartiteGraphTensorConversion

open TruthMines.Core.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval BigOperators

variable {X : Type*} [MetricSpace X] [Space X]

/-- Ptolemy's inequality follows from squared-distance chord comparison. -/
theorem ptolemy_cat (x y z w : X) :
    dist x z * dist y w ≤ dist x y * dist z w + dist x w * dist y z := by
  by_cases hxy : x = y
  · subst y; simp [dist_comm x w, mul_comm]
  by_cases hyz : y = z
  · subst z; simp [dist_comm x y]
  by_cases hzw : z = w
  · subst w; simp [dist_comm y z]
  by_cases hwx : w = x
  · subst w; simp [dist_comm y x, dist_comm z x, mul_comm]
  let a := dist x y
  let b := dist y z
  let c := dist z w
  let d := dist x w
  let e := dist x z
  let f := dist y w
  have ha : 0 < a := dist_pos.mpr hxy
  have hb : 0 < b := dist_pos.mpr hyz
  have hc : 0 < c := dist_pos.mpr hzw
  have hd : 0 < d := dist_pos.mpr (Ne.symm hwx)
  let P := a*d + b*c
  let Q := a*b + c*d
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let t : I := ⟨a*d/P, by positivity, (div_le_one hP).mpr (by dsimp [P]; linarith [mul_nonneg hb.le hc.le])⟩
  let s : I := ⟨a*b/Q, by positivity, (div_le_one hQ).mpr (by dsimp [Q]; linarith [mul_nonneg hc.le hd.le])⟩
  have h1 := cn y w s x
  have h2 := cn y w s z
  rw [dist_comm z y] at h2
  change dist x (chord y w s)^2 ≤ (1-(s:ℝ))*a^2 + (s:ℝ)*d^2 -
    (1-(s:ℝ))*(s:ℝ)*f^2 at h1
  change dist z (chord y w s)^2 ≤ (1-(s:ℝ))*b^2 + (s:ℝ)*c^2 -
    (1-(s:ℝ))*(s:ℝ)*f^2 at h2
  have h3 := cn x z t (chord y w s)
  rw [dist_comm (chord y w s) x, dist_comm (chord y w s) z] at h3
  change dist (chord y w s) (chord x z t)^2 ≤
    (1-(t:ℝ))*dist x (chord y w s)^2 + (t:ℝ)*dist z (chord y w s)^2 -
      (1-(t:ℝ))*(t:ℝ)*e^2 at h3
  have h := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr t.property.2)
  have h' := mul_le_mul_of_nonneg_left h2 t.property.1
  have hcn : (1-(t:ℝ))*(t:ℝ)*e^2 + (1-(s:ℝ))*(s:ℝ)*f^2 ≤
      (1-(t:ℝ))*(1-(s:ℝ))*a^2 + (t:ℝ)*(1-(s:ℝ))*b^2 +
        (t:ℝ)*(s:ℝ)*c^2 + (1-(t:ℝ))*(s:ℝ)*d^2 := by
    nlinarith only [h, h', h3, sq_nonneg (dist (chord y w s) (chord x z t))]
  let L := P^2*Q^2/(a*b*c*d)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hscaled := mul_le_mul_of_nonneg_left hcn hL
  have hleft : L*((1-(t:ℝ))*(t:ℝ)*e^2+(1-(s:ℝ))*(s:ℝ)*f^2) =
      Q^2*e^2 + P^2*f^2 := by
    dsimp only [L,t,s]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',hP.ne',hQ.ne']
    dsimp [P,Q]
    ring
  have hright : L*((1-(t:ℝ))*(1-(s:ℝ))*a^2+(t:ℝ)*(1-(s:ℝ))*b^2+
        (t:ℝ)*(s:ℝ)*c^2+(1-(t:ℝ))*(s:ℝ)*d^2) =
      2*P*Q*(a*c+b*d) := by
    dsimp only [L,t,s]
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',hP.ne',hQ.ne']
    dsimp [P,Q]
    ring
  rw [hleft, hright] at hscaled
  have hbound : (2*P*Q)*(e*f) ≤ (2*P*Q)*(a*c+b*d) :=
    by nlinarith only [hscaled,sq_nonneg (Q*e-P*f)]
  change e*f ≤ a*c+d*b
  rw [mul_comm d b]
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2*P*Q)).mp hbound

private theorem paired_distances (x y z w : X)
    (hm : dist x y + dist z w ≤ dist x w + dist z y) :
    dist x z + dist y w ≤ dist x w + dist z y + (dist x y + dist z w)/2 := by
  let a := dist x y
  let b := dist z y
  let c := dist z w
  let d := dist x w
  let u := dist x z
  let v := dist y w
  let A := a+c
  let B := b+d
  have hA : 0 ≤ A := add_nonneg dist_nonneg dist_nonneg
  have hB : 0 ≤ B := add_nonneg dist_nonneg dist_nonneg
  have hAB : A ≤ B := by simpa [A,B,a,b,c,d,add_comm d b] using hm
  have hu : u ≤ (A+B)/2 := by
    have h1 := dist_triangle x y z
    have h2 := dist_triangle x w z
    rw [dist_comm y z] at h1
    rw [dist_comm w z] at h2
    change u ≤ a+b at h1
    change u ≤ d+c at h2
    dsimp [A,B]
    linarith
  have hv : v ≤ (A+B)/2 := by
    have h1 := dist_triangle y x w
    have h2 := dist_triangle y z w
    rw [dist_comm y x] at h1
    rw [dist_comm y z] at h2
    change v ≤ a+d at h1
    change v ≤ b+c at h2
    dsimp [A,B]
    linarith
  have hp := ptolemy_cat x y z w
  rw [dist_comm y z] at hp
  change u*v ≤ a*c+d*b at hp
  have hp' : u*v ≤ (A^2+B^2)/4 := by
    dsimp [A,B]
    nlinarith only [hp,sq_nonneg (a-c),sq_nonneg (b-d)]
  have hnonneg := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have hterm := mul_nonneg hA (sub_nonneg.mpr hAB)
  change u+v ≤ d+b+A/2
  rw [add_comm d b]
  change u+v ≤ B+A/2
  rcases (add_nonneg hA hB).eq_or_lt with hz | hz
  · linarith
  · by_contra! hn
    have hh := mul_pos hz (sub_pos.mpr hn)
    nlinarith only [hnonneg, hterm, hp', hh]

private theorem six_point_matched (l r : Fin 3 → X)
    (hm : ∀ i j : Fin 3, i ≠ j → dist (l i) (r i)+dist (l j) (r j) ≤
      dist (l i) (r j)+dist (l j) (r i)) :
    (∑ i, ∑ j, dist (l i) (l j)) + (∑ i, ∑ j, dist (r i) (r j)) ≤
      2*(∑ i, ∑ j, dist (l i) (r j)) := by
  have h01 := paired_distances (l 0) (r 0) (l 1) (r 1) (hm 0 1 (by decide))
  have h02 := paired_distances (l 0) (r 0) (l 2) (r 2) (hm 0 2 (by decide))
  have h12 := paired_distances (l 1) (r 1) (l 2) (r 2) (hm 1 2 (by decide))
  simp only [Fin.sum_univ_three,dist_self]
  rw [dist_comm (l 1) (l 0),dist_comm (l 2) (l 0),dist_comm (l 2) (l 1),
    dist_comm (r 1) (r 0),dist_comm (r 2) (r 0),dist_comm (r 2) (r 1)]
  linarith only [h01,h02,h12]

/-- Tomar's inequality for two triples, written as ordered same-side sums. -/
theorem six_point_cat (l r : Fin 3 → X) :
    (∑ i, ∑ j, dist (l i) (l j)) + (∑ i, ∑ j, dist (r i) (r j)) ≤
      2*(∑ i, ∑ j, dist (l i) (r j)) := by
  classical
  let weight (perm : Equiv.Perm (Fin 3)) : ℝ := ∑ i, dist (l i) (r (perm i))
  obtain ⟨perm,-,hperm⟩ := Finset.exists_min_image Finset.univ weight Finset.univ_nonempty
  let r' := r ∘ perm
  have hm (i j : Fin 3) (hij : i ≠ j) :
      dist (l i) (r' i)+dist (l j) (r' j) ≤ dist (l i) (r' j)+dist (l j) (r' i) := by
    have h := hperm ((Equiv.swap i j).trans perm) (Finset.mem_univ _)
    fin_cases i <;> fin_cases j <;>
      simp_all [weight,r',Fin.sum_univ_three,Equiv.swap_apply_def] <;> linarith
  have h := six_point_matched l r' hm
  have hr : (∑ i, ∑ j, dist (r' i) (r' j)) = ∑ i, ∑ j, dist (r i) (r j) := by
    change (∑ i, ∑ j, dist (r (perm i)) (r (perm j))) = _
    calc
      _ = ∑ i, ∑ j, dist (r (perm i)) (r j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Equiv.sum_comp perm (fun j : Fin 3 => dist (r (perm i)) (r j))
      _ = _ := Equiv.sum_comp perm (fun i : Fin 3 => ∑ j, dist (r i) (r j))
  have he : (∑ i, ∑ j, dist (l i) (r' j)) = ∑ i, ∑ j, dist (l i) (r j) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp perm (fun j : Fin 3 => dist (l i) (r j))
  rwa [hr,he] at h

end TruthMines.Results.BipartiteGraphTensorConversion
