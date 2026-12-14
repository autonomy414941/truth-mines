import TruthMines.CubicSurfaces.Lift
import TruthMines.CubicSurfaces.Taylor
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! # Projection of a good reduction of a lifted curve -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

open scoped NNRat

variable {q : ℕ} [Fact q.Prime]

lemma field_zeros {P : MvPolynomial (Fin 2) (ZMod q)} (h : P ≠ 0) :
    #{a : Fin 2 → ZMod q | eval a P = 0} ≤ P.totalDegree * q := by
  have hp := (Fact.out : q.Prime).pos
  have hg := schwartz_zippel_totalDegree h univ
  rw [Fintype.piFinset_univ,card_univ,ZMod.card] at hg
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_two,← mul_assoc] at hg
  exact_mod_cast (le_of_mul_le_mul_right hg (show (0:ℚ≥0) < q by positivity))

lemma plane_mod {p : Curve} {v : Power → ℤ} {i : Fin 2}
    {s : Finset Point} (hs : ∀ x ∈ s, (x 3 : ZMod q) ≠ 0 ∧
      eval x (cone p.totalDegree p.support v) = 0 ∧
      (part (cone p.totalDegree p.support v) (ax i) x : ZMod q) ≠ 0) :
    #(s.image fun x => planeImage x (ZMod q)) ≤ p.totalDegree * q := by
  obtain rfl|⟨x,hx⟩ := s.eq_empty_or_nonempty
  · simp
  let H := cone p.totalDegree p.support v
  have h : H.IsHomogeneous p.totalDegree :=
    cone_homogeneous (fun _ hm => support_deg hm)
  let P := slice (0 : ZMod q) H
  have he (z : ZMod q) : slice z H = P := by simp [P,H,cone_slice]
  have hn : P ≠ 0 := by
    intro hz
    have hg : (part H (ax i) x : ZMod q) ≠ 0 := (hs x hx).2.2
    rw [derivative_value x H h (hs x hx).1,he,hz,map_zero,map_zero,mul_zero] at hg
    exact hg rfl
  have hd : P.totalDegree ≤ p.totalDegree := cone_degree (fun _ hm => support_deg hm) v _
  refine le_trans ?_ ((field_zeros hn).trans (Nat.mul_le_mul_right _ hd))
  refine card_le_card fun a ha => ?_
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  have hy' : eval y H = 0 := (hs y hy).2.1
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hg := slice_value y H (hs y hy).1
  rw [he,cast_scale h,hy',Int.cast_zero,mul_zero] at hg
  exact hg

end CubicSurfaces
