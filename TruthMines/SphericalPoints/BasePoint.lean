import TruthMines.SphericalPoints.Orders

/-!
# The binary forms have no common projective zero
-/

noncomputable section

open Polynomial Finset

namespace SphericalPoints

variable {K : Type*} [Field K] [CharZero K]
variable {s : Signature} {A : Slot → K} {F : Slot → K[X]}

open Vanishing

namespace Identities

private theorem at_zero (h : Identities s A F) (ha : ∀ i, A i ≠ 0) (hf : ∀ i, F i ≠ 0) :
    ¬∀ i, eval 0 (F i) = 0 := by
  intro hz
  choose b g hb hle he hg using fun i => factor (hf i) (hz i)
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset Slot) (fun j => b j * s.p j)
    ⟨.a,mem_univ _⟩
  let R : K[X] := (s.n i.next : K[X])*s.n i.prev*C (A i)*g i^(s.p i-1)
  have hr : eval 0 R ≠ 0 := by
    simp only [R, eval_mul, eval_natCast, eval_C, eval_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (s.npos _).ne')
      (Nat.cast_ne_zero.mpr (s.npos _).ne')) (ha i)) (pow_ne_zero _ (hg i))
  have hj : X^(b i.next+b i.prev)*J (s.n i.next) (s.n i.prev) (b i.next) (b i.prev)
      (g i.next) (g i.prev) = X^(1+b i*(s.p i-1))*R := by
    rw [← jac_order, ← he, ← he, h.jacobi, he i, mul_pow, pow_add, pow_one, pow_mul]
    unfold R
    ring
  have hh (hn : b i < s.n i) :
      2 + b i.next*(s.p i.next-2) + b i.prev*(s.p i.prev-2) ≤ 2*b i := by
    let P : K[X] := (s.n i : K[X])^2*(s.n i-1 : K[X])*C (A i.next)*C (A i.prev)*
      g i.next^(s.p i.next-2)*g i.prev^(s.p i.prev-2)
    have hw : X^(2+b i.next*(s.p i.next-2)+b i.prev*(s.p i.prev-2))*P =
        X^(2*b i)*H (s.n i) (b i) (g i) := by
      rw [← hes_order, ← he, h.hessian, he i.next, he i.prev, pow_add, pow_add, pow_mul,
        pow_mul, mul_pow _ _ (s.p i.next-2), mul_pow _ _ (s.p i.prev-2)]
      unfold P
      ring
    apply order_le hw
    rw [eval_H]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (hb _).ne')
      (sub_ne_zero.mpr (by exact_mod_cast hn.ne))) (pow_ne_zero _ (hg _))
  obtain ⟨h₁,h₂⟩ := forced s b i (fun j => (hle j).trans (h.degree j))
    (fun j => hi j (mem_univ j)) (order_le hj hr) hh
  rw [h₁] at hj
  have hk := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hj
  apply hr
  rw [← hk, eval_J, ← Nat.cast_mul, ← Nat.cast_mul, h₂, sub_self, zero_mul, zero_mul]

theorem no_base [Infinite K] (h : Identities s A F) (ha : ∀ i, A i ≠ 0)
    (hf : ∀ i, F i ≠ 0) {u v : K × K} (hu : det u v = 1) :
    ¬∀ i, hom (s.n i) (F i) u = 0 := by
  intro hz
  apply (h.reframe hu).at_zero ha _ (fun i => (slice_zero _ _ _ _).trans (hz i))
  intro i hi
  let x := (v.2,-u.2)
  let y := (-v.1,u.1)
  have hx : act u v x = (1,0) := by
    ext <;> simp only [act,x]
    · rw [← hu]; unfold det; ring
    · ring
  have hy : act u v y = (0,1) := by
    ext <;> simp only [act,y]
    · ring
    · rw [← hu]; unfold det; ring
  have hh := congrFun (change_act s F u v x y) i
  rw [hx,hy,h.change_base] at hh
  apply hf i
  rw [← hh, change, hi]
  simp [slice]

end Identities

end SphericalPoints
