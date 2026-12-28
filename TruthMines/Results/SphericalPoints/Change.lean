module

public import TruthMines.Results.SphericalPoints.Covariant

/-!
# Invariance of the chart equations under change of oriented basis
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

namespace Signature

variable (s : Signature)

lemma jac_degree (i : Slot) : s.n i.next + s.n i.prev = 2 + s.n i*(s.p i-1) := by
  rw [Nat.mul_sub, s.product, Nat.mul_one]
  have := s.balance i
  have hm : s.n i ≤ s.m := by
    exact (Nat.le_mul_of_pos_right _ (s.ppos i)).trans_eq (s.product i)
  omega

lemma hes_degree (i : Slot) : 2*s.n i =
    4 + s.n i.next*(s.p i.next-2) + s.n i.prev*(s.p i.prev-2) := by
  rw [Nat.mul_sub, Nat.mul_sub, s.product, s.product]
  have hm (j : Slot) : s.n j * 2 ≤ s.m :=
    (Nat.mul_le_mul_left _ (s.hp j)).trans_eq (s.product j)
  have := s.balance i
  have h₁ := hm i.next
  have h₂ := hm i.prev
  omega

end Signature

variable {K : Type*} [Field K] [Infinite K]
variable {s : Signature} {A : Slot → K} {F : Slot → K[X]}

def change (s : Signature) (F : Slot → K[X]) (u v : K × K) (i : Slot) :=
  slice (s.n i) (F i) u v

lemma change_act (s : Signature) (F : Slot → K[X]) (u v x y : K × K) :
    change s (change s F u v) x y = change s F (act u v x) (act u v y) :=
  funext fun _ => slice_act ..

lemma Identities.change_base (h : Identities s A F) :
    change s F (1,0) (0,1) = F := funext fun i => slice_base (h.degree i)

theorem Identities.reframe (h : Identities s A F) {u v : K × K} (hu : det u v = 1) :
    Identities s A (change s F u v) := by
  refine ⟨fun i => slice_degree .., ?_, ?_⟩
  · intro i
    apply eq_of_line (hu.trans_ne one_ne_zero)
    intro t ht
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    simp only [change, jac_transform hu (s.npos _) (s.npos _) (h.degree _) (h.degree _) t ht,
      h.jacobi, eval_mul, eval_C, eval_pow, eval_natCast, eval_transform t ht (h.degree _)]
    rw [s.jac_degree, pow_add, pow_mul, mul_pow]
    ring
  · intro i
    apply eq_of_line (hu.trans_ne one_ne_zero)
    intro t ht
    apply mul_left_cancel₀ (pow_ne_zero 4 ht)
    simp only [change, hes_transform hu (s.hn _) (h.degree _) t ht, h.hessian, eval_sub, eval_one,
      eval_mul, eval_C, eval_pow, eval_natCast, eval_transform t ht (h.degree _)]
    rw [s.hes_degree, pow_add, pow_add, pow_mul, pow_mul, mul_pow _ _ (s.p i.next-2),
      mul_pow _ _ (s.p i.prev-2)]
    ring

end SphericalPoints
