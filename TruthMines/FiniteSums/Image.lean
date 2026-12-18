module

public import TruthMines.FiniteSums.Law

/-!
# Pushing finite laws forward and combining independent observations
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

def fiber (s : Finset A) (w : A → ℝ) (f : A → B) (y : B) :=
  ∑ x ∈ s, if f x = y then w x else 0

def image (s : Finset A) (w : A → ℝ) (hp : ∀ x ∈ s, 0 < w x)
    (ht : ∑ x ∈ s, w x = 1) (f : A → B) : Law B where
  s := s.image f
  p := fiber s w f
  nn _ := sum_nonneg fun x hx ↦ ite_nonneg (hp x hx).le le_rfl
  mem y := by
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact sum_pos' (fun i hi ↦ ite_nonneg (hp i hi).le le_rfl)
        ⟨x,hx,by simpa using hp x hx⟩
    · intro hy
      by_contra h
      exact hy.ne' (sum_eq_zero fun x hx ↦ ite_eq_right (by
        intro he; exact h (mem_image.mpr ⟨x,hx,he⟩)))
  total := by
    unfold fiber
    rw [sum_comm]
    refine Eq.trans ?_ ht
    exact sum_congr rfl fun x hx ↦ by simp [mem_image_of_mem f hx]

theorem E_image {s : Finset A} {w : A → ℝ} {hp ht} (f : A → B) (g : B → ℝ) :
    (image s w hp ht f).E g = ∑ x ∈ s, w x * g (f x) := by
  simp only [E, image, fiber, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x hx ↦ by simp [ite_mul, mem_image_of_mem f hx]

def combine (p : Law A) (q : Law B) (f : A → B → C) : Law C :=
  image (p.s ×ˢ q.s) (fun u ↦ p.p u.1 * q.p u.2)
    (fun _ hu ↦ mul_pos (p.pos (mem_product.mp hu).1) (q.pos (mem_product.mp hu).2))
    (by rw [sum_product]; simp only [← mul_sum, q.total, mul_one, p.total])
    (fun u ↦ f u.1 u.2)

theorem E_combine (p : Law A) (q : Law B) (f : A → B → C) (g : C → ℝ) :
    (combine p q f).E g = p.E (fun x ↦ q.E (fun y ↦ g (f x y))) := by
  rw [combine, E_image, sum_product]
  simp only [E, mul_sum, mul_assoc]

def plus (p q : Law G) := combine p q (· + ·)

theorem E_plus (p q : Law G) (f : G → ℝ) :
    (p.plus q).E f = p.E (fun x ↦ q.E (fun y ↦ f (x+y))) :=
  E_combine ..

theorem comm (p q : Law G) : p.plus q = q.plus p := by
  ext g
  rw [E_plus, E_plus, commute]
  simp only [add_comm]

theorem assoc (p q r : Law G) : (p.plus q).plus r = p.plus (q.plus r) := by
  ext g
  simp only [E_plus, add_assoc]

theorem plus_p (p q : Law G) (t : G) : (p.plus q).p t = p.E (fun x ↦ q.p (t-x)) := by
  rw [← mul_one ((p.plus q).p t), ← test, E_plus]
  apply p.congr
  intro x _
  simp only [add_comm x, ← eq_sub_iff_add_eq, test, mul_one]

theorem mem_plus (p q : Law G) {x y : G} (hx : x ∈ p.s) (hy : y ∈ q.s) :
    x+y ∈ (p.plus q).s := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

end Law

end TruthMines.FiniteSums
