module

public import TruthMines.Results.BorderStrength.Images
public import TruthMines.Results.BorderStrength.Polar

/-! No terms of bidegree (1,3) occur in the quartic. Consequently
translating the first argument of the mixed expression along the auxiliary
variables has no effect when the second argument is purely auxiliary. -/

@[expose] public section

open Finset TruthMines.Core.Algebra.PolynomialStrength

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {I J A B K V : Type} [Fintype I] [Fintype J] [Fintype B] [Field K]
  [AddCommGroup V] [Module K V]

theorem two_values (w : I → J → K) (x : I → K) (u y : J → K) :
    four w x x (u+y) (u+y) + four w x x (u-y) (u-y) =
      2 * four w x x u u + 2 * four w x x y y := by
  simp only [four,Pi.add_apply,Pi.sub_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem translate [CharZero K] (w : I → J → K)
    (F : Map₂ K V B) (hs : ∀ x y, F x y = F y x)
    (l : (I → K) →ₗ[K] V) (r : (J → K) →ₗ[K] V)
    (L : (I → K) →ₗ[K] (A → K)) (R : (J → K) →ₗ[K] (A → K))
    (h : ∀ x, L x = 0 → ∀ y, R y = 0 → norm F (l x + r y) = 2 * four w x x y y)
    (x) (hx : L x = 0) (u) (hu : R u = 0) (y) (hy : R y = 0) :
    mixed F (l x + r u) (r y) = four w x x y y := by
  have he := even F hs (l x + r u) (r y)
  have hz : norm F (r y) = 0 := by simpa [four] using h _ (map_zero L) _ hy
  rw [add_assoc,add_sub_assoc,← map_add,← map_sub,h _ hx _ (by rw [map_add,hu,hy,zero_add]),
    h _ hx _ (by rw [map_sub,hu,hy,sub_zero]),h _ hx _ hu,hz,← mul_add,two_values] at he
  apply mul_left_cancel₀ (show (4 : K) ≠ 0 by norm_num)
  apply add_left_cancel (a := 2 * (2 * four w x x u u) + 2 * 0)
  rw [← he]
  ring

theorem first_orthogonal [CharZero K] (w : I → J → K)
    (F : Map₂ K V B) (hs : ∀ x y, F x y = F y x)
    (l : (I → K) →ₗ[K] V) (r : (J → K) →ₗ[K] V)
    (L : (I → K) →ₗ[K] (A → K)) (R : (J → K) →ₗ[K] (A → K))
    (h : ∀ x, L x = 0 → ∀ y, R y = 0 → norm F (l x + r y) = 2 * four w x x y y)
    (a) (ha : L a = 0) (x) (hx : R x = 0) (u) (hu : R u = 0) (y) (hy : R y = 0)
    (h₁ : F (l a) (r u) = 0) (h₂ : F (l a) (r y) = 0) :
    pair B K (F (l a) (r x)) (F (r u) (r y)) = 0 := by
  have H := translate w F hs l r L R h
  have he (v) (hv : R v = 0) :
      mixed F (l a + r x) (r v) - mixed F (l a) (r v) - mixed F (r x) (r v) = 0 := by
    have ha' := H _ ha _ (map_zero R) _ hv
    have hx' := H _ (map_zero L) _ hx _ hv
    simp only [map_zero,add_zero] at ha'
    simp [four] at hx'
    rw [H _ ha _ hx _ hv,ha',hx',sub_self,sub_zero]
  apply mul_left_cancel₀ (show (4 : K) ≠ 0 by norm_num)
  rw [← cross_mixed F hs _ _ _ _ h₁ h₂,cross,← map_add,
    he _ (by rw [map_add,hu,hy,zero_add]),he u hu,he y hy]
  simp

end
end TruthMines.Results.BorderStrength
