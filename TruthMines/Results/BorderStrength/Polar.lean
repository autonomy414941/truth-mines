module

public import TruthMines.Core.Algebra.PolynomialStrength
public import Mathlib.Tactic.Ring

/-!
Polarize a quartic expressed as the norm of a quadratic map.
The mixed terms disappear when the first argument pairs to zero with
both arguments from the second group.
-/

@[expose] public section

open Module TruthMines.Core.Algebra.PolynomialStrength

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {B K V : Type} [Fintype B] [Field K] [AddCommGroup V] [Module K V]

abbrev Map₂ (K V B : Type) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] Hyper B K

def norm (F : Map₂ K V B) (x : V) := pair B K (F x x) (F x x)

def mixed (F : Map₂ K V B) (x y : V) :=
  pair B K (F x x) (F y y) + 2 * pair B K (F x y) (F x y)

theorem even (F : Map₂ K V B) (hs : ∀ x y, F x y = F y x) (x y : V) :
    norm F (x+y) + norm F (x-y) =
      2 * norm F x + 2 * norm F y + 4 * mixed F x y := by
  simp only [norm,mixed,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
    hs y x,pair_symm (F y y) (F x x)]
  ring

def cross {X Y : Type} [Add X] [Add Y] (q : X → Y → K) (a x : X) (u y : Y) :=
  (q (a+x) (u+y) - q a (u+y) - q x (u+y)) -
    (q (a+x) u - q a u - q x u) - (q (a+x) y - q a y - q x y)

theorem cross_mixed (F : Map₂ K V B) (hs : ∀ x y, F x y = F y x) (a x u y : V)
    (hu : F a u = 0) (hy : F a y = 0) :
    cross (mixed F) a x u y = 4 * pair B K (F a x) (F u y) := by
  have he (v) (hv : F a v = 0) :
      mixed F (a+x) v - mixed F a v - mixed F x v = 2 * pair B K (F a x) (F v v) := by
    simp only [mixed,map_add,LinearMap.add_apply,hs x a,hv,map_zero,zero_add]
    ring
  rw [cross, he _ (show F a (u+y) = 0 by rw [map_add,hu,hy,zero_add]),he u hu,he y hy]
  simp only [map_add,LinearMap.add_apply,hs y u]
  ring

theorem cross_congr {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (l : X →ₗ[K] V) (r : Y →ₗ[K] V) (q : V → V → K) (g : X → Y → K)
    (S : Submodule K X) (T : Submodule K Y)
    (h : ∀ x ∈ S, ∀ y ∈ T, q (l x) (r y) = g x y)
    (a x : X) (u y : Y) (ha : a ∈ S) (hx : x ∈ S) (hu : u ∈ T) (hy : y ∈ T) :
    cross q (l a) (l x) (r u) (r y) = cross g a x u y := by
  rw [cross,cross,← map_add,← map_add]
  have hs := S.add_mem ha hx
  have ht := T.add_mem hu hy
  rw [h _ hs _ ht,h _ ha _ ht,h _ hx _ ht,h _ hs _ hu,h _ ha _ hu,h _ hx _ hu,
    h _ hs _ hy,h _ ha _ hy,h _ hx _ hy]

end
end TruthMines.Results.BorderStrength
