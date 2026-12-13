import TruthMines.CubicMoment.Triples
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod

/-! # Residue classes on a level set of the sum of three cubes -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace CubicMoment

def stratum (p n : ℕ) [NeZero p] :=
  (univ : Finset (J → ZMod p)).filter fun x => x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 = (n:ZMod p)

variable {p n : ℕ}

lemma residue (p : ℕ) [NeZero p] {x : Triple} (h : cubes x = n) :
    (fun j => (x j : ZMod p)) ∈ stratum p n := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← h,cubes,Fin.sum_univ_three]
  push_cast
  rfl

lemma stratum_card [NeZero p] (hp : p.Prime) (n : ℕ) : #(stratum p n) ≤ 3*p^2 := by
  have : Fact p.Prime := ⟨hp⟩
  let f (x : J → ZMod p) := (x 0,x 1)
  have he : #(stratum p n) ≤ 3 * #(univ : Finset (ZMod p × ZMod p)) := by
    refine card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _) 3 ?_
    intro r _
    let s := (stratum p n).filter (fun x => f x = r)
    let g : Polynomial (ZMod p) := X^3 - C ((n:ZMod p)-r.1^3-r.2^3)
    have hh : Set.InjOn (fun x : J → ZMod p => x 2) s := by
      intro x hx y hy he
      obtain ⟨e,h⟩ := Prod.mk.inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      funext i
      fin_cases i
      · exact e
      · exact h
      · exact he
    change #s ≤ 3
    rw [← card_image_iff.mpr hh]
    refine le_trans (card_le_degree_of_subset_roots (p := g) ?_) natDegree_X_pow_sub_C.le
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (Finset.mem_val.mp hz)
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    apply (mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 3) _)).mpr
    rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,← hr,← (mem_filter.mp hx).2]
    unfold f
    dsimp
    ring
  simpa [ZMod.card,sq] using he

theorem large_class (hp : p.Prime) {s : Finset Triple} {N : ℕ}
    (hs : ∀ x ∈ s, cubes x = n) (h : N * (3*p^2) < #s) :
    ∃ t : Finset Triple, t ⊆ s ∧ N < #t ∧
      ∀ x ∈ t, ∀ y ∈ t, ∀ j, (p:ℤ) ∣ (x j:ℤ)-y j := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f (x : Triple) := fun j => (x j:ZMod p)
  by_contra! hn
  apply h.not_ge
  refine le_trans (card_le_mul_card_image_of_maps_to (f := f) (fun x hx =>
    residue p (hs x hx)) N ?_) (Nat.mul_le_mul_left N (stratum_card hp n))
  intro r _
  by_contra! hq
  obtain ⟨x,hx,y,hy,j,hj⟩ := hn _ (filter_subset _ _) hq
  apply hj
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    sub_eq_zero]
  exact congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) j

end CubicMoment
