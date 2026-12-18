import TruthMines.ThreeOrbits.Parameters
import TruthMines.RationalTwists.Results

/-!
# Counting distinct positive twists with three separated rational points

Exceptional rational parameters cost at most one label each. Every
other parameter gives three inequivalent nontrivial points by the
cubic identities. We compare sets of signed squarefree integers.
-/

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

open TruthMines.Core.NumberTheory.PowerFree (free_two Free)
open IntegralTwists (exact_signed box mem_box)
open RationalTwists (twists exact_unique)

/-- A projective substitution. We even allow arbitrary exponents
and scalars over the algebraic closure. Granville's automorphisms
use n = 2g+2 and the square of the multiplier on y as scalar. -/
def substitution (F : ℤ[X]) (x z : ℚ) :=
  ∃ (M : Mobius) (n : ℕ) (u : K), M.sends x z ∧
    ∀ t : K, M.c*t+M.d ≠ 0 →
      (M.c*t+M.d)^n * valAt F ((M.a*t+M.b)/(M.c*t+M.d)) = u * valAt F t

lemma substitution_related {F : ℤ[X]} {x z : ℚ} (h : substitution F x z) :
    related F x z := by
  obtain ⟨M,n,u,hs,hh⟩ := h
  refine ⟨M,?_,hs⟩
  intro t ht
  apply or_iff_not_imp_left.mpr
  intro hd
  have he := hh t hd
  rw [ht,mul_zero] at he
  exact ⟨_,(mul_eq_zero.mp he).resolve_left (pow_ne_zero n hd),
    (div_mul_cancel₀ _ hd).symm⟩

def three (F : ℤ[X]) (d : ℤ) :=
  ∃ x y : Fin 3 → ℚ,
    (∀ i, y i ≠ 0 ∧ (d:ℚ)*(y i)^2 = (F.map (algebraMap ℤ ℚ)).eval (x i)) ∧
    ∀ i j, i ≠ j → x i ≠ x j ∧ ¬substitution F (x i) (x j)

def labels (F : ℤ[X]) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => 0 < d ∧ Squarefree d ∧ three F d)

lemma mem_labels {F : ℤ[X]} {d : ℤ} {D : ℝ} :
    d ∈ labels F D ↔ 0 < d ∧ (d:ℝ) ≤ D ∧ Squarefree d ∧ three F d := by
  rw [labels,mem_filter,mem_box]
  constructor
  · rintro ⟨hl,hd,h⟩
    exact ⟨hd,(le_abs_self _).trans hl,h⟩
  rintro ⟨hd,hl,h⟩
  exact ⟨by rwa [abs_of_pos (by exact_mod_cast hd : (0:ℝ) < d)],hd,h⟩

private lemma unique_label {d e : ℤ} {y z : ℚ}
    (hd : Squarefree d) (he : Squarefree e) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : (d:ℚ)*y^2 = (e:ℚ)*z^2) : d = e := by
  let r := y/z
  have hr : r ≠ 0 := div_ne_zero hy hz
  have hh : d * (r.num.natAbs:ℤ)^2 = e * (r.den:ℤ)^2 := by
    rw [Int.natAbs_sq]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num,mul_pow,← mul_assoc]
    have hr' : (d:ℚ)*r^2 = e := by rw [show r = y/z from rfl,div_pow,← mul_div_assoc,div_eq_iff (by positivity),h]
    rw [hr']
  have hp := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr)
  have he' : Free 2 e.natAbs := by rwa [free_two,Int.squarefree_natAbs]
  have hd' : Free 2 d.natAbs := by rwa [free_two,Int.squarefree_natAbs]
  have hh' := exact_unique hp r.den_pos ((exact_signed hp).mpr ⟨_,hd',rfl⟩)
    ((exact_signed r.den_pos).mpr ⟨_,he',hh⟩)
  rw [hh'] at hh
  exact mul_right_cancel₀ (by have := r.den_pos; positivity) hh

def fibre (g : ℕ) (t : ℚ) : Set ℤ := {d | Squarefree d ∧
  ∃ y : ℚ, y ≠ 0 ∧ (d:ℚ)*y^2 = (overQ (parameter g)).eval t}

lemma fibre_finite (g : ℕ) (t : ℚ) : (fibre g t).Finite := by
  apply Set.Subsingleton.finite
  rintro d ⟨hd,y,hy,h⟩ e ⟨he,z,hz,h'⟩
  exact unique_label hd he hy hz (h.trans h'.symm)

lemma contributes {g : ℕ} {t : ℚ} {d : ℤ} (ht : t ∉ exceptional g)
    (hf : d ∈ fibre g t) : 0 < d ∧ three (curve g) d := by
  obtain ⟨_,y,hy,h⟩ := hf
  constructor
  · have hp := parameter_pos g t
    rw [← h] at hp
    exact_mod_cast (pos_of_mul_pos_left hp (sq_nonneg _))
  refine ⟨coord t,fun i => y * multiplier g t i,?_,fun i j h =>
    ⟨(separated ht h).1,fun hs => (separated ht h).2 (substitution_related hs)⟩⟩
  intro i
  refine ⟨mul_ne_zero hy (multiplier_ne ht i),?_⟩
  rw [mul_pow,← mul_assoc,h,← transfer]
  rfl

theorem compare_labels {g : ℕ} (hg : 2 ≤ g) :
    ∃ C : ℕ, ∀ D : ℝ, #(twists (parameter g) D) ≤ #(labels (curve g) D) + C := by
  have h := (exceptional_finite hg).biUnion (fun t _ => fibre_finite g t)
  refine ⟨#h.toFinset,fun D => (card_le_card ?_).trans (card_union_le _ _)⟩
  intro d hd
  obtain ⟨hb,hd,t,y,hy,he⟩ := mem_filter.mp hd
  have hf : d ∈ fibre g t := ⟨hd,y,hy,he⟩
  by_cases ht : t ∈ exceptional g
  · exact mem_union_right _ (h.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨t,ht,hf⟩))
  exact mem_union_left _ (mem_filter.mpr ⟨hb,(contributes ht hf).1,hd,(contributes ht hf).2⟩)

end ThreeOrbits
