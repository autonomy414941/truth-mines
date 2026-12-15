import TruthMines.ThreeOrbits.Simple

/-!
# A test stronger than separation by automorphisms

We allow every fractional linear transformation over the algebraic
closure of ℚ sending each finite branch point to a branch point or
to infinity. Allowing infinity even in even degree, dropping a test
on the image of infinity, and ignoring the lift to the second
coordinate can only make separation harder.
-/

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

structure Mobius where
  a : K
  b : K
  c : K
  d : K
  det : a*d-b*c ≠ 0

def Mobius.sends (M : Mobius) (x z : K) :=
  M.a*x+M.b = z*(M.c*x+M.d)

def Mobius.preserves (M : Mobius) (F : ℤ[X]) :=
  ∀ x : K, valAt F x = 0 → M.c*x+M.d = 0 ∨ ∃ z : K, valAt F z = 0 ∧ M.sends x z

def related (F : ℤ[X]) (x z : ℚ) :=
  ∃ M : Mobius, M.preserves F ∧ M.sends x z

def Mobius.top (M : Mobius) : K[X] := C M.a * X + C M.b
def Mobius.bot (M : Mobius) : K[X] := C M.c * X + C M.d

lemma Mobius.den_ne (M : Mobius) {x z : K} (h : M.sends x z) : M.c*x+M.d ≠ 0 := by
  intro he
  apply M.det
  rw [sends,he,mul_zero] at h
  linear_combination M.a*he - M.c*h

abbrev Roots (F : ℤ[X]) := ↥((overQ F).rootSet K)

def acts {F : ℤ[X]} (M : Mobius) (e : Roots F → Option (Roots F)) :=
  ∀ r : Roots F, match e r with
    | none => M.c*r.val+M.d = 0
    | some z => M.sends r z

lemma action_exists {F : ℤ[X]} {M : Mobius} (hp : M.preserves F) :
    ∃ e : Roots F → Option (Roots F), acts M e := by
  have h (r : Roots F) : ∃ w : Option (Roots F), match w with
      | none => M.c*r.val+M.d = 0
      | some z => M.sends r z := by
    obtain ⟨hf,hr⟩ := mem_rootSet.mp r.property
    rcases hp r hr with hh|⟨z,hz,h⟩
    · exact ⟨none,hh⟩
    exact ⟨some ⟨z,mem_rootSet.mpr ⟨hf,hz⟩⟩,h⟩
  choose e he using h
  exact ⟨e,he⟩

private lemma product_degree (M N : Mobius) : (M.top * N.bot).natDegree ≤ 2 := by
  rw [Mobius.top,Mobius.bot]
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_ : _ ≤ 1 + 1)
  · rw [natDegree_add_C]
    exact (natDegree_mul_le.trans (by simp))
  rw [natDegree_add_C]
  exact (natDegree_mul_le.trans (by simp))

lemma same_action {F : ℤ[X]} (hf : (overQ F).Separable) (hd : 3 ≤ F.natDegree)
    {e : Roots F → Option (Roots F)} {M N : Mobius} (hm : acts M e) (hn : acts N e)
    {x z : K} (hs : N.sends x z) : M.sends x z := by
  have hcard : 3 ≤ Fintype.card (Roots F) := by
    rw [card_rootSet_eq_natDegree hf (IsAlgClosed.splits _),overQ,
      natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (by exact Int.cast_injective)]
    exact hd
  have h : M.top*N.bot = N.top*M.bot := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (Subtype.val_injective (p := (· ∈ (overQ F).rootSet K)))
    · intro r
      simp only [Mobius.top,Mobius.bot,eval_add,eval_mul,eval_C,eval_X]
      have h₁ := hm r
      have h₂ := hn r
      cases he : e r with
      | none => simp only [he] at h₁ h₂; rw [h₁,h₂,mul_zero,mul_zero]
      | some z =>
        simp only [he,Mobius.sends] at h₁ h₂
        rw [h₁,h₂]
        ring
    exact lt_of_le_of_lt (max_le (product_degree M N) (product_degree N M)) hcard
  have he := congrArg (eval x) h
  simp only [Mobius.top,Mobius.bot,eval_add,eval_mul,eval_C,eval_X] at he
  apply mul_right_cancel₀ (N.den_ne hs)
  rw [he,show N.a*x+N.b = _ from hs]
  ring

end ThreeOrbits
