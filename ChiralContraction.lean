module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Two finite algebra checks for the chiral correction

These are the matching and coefficient steps of Sections 1a and 1b of
ChiralCurrent.md in a spin frame. They concern precisely the contractions
after chiral reduction and Bianchi symmetry. They do not formalize the
spinor dictionary, integration by parts, the energy estimates or continuation.
-/

@[expose] public section
noncomputable section

namespace ChiralContraction
open Finset
abbrev S := Fin 2
abbrev Link := S → S → ℂ

/-- Components of the alternating form in the chosen spin frame. -/
def E (i j : S) : ℂ := if i = j then 0 else if i = 0 then 1 else -1

/-- Both indices raised with the inverse alternating tensor. -/
def raised (i j : S) : ℂ := ∑ a, ∑ b, E a i * E b j * E a b

theorem raised_eq (i j : S) : raised i j = E i j := by
  fin_cases i <;> fin_cases j <;> simp [raised, E, S]

/-- Lorentzian square in the sign convention of Section 1b. -/
def square (U : Link) : ℂ :=
  -(∑ i, ∑ j, ∑ k, ∑ l, E i k * E j l * U i j * U k l)

/-- Right primed index lowered in the stated order. -/
def M (U : Link) (d c' : S) : ℂ := ∑ d', E c' d' * U d d'

/-- Twice the classical adjugate, with no division by an entry of the link. -/
def N (U : Link) (c' k : S) : ℂ :=
  2 * (if c' = 0 then (if k = 0 then M U 1 1 else -M U 0 1)
       else (if k = 0 then -M U 1 0 else M U 0 0))

theorem link_inverse (U : Link) (hU : square U = -1) (d k : S) :
    ∑ j, M U d j * N U j k = if d = k then 1 else 0 := by
  simp [square, E, S] at hU
  fin_cases d <;> fin_cases k <;> simp [M, N, E, S]
  · linear_combination -hU
  · ring
  · ring
  · linear_combination -hU

/-- At fixed lower unprimed indices a,b,c, write p(d) = Ψ(a,b,c,d)
and z = ε(a,b). The other chirality q need only be symmetric in its
first two primed indices. No relation between p and q is needed. -/
def realPair (U : Link) (p : S → ℂ) (q : S → S → S → S → ℂ) (z : ℂ)
    (c a' b' c' : S) : ℂ :=
  ∑ d, ∑ d', (p d * E a' b' * E c' d' + q a' b' c' d' * z * E c d) * U d d'

theorem first_pair (U : Link) (p : S → ℂ) (q : S → S → S → S → ℂ)
    (hq : ∀ i j k l, q i j k l = q j i k l) (z : ℂ) (c c' : S) :
    ∑ a', ∑ b', realPair U p q z c a' b' c' * raised a' b' =
      2 * ∑ d, p d * M U d c' := by
  simp only [raised_eq, realPair, M, Fin.sum_univ_two, hq 1 0]
  have ho : (1 : S) ≠ 0 := by decide
  simp only [E, ite_true, ho, Ne.symm ho, ite_false]
  ring

/-- The two factors of 2 in stripping the alternating tensors, retaining
the spectator primed index c' throughout. -/
theorem strip (F : Link) (x y : ℂ) :
    (∑ a', ∑ b', ∑ f', ∑ g', F a' b' * (raised a' b' * E f' g' * x) *
      (y * raised f' g' / 4)) =
    (∑ a', ∑ b', F a' b' * raised a' b') * x * y / 2 := by
  simp only [raised_eq, Fin.sum_univ_two]
  simp [E, S]
  ring

/-- Coefficient of each residual component, at fixed a,b,c,k,e,e',f,g.
Here x is χ with a,b raised and r is the arbitrary residual coefficient R.
This is (6) with a real first pair and a chiral differentiated pair. -/
theorem factorization (U : Link) (hU : square U = -1)
    (p : S → ℂ) (q : S → S → S → S → ℂ)
    (hq : ∀ i j k l, q i j k l = q j i k l)
    (z x r : ℂ) (c k : S) :
    (∑ c', ∑ a', ∑ b', ∑ f', ∑ g',
      realPair U p q z c a' b' c' * (raised a' b' * E f' g' * x) *
        (N U c' k * r * raised f' g' / 4)) = p k * x * r := by
  calc
    _ = ∑ j, ∑ d, (p d * x * r) * (M U d j * N U j k) := by
      apply sum_congr rfl
      intro j _
      rw [strip (fun a b => realPair U p q z c a b j) x (N U j k * r)]
      rw [first_pair U p q hq z c j]
      simp only [Fin.sum_univ_two]
      ring
    _ = p k * x * r := by
      rw [sum_comm]
      simp_rw [← mul_sum, link_inverse U hU]
      simp

/-- In any nonvanishing term the symmetric groups of five and four cannot
have internal pairs. An arbitrary labeling of their slots by A and B is
allowed. C contains all other slots and has at most five elements. -/
theorem two_pairs {ι : Type*} [DecidableEq ι] (A B C : Finset ι)
    (ha : A.card = 5) (hb : B.card = 4) (hc : C.card ≤ 5)
    (hab : Disjoint A B) (μ : ι → ι) (hi : Function.Involutive μ)
    (hA : ∀ x ∈ A, μ x ∈ B ∨ μ x ∈ C)
    (hB : ∀ x ∈ B, μ x ∈ A ∨ μ x ∈ C) :
    2 ≤ (A.filter fun i => μ i ∈ B).card := by
  let u := A.filter fun i => μ i ∈ B
  let v := B.filter fun i => μ i ∈ A
  let w := (A ∪ B).filter fun i => μ i ∈ C
  have hv : v.card ≤ u.card := by
    apply card_le_card_of_injOn μ _ hi.injective.injOn
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h₂, (hi x).symm ▸ h₁⟩
  have hw : w.card ≤ C.card := by
    apply card_le_card_of_injOn μ _ hi.injective.injOn
    exact fun _ hx => (mem_filter.mp hx).2
  have cover : A ∪ B ⊆ (u ∪ v) ∪ w := by
    intro x hx
    rcases mem_union.mp hx with ha' | hb'
    · rcases hA x ha' with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha', h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
    · rcases hB x hb' with h | h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb', h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
  have h := (card_le_card cover).trans (card_union_le (u ∪ v) w)
  rw [card_union_of_disjoint hab] at h
  have huv := card_union_le u v
  change 2 ≤ u.card
  omega

end ChiralContraction
end
