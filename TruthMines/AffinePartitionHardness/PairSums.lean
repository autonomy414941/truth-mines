import TruthMines.AffinePartitionHardness.Geometry

set_option autoImplicit false

namespace AffinePartitionPairSums
open AffinePartitionGeometry

def SamePair {α : Type} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Equality of a Boolean XOR cancels a common left input. -/
theorem plus_cancel {n : Nat} (a b c : Vec n) (h : plus a b = plus a c) : b = c := by
  funext i
  have hi := congrFun h i
  change (a i ^^ b i) = (a i ^^ c i) at hi
  cases a i <;> simpa using hi

theorem plus_comm {n : Nat} (a b : Vec n) : plus a b = plus b a := by
  funext i
  exact Bool.xor_comm _ _

/-- Distinct unordered pairs with the same sum cannot share even one point. -/
theorem pairs_disjoint {n : Nat} {a b c d : Vec n}
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ¬ SamePair a b c d)
    (he : plus a b = plus c d) : FourDistinct a b c d := by
  refine ⟨hab,?_,?_,?_,?_,hcd⟩
  · intro hac
    subst c
    exact hne (.inl ⟨rfl,plus_cancel a b d he⟩)
  · intro had
    subst d
    rw [plus_comm c a] at he
    exact hne (.inr ⟨rfl,plus_cancel a b c he⟩)
  · intro hbc
    subst c
    rw [plus_comm a b] at he
    exact hne (.inr ⟨plus_cancel b a d he,rfl⟩)
  · intro hbd
    subst d
    rw [plus_comm a b,plus_comm c b] at he
    exact hne (.inl ⟨plus_cancel b a c he,rfl⟩)

theorem pair_collision_xor4 {n : Nat} {a b c d : Vec n}
    (he : plus a b = plus c d) : xor4 a b c d = zeroVec := by
  unfold xor4
  rw [he]
  funext i
  simp [plus,zeroVec]

/-- Each shared pair is in at most one plane (encoded by its other pair).
Then no nonzero pair sum has three different unordered representatives. -/
theorem no_three_pair_representatives {n : Nat} (S : Vec n → Prop)
    (hplane : ∀ a b c d e f, S a → S b → S c → S d → S e → S f →
      FourDistinct a b c d → FourDistinct a b e f →
      xor4 a b c d = zeroVec → xor4 a b e f = zeroVec → SamePair c d e f)
    (a b c d e f : Vec n)
    (ha : S a) (hb : S b) (hc : S c) (hd : S d) (he : S e) (hf : S f)
    (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (h₁ : ¬ SamePair a b c d) (h₂ : ¬ SamePair a b e f)
    (h₃ : ¬ SamePair c d e f)
    (hs₁ : plus a b = plus c d) (hs₂ : plus a b = plus e f) : False :=
  h₃ (hplane a b c d e f ha hb hc hd he hf
    (pairs_disjoint hab hcd h₁ hs₁) (pairs_disjoint hab hef h₂ hs₂)
    (pair_collision_xor4 hs₁) (pair_collision_xor4 hs₂))

/-- For a partition of candidates into fibers of sizes one and two, each
double fiber removes exactly one from the count of distinct values. -/
theorem pair_fiber_accounting (sizes : List Nat)
    (h : ∀ x ∈ sizes, x = 1 ∨ x = 2) :
    sizes.sum = sizes.length + sizes.countP (· == 2) := by
  induction sizes with
  | nil => simp
  | cons x xs ih =>
    have hi := ih (fun y hy => h y (by simp [hy]))
    rcases h x (by simp) with rfl|rfl <;>
      simp [hi] <;> omega

#print axioms no_three_pair_representatives
#print axioms pair_fiber_accounting
end AffinePartitionPairSums
