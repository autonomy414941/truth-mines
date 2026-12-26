module

public import TruthMines.Results.PrimeRank.Tensor

/-! Counting by one distinguished element and its complement. -/

@[expose] public section

namespace TruthMines.Results.PrimeRank
open Finset SharpBias
open scoped Classical
noncomputable section

def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> simp [hp]

variable {A F : Type} [Fintype A] [Zero A] [Field F] [Fintype F]

theorem one_rest (f : A → ℝ) (u v : ℝ) (h₀ : f 0 = u) (h : ∀ a ≠ 0, f a = v) :
    (∑ a, f a) = u + (Fintype.card A - 1 : ℝ) * v := by
  have he (a : A) : f a = (if a = 0 then u-v else 0) + v := by
    by_cases ha : a = 0
    · simp [ha,h₀]
    · simp [ha,h a ha]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
  ring

omit [Zero A] in
theorem single (a : A) : ∑ b : A, ind (b = a) = 1 := by simp [ind]

omit [Zero A] in
theorem count_ind (p : A → Prop) : (Nat.card {x // p x} : ℝ) = ∑ x, ind (p x) := by
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype,ind]

theorem count (e : Data F ≃ Data F) :
    (zeroCount (tensor F) : ℝ) =
      ∑ a : G F, ∑ b : G F, ∑ c : G F, ∑ d : G F,
        let p := e (a,b,c,d)
        ind (ZeroPair p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let f := fun p : (D → F) × (D → F) => ind (∀ o, pair (tensor F o) p.1 p.2 = 0)
  have he : (zeroCount (tensor F) : ℝ) = ∑ p, f p := by
    exact count_ind (fun p : (D → F) × (D → F) => ∀ o, pair (tensor F o) p.1 p.2 = 0)
  have hh (x : Data F) : f ((e.trans (pack F)) x) =
      ind (ZeroPair (e x).1 (e x).2.1 (e x).2.2.1 (e x).2.2.2) :=
    congrArg ind (propext (contraction _ _ _ _))
  rw [he, ← (e.trans (pack F)).sum_comp f]
  simp only [hh,Fintype.sum_prod_type]

end
end TruthMines.Results.PrimeRank
