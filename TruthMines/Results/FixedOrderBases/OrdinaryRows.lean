module

public import TruthMines.Results.FixedOrderBases.Codec

/-! # Reading the ordinary linear combinations -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases.Codec

variable {T J : Type} [Fintype J] [DecidableEq J] {L K C R : ℕ} {w : J ↪ T}
    (E : Codec w L K C R)

variable {I : Type} [Fintype I]

def ordinary (l : T) (u : E.U) : E.Data :=
  (fun t => E.a.d t l none * dig (u t),
    fun t j => E.a.d t l (some (some j)) * dig (u t),
    fun t => ((E.a.d (Stage.prev t) l (some none) * dig (u (Stage.prev t)) : ℤ) :
      ZMod (E.high t)))

def arraySum (f : I ↪ T) (x : I → E.U) : E.Data := ∑ i, E.ordinary (f i) (x i)

def gap (f : I ↪ T) (x y : I → E.U) (t : Stage L K) (j : AllRows J) : ℤ :=
  ∑ i, E.a.d t (f i) j * delta (x i t) (y i t)

def diff (f : I ↪ T) (x y : I → E.U) : E.Data :=
  (fun t => E.gap f x y t none,
    fun t j => E.gap f x y t (some (some j)),
    fun t => (E.gap f x y (Stage.prev t) (some none) : ℤ))

lemma diff_eq (f : I ↪ T) (x y : I → E.U) :
    E.arraySum f x - E.arraySum f y = E.diff f x y := by
  ext <;> simp [arraySum, ordinary, diff, gap, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
    delta, mul_sub, sum_sub_distrib]

lemma gap_zero (f : I ↪ T) (x y : I → E.U) (t : Stage L K) (he : ∀ i, x i t = y i t)
    (j : AllRows J) : E.gap f x y t j = 0 := by
  simp [gap, he, delta]

theorem decode_aux (t : Stage L K) (f : J ↪ T) (x y : J → E.U)
    (h : ∀ i, (E.mid t i : ℤ) ∣ E.gap f x y t (some (some i))) :
    ∀ i, x i t = y i t := by
  have hh := E.s.decode (columns (aux (E.a.d t)) f) ((E.a.aux t).det f) (E.bound.aux t f)
    (E.mid t) (fun i => Or.inl (E.prime _).row)
    (fun i => delta (x i t) (y i t)) (fun _ => delta_small _ _) h
  exact fun i => delta_zero.mp (congrFun hh i)

theorem decode_front (t : Stage L K) (f : Option J ↪ T) (x y : Option J → E.U)
    (h₁ : (E.low t : ℤ) ∣ E.gap f x y t none)
    (h₂ : ∀ i, (E.mid t i : ℤ) ∣ E.gap f x y t (some (some i))) :
    ∀ i, x i t = y i t := by
  let m (i : Option J) := i.elim (E.low t) (E.mid t)
  have he : (fun i => delta (x i t) (y i t)) = 0 := by
    apply E.s.decode (columns (front (E.a.d t)) f) ((E.a.front t).det f) (E.bound.front t f)
      m _ _ (fun i => delta_small _ _)
    · rintro (_ | i)
      · exact h₁
      · exact h₂ i
    · rintro (_ | i)
      · rcases t with l | k
        · exact Or.inr ⟨(E.prime _).pred, by
            rw [← initial_eq]; exact (E.a.main l).front.first f⟩
        · exact Or.inl (E.prime _).row
      · exact Or.inl (E.prime _).row
  exact fun i => delta_zero.mp (congrFun he i)

theorem decode_all (t t' : Stage L K) (f : AllRows J ↪ T) (x y : AllRows J → E.U)
    (h₁ : (E.low t : ℤ) ∣ E.gap f x y t none)
    (h₂ : ∀ i, (E.mid t i : ℤ) ∣ E.gap f x y t (some (some i)))
    (h₃ : (E.high t' : ℤ) ∣ E.gap f x y t (some none)) :
    ∀ i, x i t = y i t := by
  let m (i : AllRows J) := i.elim (E.low t) fun j => j.elim (E.high t') (E.mid t)
  have he : (fun i => delta (x i t) (y i t)) = 0 := by
    apply E.s.decode (columns (E.a.d t) f) ((E.a.all t).det f) (E.bound.all t f)
      m _ _ (fun i => delta_small _ _)
    · rintro (_ | _ | i)
      · exact h₁
      · exact h₃
      · exact h₂ i
    · rintro (_ | _ | i)
      · rcases t with l | k
        · exact Or.inr ⟨(E.prime _).pred, by
            rw [← initial_eq]; exact (E.a.main l).all.first f⟩
        · exact Or.inl (E.prime _).row
      · exact Or.inl (E.prime _).row
      · exact Or.inl (E.prime _).row
  exact fun i => delta_zero.mp (congrFun he i)

end TruthMines.Results.FixedOrderBases.Codec
