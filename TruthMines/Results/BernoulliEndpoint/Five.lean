module

public import TruthMines.Results.BernoulliEndpoint.Channel

/-!
# Five independent measurements and the union bound on triples
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {A : Type}

abbrev Five (A : Type) := A × A × A × A × A

def copies (q : Law A) : Law (Five A) := join q (join q (join q (join q q)))

def each (f : A → A) : Five A → Five A :=
  Prod.map f (Prod.map f (Prod.map f (Prod.map f f)))

lemma Transfer.five {q u : Law A} {t : A → A} {c : ℝ} (ht : Transfer q u t c) :
    Transfer (copies q) (copies u) (each t) (5*c) := by
  rw [show 5*c = c+(c+(c+(c+c))) by ring]
  exact ht.pair (ht.pair (ht.pair (ht.pair ht)))

def triples (a b c d e : ℝ) :=
  a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e +
    b*c*d + b*c*e + b*d*e + c*d*e

def vote (f : A → ℝ) (u : Five A) :=
  triples (f u.1) (f u.2.1) (f u.2.2.1) (f u.2.2.2.1) (f u.2.2.2.2)

lemma vote_avg (q : Law A) (f : A → ℝ) :
    (copies q).E (vote f) = 10 * (q.E f)^3 := by
  simp only [copies, E_join, vote, triples, Law.add, Law.const, mul_assoc,
    Law.mul, avg_right]
  ring

def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

lemma vote_nn (f : A → Prop) (u : Five A) : 0 ≤ vote (fun a ↦ flag (f a)) u := by
  have ha (a) := flag_nn (f a)
  rcases u with ⟨a,b,c,d,e⟩
  have := ha a
  have := ha b
  have := ha c
  have := ha d
  have := ha e
  simp only [vote, triples]
  positivity

lemma flag_triple (P Q R S T : Prop)
    (h : 3 ≤ flag P + flag Q + flag R + flag S + flag T) :
    1 ≤ triples (flag P) (flag Q) (flag R) (flag S) (flag T) := by
  unfold triples flag at *
  split_ifs at * <;> norm_num at *

lemma vote_cover (f g : A → Prop) (u : Five A) (h : ∀ a, f a ∨ g a) :
    1 ≤ vote (fun a ↦ flag (f a)) u + vote (fun a ↦ flag (g a)) u := by
  have h1 (a : A) : 1 ≤ flag (f a) + flag (g a) := by
    rcases h a with ha|ha
    · simpa [flag,ha] using flag_nn (g a)
    · simpa [flag,ha] using flag_nn (f a)
  have hn := vote_nn f u
  have hm := vote_nn g u
  rcases u with ⟨a,b,c,d,e⟩
  by_cases hf : 3 ≤ flag (f a) + flag (f b) + flag (f c) + flag (f d) + flag (f e)
  · exact (flag_triple _ _ _ _ _ hf).trans (le_add_of_nonneg_right hm)
  ·
    have hg : 3 ≤ flag (g a) + flag (g b) + flag (g c) + flag (g d) + flag (g e) := by
      have h2 : flag (f a) + flag (f b) + flag (f c) + flag (f d) + flag (f e) ≤ 2 := by
        unfold flag at hf ⊢
        split_ifs at hf ⊢ <;> norm_num at *
      linarith [h1 a,h1 b,h1 c,h1 d,h1 e]
    exact (flag_triple _ _ _ _ _ hg).trans (le_add_of_nonneg_left hn)

end TruthMines.Results.BernoulliEndpoint
