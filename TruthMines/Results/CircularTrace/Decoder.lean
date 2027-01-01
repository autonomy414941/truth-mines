module

public import TruthMines.Results.CircularTrace.Statement
public import TruthMines.Results.CircularTrace.Tests

/-!
# Recovering an equivalence class from empirical statistics
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace SyncTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

open scoped Classical

abbrev Family := Bits × Bits → Test

def separates (p : Parameter) (n : ℕ) (L : ℝ) (W : Family) :=
  ∀ x y : Bits, x.length = n → y.length = n → ¬List.IsRotated x y →
    2*exp (-L) ≤ (circular p x).E (W (x,y)) - (circular p y).E (W (x,y))

lemma Plan.tests (h : Plan p n R (2*k) S) (hk : 0 < k) (hm : n ≤ k^3) :
    ∃ W, (∀ a, bounded (W a)) ∧ separates p n (budgetLog p (2*k) S) W := by
  have he (a : Bits × Bits) : ∃ T : Test, bounded T ∧
      (a.1.length = n → a.2.length = n → ¬List.IsRotated a.1 a.2 →
        2*exp (-(budgetLog p (2*k) S)) ≤ (circular p a.1).E T - (circular p a.2).E T) := by
    by_cases ha : a.1.length = n ∧ a.2.length = n ∧ ¬List.IsRotated a.1 a.2
    · obtain ⟨T,ht,hg⟩ := h.test hk hm ha.1 ha.2.1 ha.2.2
      exact ⟨T,ht,fun _ _ _ => hg⟩
    exact ⟨fun _ => 0,fun _ => by simp,fun hx hy hn => (ha ⟨hx,hy,hn⟩).elim⟩
  choose W hw hw' using he
  exact ⟨W,hw,fun x y => hw' (x,y)⟩

def consistent (p : Parameter) (n m : ℕ) (L : ℝ) (W : Family) (u : List Bits) (x : Bits) :=
  x.length = n ∧ ∀ a ∈ words 2 n ×ˢ words 2 n,
    |total (W a) u - m * (circular p x).E (W a)| < exp (-L)*m

def decoder (p : Parameter) (n m : ℕ) (L : ℝ) (W : Family) (u : List Bits) : Bits :=
  if h : ∃ x, consistent p n m L W u x then h.choose else List.replicate n 0

variable {W : Family} {data : List Bits}

lemma separates.same (h : separates p n L W) (hx : consistent p n m L W data x)
    (hy : consistent p n m L W data y) : List.IsRotated x y := by
  by_contra hn
  have ha : (x,y) ∈ words 2 n ×ˢ words 2 n := by simp [hx.1,hy.1]
  have h₁ := abs_lt.mp (hx.2 _ ha)
  have h₂ := abs_lt.mp (hy.2 _ ha)
  linarith only [h₁.1,h₂.2,mul_le_mul_of_nonneg_left (h x y hx.1 hy.1 hn)
    (Nat.cast_nonneg (α := ℝ) m)]

lemma separates.failure (h : separates p n L W) (hb : ∀ a, bounded (W a))
    (hL : 0 ≤ L) (hx : x.length = n) (m : ℕ) :
    risk p x m (decoder p n m L W) ≤ (2^n*2^n)*(2*exp (-(exp (-L)^2)*m/8)) := by
  have hu := prob_union (sample (circular p x) m) (words 2 n ×ˢ words 2 n)
    (fun a u => exp (-L)*m ≤ |total (W a) u - m * (circular p x).E (W a)|)
    (fun a _ => sample_tail _ (hb a) (exp_pos _).le
      ((exp_le_one_iff.mpr (by linarith)).trans (by norm_num)) m)
  simp only [card_product,card_words,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
  refine (prob_mono ?_).trans hu
  intro u _ hn
  by_contra! hh
  have he : ∃ y, consistent p n m L W u y := ⟨x,hx,hh⟩
  rw [decoder,dite_eq_left he] at hn
  exact hn (h.same ⟨hx,hh⟩ he.choose_spec)

end

end TruthMines.Results.CircularTrace
