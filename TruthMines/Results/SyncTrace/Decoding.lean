module

public import TruthMines.Results.SyncTrace.Separate

/-!
# One decoder for every possible source word
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}
variable {S X Y : ℝ} {p : Parameter}

open scoped Classical

def pairs (n : ℕ) := words 2 n ×ˢ words 2 n

def accepts (C : Emission) (W : Bits × Bits → Test) (n k : ℕ) (S : ℝ)
    (u : List Bits) (x : Bits) : Prop :=
  x.length = n ∧ ∀ a ∈ pairs n,
    |total (W a) u - k * (reads C x).E (W a)| < tolerance S*k

variable {W : Bits × Bits → Test} {u' : List Bits}

def Distinguishes (C : Emission) (n : ℕ) (S : ℝ) (W : Bits × Bits → Test) :=
  ∀ x y : Bits, x.length = n → y.length = n → x ≠ y →
    2*tolerance S ≤ |(reads C x).E (W (x,y)) - (reads C y).E (W (x,y))|

lemma Regular.tests (hC : Regular C H n) (hm : Margin H δ) (h : Horizon p n R S)
    (hHS : H ≤ S) (hδ : 10^22 ≤ S*δ) :
    ∃ W, (∀ a, bounded (W a)) ∧ Distinguishes C n S W := by
  have he (a : Bits × Bits) : ∃ T : Test, bounded T ∧
      (a.1.length = n → a.2.length = n → a.1 ≠ a.2 →
        2*tolerance S ≤ |(reads C a.1).E T - (reads C a.2).E T|) := by
    by_cases ha : a.1.length = n ∧ a.2.length = n ∧ a.1 ≠ a.2
    · obtain ⟨T,ht,hg⟩ := hC.separate hm h hHS hδ ha.1 ha.2.1 ha.2.2
      exact ⟨T,ht,fun _ _ _ => hg⟩
    exact ⟨fun _ => 0,fun _ => by simp,fun hx hy hn => (ha ⟨hx,hy,hn⟩).elim⟩
  choose W hw hw' using he
  exact ⟨W,hw,fun x y => hw' (x,y)⟩

lemma Distinguishes.unique (hw : Distinguishes C n S W)
    (hx : accepts C W n k S u' x) (hy : accepts C W n k S u' y) : x = y := by
  by_contra hn
  have ha : (x,y) ∈ pairs n := by simp [pairs,hx.1,hy.1]
  have h₁ := abs_lt.mp (hx.2 _ ha)
  have h₂ := abs_lt.mp (hy.2 _ ha)
  have hb := mul_le_mul_of_nonneg_left (hw x y hx.1 hy.1 hn) (Nat.cast_nonneg (α := ℝ) k)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),← abs_mul,mul_sub] at hb
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hb
  rcases le_abs.mp hb with hh | hh <;> linarith

def decode (C : Emission) (W : Bits × Bits → Test) (n k : ℕ) (S : ℝ)
    (u : List Bits) : Bits :=
  if h : ∃ x, accepts C W n k S u x then h.choose else List.replicate n 0

def samplingError (n k : ℕ) (S : ℝ) :=
  (2^n*2^n)*(2*exp (-(tolerance S^2)*k/8))

lemma Distinguishes.error (hw : Distinguishes C n S W) (hb : ∀ a, bounded (W a))
    (hS : 0 ≤ S) (hx : x.length = n) (k : ℕ) :
    prob (sample (reads C x) k) (fun u => decode C W n k S u ≠ x) ≤ samplingError n k S := by
  have h₁ : 0 ≤ tolerance S := (exp_pos _).le
  have h₂ : tolerance S ≤ 2 := (exp_le_one_iff.mpr (by simp; positivity)).trans (by norm_num)
  have hu := prob_union (sample (reads C x) k) (pairs n)
    (fun a u => tolerance S*k ≤ |total (W a) u - k * (reads C x).E (W a)|)
    (fun a _ => sample_tail _ (hb a) h₁ h₂ k)
  simp only [pairs,card_product,card_words,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
  refine (prob_mono ?_).trans hu
  intro u _ hn
  by_contra! hh
  have he : ∃ y, accepts C W n k S u y := ⟨x,hx,hh⟩
  rw [decode,dite_eq_left he] at hn
  exact hn (hw.unique he.choose_spec ⟨hx,hh⟩)

end

end TruthMines.Results.SyncTrace
