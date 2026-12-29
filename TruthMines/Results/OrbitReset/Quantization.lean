module

public import TruthMines.Results.OrbitReset.Placement
public import TruthMines.Results.OrbitReset.Rounding
public import TruthMines.Results.OrbitReset.Transport
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Exact equations from approximate balance

Round the scaled masses down, at a cost of one unit per tested
point. Short permutation words then control the sum of orbit means.
A second rounding, this time simultaneous over the orbits, gives
the same exact target on every small preimage.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

namespace TruthMines.Results.OrbitReset

def error (b : ℕ) := (2^b)^2+b+2

def precision (r b : ℕ) := 4*(2*b+2)^r * error b

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {r b q C T : ℕ} {o : Q → Fin r} {F : Finset Q} {z : ℝ} {p : Q → ℝ}

omit [Fintype Q] [DecidableEq Q] in
private lemma floors (hp : ∀ x, 0 ≤ p x) (hz : 0 ≤ z)
    (I : Finset Q) (hi : #I ≤ b) (he : z-1 ≤ ∑ x ∈ I, p x ∧ ∑ x ∈ I, p x ≤ z+1) :
    (↑⌊z⌋₊:ℚ)-b-1 ≤ ∑ x ∈ I, (↑⌊p x⌋₊:ℚ) ∧
    ∑ x ∈ I, (↑⌊p x⌋₊:ℚ) ≤ (↑⌊z⌋₊:ℚ)+2 := by
  have ha := sum_le_sum (s := I) (fun x _ => Nat.floor_le (hp x))
  have hb := sum_le_sum (s := I) (fun x _ => (Nat.lt_floor_add_one (p x)).le)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hb
  have hl : (↑⌊z⌋₊:ℝ) ≤ (∑ x ∈ I, (↑⌊p x⌋₊:ℝ))+b+1 := by
    linarith only [Nat.floor_le hz,he.1,hb,(Nat.cast_le (α := ℝ)).mpr hi]
  have hu : (∑ x ∈ I, (↑⌊p x⌋₊:ℝ)) ≤ (↑⌊z⌋₊:ℝ)+2 := by
    linarith only [ha,he.2,Nat.lt_floor_add_one z]
  constructor
  · rw [sub_le_iff_le_add,sub_le_iff_le_add,add_right_comm]
    exact_mod_cast hl
  exact_mod_cast hu

def Nearly (A : Automaton Q α) (F : Finset Q) (p : Q → ℝ) (z : ℝ) (L : ℕ) :=
  ∀ v, v.length ≤ L →
    z-1 ≤ ∑ x ∈ A.preimage F v, p x ∧ ∑ x ∈ A.preimage F v, p x ≤ z+1

lemma Nearly.bound (H : Nearly A F p z T) (hc : A.IsStronglyConnected)
    (ht : Fintype.card Q ≤ T) (hp : ∀ x, 0 ≤ p x) (hF : F.Nonempty) (x : Q) :
    p x ≤ z+1 := by
  obtain ⟨y,hy⟩ := hF
  obtain ⟨v,hv,he⟩ := A.exists_word_le_pred_card hc x y
  have hx : x ∈ A.preimage F v := A.mem_preimage.mpr (he.symm ▸ hy)
  exact (single_le_sum (f := p) (fun i _ => hp i) hx).trans
    (H v (hv.trans ((Nat.sub_le ..).trans ht))).2

lemma Nearly.exact (ho : Classifies (forward A) o)
    (hq : 0 < q) (hb : 0 < b) (hC : 0 < C) (hn : cut b C q ≤ Fintype.card Q)
    (hp : ∀ x, 0 ≤ p x) (hc : ∀ x, p x ≤ C) (hz : (precision r b:ℝ) ≤ z)
    (H : Nearly A F p z (T + Fintype.card Q^2/q)) :
    ∃ (g : Fin r → ℚ) (t : ℚ), 0 < t ∧ (∀ i, 0 ≤ g i) ∧ Tests A F o g t T b := by
  let f (x) := (↑⌊p x⌋₊:ℚ)
  let Z := (↑⌊z⌋₊:ℚ)
  have hf (x) : 0 ≤ f x ∧ f x ≤ C :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.floor_le_of_le (hc x))⟩
  have hZ : (precision r b:ℚ) ≤ Z := Nat.cast_le.mpr (Nat.le_floor hz)
  have hz' : 0 < Z := lt_of_lt_of_le (by unfold precision error; positivity) hZ
  obtain ⟨j,u,hj,hu,he⟩ := round_tests (mean o f) (mean_nonneg (fun x => (hf x).1) o)
    b (E := error b) hz' (by exact_mod_cast hZ)
  refine ⟨fun i => (u i:ℚ),j,Nat.cast_pos.mpr hj,fun i => by change 0 ≤ (u i:ℚ); exact_mod_cast hu i,?_⟩
  intro v hv hi
  have hw (w : List (Letter A)) (hw : q*w.length ≤ Fintype.card Q^2) :
      Z-b-1 ≤ ∑ x ∈ (backward A).image (A.preimage F v) w, f x ∧
      ∑ x ∈ (backward A).image (A.preimage F v) w, f x ≤ Z+2 := by
    apply floors hp ((Nat.cast_nonneg _).trans hz) _ (by rwa [(backward_perm A).card])
    rw [← pullback]
    have hl := (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm] : w.length*q ≤ Fintype.card Q^2)
    apply H
    rw [List.length_append,List.length_map,List.length_reverse]
    omega
  have hl := average_lower (backward_perm A) (backwards ho) hq hb hC hn hi hf
    (z := Z-b-1) (fun w h => (hw w h).1)
  have hh := average_upper (backward_perm A) (backwards ho) hq hb hC hn hi hf
    (z := Z+2) (fun w h => (hw w h).2)
  have ha : |(∑ x ∈ A.preimage F v, mean o f (o x)) - Z| ≤ (error b:ℚ) := by
    rw [abs_le]
    unfold error
    push_cast
    constructor <;> linarith only [hl,hh,Nat.cast_nonneg (α := ℚ) b]
  change ∑ x ∈ A.preimage F v, (u (o x):ℚ) = (j:ℚ)
  exact_mod_cast he o _ hi ha

end TruthMines.Results.OrbitReset
