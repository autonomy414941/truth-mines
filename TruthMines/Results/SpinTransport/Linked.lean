module

public import TruthMines.Results.SpinTransport.Local

/-!
# Comparing words in different volumes

`Linked` records two realizations of the same (possibly noncommutative)
spin word on equal-length intervals. Padding the intervals with identities
makes their normalized traces agree exactly.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

inductive Linked (n n' p p' m : ℕ) : ℕ → Chain n → Chain n' → Prop
  | atom (a : Axis) (i : ℕ) (hi : i < m) :
      Linked n n' p p' m 1 (spin n a (p+i)) (spin n' a (p'+i))
  | join {k l A B C D} : Linked n n' p p' m k A B → Linked n n' p p' m l C D →
      Linked n n' p p' m (k+l) (A*C) (B*D)

variable {n n' p p' m k : ℕ} {A : Chain n} {B : Chain n'}

theorem Linked.units (h : Linked n n' p p' m k A B) : Aᴴ * A = 1 ∧ Bᴴ * B = 1 := by
  induction h with
  | atom => exact ⟨spin_unit ..,spin_unit ..⟩
  | @join _ _ A B C D _ _ ih ih' =>
    rw [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc Cᴴ Aᴴ A, Matrix.mul_assoc Dᴴ Bᴴ B,
      ih.1, ih.2, mul_one, mul_one]
    exact ih'

theorem Linked.grow (h : Linked n n' (p+1) (p'+1) m k A B) :
    Linked n n' p p' (m+2) k A B := by
  induction h with
  | atom a i hi =>
    rw [Nat.add_assoc p, Nat.add_assoc p']
    exact .atom _ _ (by omega)
  | join _ _ ih ih' => exact .join ih ih'

private def pad (p m : ℕ) (f : ℕ → Op (Fin 2)) (i : ℕ) : Op (Fin 2) :=
  if p ≤ i ∧ i < p+m then f (i-p) else 1

private lemma pad_atom (a : Axis) {i : ℕ} (hi : i < m) (p : ℕ) :
    letter a (p+i) = pad p m (letter a i) := by
  funext j
  unfold pad letter
  split_ifs <;> first | rfl | omega

private lemma pad_mul (p m : ℕ) (f g : ℕ → Op (Fin 2)) :
    (fun i => pad p m f i * pad p m g i) = pad p m (fun i => f i * g i) := by
  funext i
  unfold pad
  split <;> simp

private lemma padding (h : Linked n n' p p' m k A B) :
    ∃ f, A = word n (pad p m f) ∧ B = word n' (pad p' m f) := by
  induction h with
  | atom a i hi => exact ⟨letter a i, by rw [spin, pad_atom a hi], by rw [spin, pad_atom a hi]⟩
  | join _ _ ih ih' =>
    obtain ⟨f,rfl,rfl⟩ := ih
    obtain ⟨g,rfl,rfl⟩ := ih'
    exact ⟨fun i => f i * g i, by rw [word_mul, pad_mul], by rw [word_mul, pad_mul]⟩

private lemma pad_trace (h : p+m ≤ n) (f : ℕ → Op (Fin 2)) :
    (word n (pad p m f)).trace / (Fintype.card (Fin n → Fin 2) : ℂ) =
    ∏ i ∈ range m, (f i).trace / (2:ℂ) := by
  let g (i : ℕ) := (pad p m f i).trace / 2
  have he (i : ℕ) (hi : i < p ∨ p+m ≤ i) : g i = 1 := by
    simp [g, pad, show ¬(p ≤ i ∧ i < p+m) by omega]
  have he' : (word n (pad p m f)).trace / (Fintype.card (Fin n → Fin 2) : ℂ) =
      ∏ i ∈ range n, g i := by
    rw [word_trace, ← Fin.prod_univ_eq_prod_range]
    simp [g, prod_div_distrib]
  rw [he', ← prod_range_mul_prod_Ico _ h,
    ← prod_range_mul_prod_Ico _ (show p ≤ p+m by omega),
    prod_eq_one (s := range p) (fun i hi => he i (.inl (mem_range.mp hi))),
    prod_eq_one (s := Ico (p+m) n) (fun i hi => he i (.inr (mem_Ico.mp hi).1)),
    one_mul, mul_one, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp [g, pad, this]

theorem Linked.initial (h : Linked n n' p p' m k A B) (hn : p+m ≤ n)
    (hn' : p'+m ≤ n') (a : Axis) {j : ℕ} (hj : j < m) :
    pair A (spin n a (p+j)) = pair B (spin n' a (p'+j)) := by
  obtain ⟨f,hf,hg⟩ := padding ((Linked.atom a j hj).join h)
  have he := (pad_trace hn f).trans (pad_trace hn' f).symm
  rw [← hf, ← hg] at he
  rw [pair_swap, pair_swap B]
  simpa only [pair, TruthMines.Core.LinearAlgebra.hsInner, spin_adj, Complex.div_natCast_re] using
    congrArg Complex.re he

theorem Linked.outside (h : Linked n n' p p' m k A B) (a : Axis) {j : ℕ} (hj : j < n)
    (ho : j < p ∨ p+m ≤ j) : pair A (spin n a j) = 0 := by
  obtain ⟨f,rfl,_⟩ := padding h
  apply word_orth hj
  simp [pad, letter, show ¬ (p ≤ j ∧ j < p+m) by omega, pauli_tr]

end TruthMines.Results.SpinTransport
