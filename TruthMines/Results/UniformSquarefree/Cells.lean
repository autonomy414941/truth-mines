module

public import TruthMines.Results.UniformSquarefree.Interpolation
public import TruthMines.Core.NumberTheory.PowerFree.PeriodicCRT

/-! # The maximal residue classes in a polynomial congruence -/

@[expose] public section

open Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def full (f : ℤ[X]) (p k a j : ℕ) :=
  ∀ n : ℕ, n ≡ a [MOD p^j] → p^k ∣ value f n

structure Cell (f : ℤ[X]) (p k a j : ℕ) : Prop where
  level : j ≤ k
  first : a < p^j
  all : full f p k a j
  minimal : ∀ i, full f p k a i → j ≤ i

variable {p k a b j l : ℕ} {f : ℤ[X]}

lemma full.shift {i : ℕ} (h : full f p k a j) (hji : j ≤ i) (hba : b ≡ a [MOD p^i]) :
    full f p k b j := fun n hn => h n (hn.trans (hba.of_dvd (pow_dvd_pow _ hji)))

lemma Cell.sep (ha : Cell f p k a j) (hb : Cell f p k b l)
    (h : b ≡ a [MOD p^j]) : b = a := by
  have he := hb.minimal _ (ha.all.shift le_rfl h)
  exact h.eq_of_lt_of_lt (hb.first.trans_le (Nat.le_of_dvd
    (Nat.zero_lt_of_lt ha.first) (pow_dvd_pow _ he))) ha.first

lemma covering (hp : p.Prime) {n : ℕ} (hn : p^k ∣ value f n) :
    ∃ a j, Cell f p k a j ∧ n ≡ a [MOD p^j] := by
  have hf : full f p k n k := fun _ h => (same_residue f h).mpr hn
  have he : ∃ j, full f p k n j := ⟨k,hf⟩
  let j := Nat.find he
  let a := n % (p^j)
  have ha : a ≡ n [MOD p^j] := Nat.mod_modEq _ _
  refine ⟨a,j,⟨Nat.find_min' he hf,Nat.mod_lt _ (pow_pos hp.pos _),
    (Nat.find_spec he).shift le_rfl ha,?_⟩,ha.symm⟩
  intro i hi
  by_contra! h
  exact Nat.find_min he h (hi.shift h.le ha.symm)

def cells (f : ℤ[X]) (p k : ℕ) :=
  (range (p^k)).filter (fun a => ∃ j, Cell f p k a j)

lemma mem_cells (hp : p.Prime) : a ∈ cells f p k ↔ ∃ j, Cell f p k a j := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨i,hi⟩
  exact mem_filter.mpr ⟨mem_range.mpr (hi.first.trans_le (pow_le_pow_right₀
    hp.one_le hi.level)),i,hi⟩

end UniformSquarefree
