module

public import TruthMines.Results.UniformSquarefree.CellCount

/-! # A disjoint residue class decomposition for prime powers -/

@[expose] public section

open Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def Classes (f : ℤ[X]) (q B : ℕ) :=
  ∃ (ι : Type) (_ : Fintype ι) (r d : ι → ℕ), Fintype.card ι ≤ B ∧
    (∀ i, d i ∣ q) ∧ ∀ n : ℕ, congruence f q n =
      ∑ i, if n ≡ r i [MOD d i] then (1 : ℝ) else 0

lemma Cell.unique {p k a b j l n : ℕ} {f : ℤ[X]} (ha : Cell f p k a j)
    (hb : Cell f p k b l) (hna : n ≡ a [MOD p^j]) (hnb : n ≡ b [MOD p^l]) :
    b = a := by
  rcases le_total j l with h|h
  · exact ha.sep hb ((hnb.of_dvd (pow_dvd_pow _ h)).symm.trans hna)
  · exact (hb.sep ha ((hna.of_dvd (pow_dvd_pow _ h)).symm.trans hnb)).symm

lemma prime_classes (f : ℤ[X]) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Classes f (p^k) (f.natDegree + 1) := by
  let s := cells f p k
  choose j hj using fun i : s => (mem_cells hp).mp i.property
  refine ⟨s,inferInstance,Subtype.val,fun i => p^(j i),?_,
    fun i => pow_dvd_pow _ (hj i).level,?_⟩
  · simpa only [Fintype.card_coe] using cells_bound hp k f
  intro n
  unfold congruence
  split_ifs with h
  · obtain ⟨a,i,ha,hn⟩ := covering hp h
    let x : s := ⟨a,(mem_cells hp).mpr ⟨i,ha⟩⟩
    rw [sum_eq_single x]
    · exact (ite_eq_left (hn.of_dvd (pow_dvd_pow _ ((hj x).minimal i ha.all)))).symm
    · intro y _ hy
      exact ite_eq_right fun he => hy (Subtype.ext (ha.unique (hj y) hn he))
    · simp
  · exact (sum_eq_zero (fun y _ => ite_eq_right fun he => h ((hj y).all _ he))).symm

end UniformSquarefree
