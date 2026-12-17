module

public import TruthMines.SpinResonance.Hamiltonian
public import TruthMines.SpinResonance.Restriction

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

def site (N : ℕ) (i : ℤ) : Sites N :=
  ⟨i.toNat % (N+2), Nat.mod_lt _ (by omega)⟩

theorem site_index {i : ℤ} (ha : 0 ≤ i) (hb : i ≤ N+1) : ((site N i).val : ℤ) = i := by
  simp only [site, Nat.mod_eq_of_lt (by omega : i.toNat < N + 2)]
  omega

def magnon (N : ℕ) (i : ℤ) : Spin N := ket {site N i}

@[simp] theorem magnon_norm (N : ℕ) (i : ℤ) : ‖magnon N i‖ = 1 := ket_norm _

theorem swap_magnon (j : Bonds N) (i : Sites N) :
    swapOp j (ket {i}) = ket {exchange j i} := by
  rw [swap_ket]
  simp [permute]

private theorem exchange_sum (a b : Bonds N) (i : Sites N)
    (ha : i = a.succ) (hb : i = b.castSucc) :
    (∑ j : Bonds N, (ket {i} - swapOp j (ket {i}))) =
      (ket {i} - ket {a.castSucc}) + (ket {i} - ket {b.succ}) := by
  have hn : a ≠ b := by
    have := congrArg Fin.val (ha.symm.trans hb)
    simp only [Fin.val_succ, Fin.val_castSucc] at this
    intro he
    subst b
    omega
  have h₁ : exchange a i = a.castSucc := by rw [ha, exchange, Equiv.swap_apply_right]
  have h₂ : exchange b i = b.succ := by rw [hb, exchange, Equiv.swap_apply_left]
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset (Bonds N))) ?_,
    Finset.sum_pair hn, swap_magnon, swap_magnon, h₁, h₂]
  intro j _ hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have hn₁ : i ≠ j.castSucc := by
    rw [hb]
    exact fun h => hj.2 (Fin.castSucc_injective _ h.symm)
  have hn₂ : i ≠ j.succ := by
    rw [ha]
    exact fun h => hj.1 (Fin.succ_injective _ h.symm)
  rw [swap_magnon, exchange, Equiv.swap_apply_of_ne_of_ne hn₁ hn₂, sub_self]

def fields (N : ℕ) (ω : ℤ → ℝ) (i : Sites N) : ℝ := ω i.val

/-- Derivation of the local three-term relation directly from the
many-spin Hamiltonian, with the two physical boundaries kept outside. -/
theorem magnon_column {i : ℤ} (ha : 1 ≤ i) (hb : i ≤ N) (ω : ℤ → ℝ) :
    JacobiAt (xxz (fields N ω)) (magnon N) ω i := by
  let a : Bonds N := ⟨(i-1).toNat, by omega⟩
  let b : Bonds N := ⟨i.toNat, by omega⟩
  have hi := site_index (N:=N) (i:=i) (by omega) (by omega)
  have he₁ : site N i = a.succ := by
    apply Fin.ext
    rw [Fin.val_succ]
    dsimp [a]
    omega
  have he₂ : site N i = b.castSucc := by
    apply Fin.ext
    rw [Fin.val_castSucc]
    dsimp [b]
    omega
  have h₁ : site N (i-1) = a.castSucc := by
    have := site_index (N:=N) (i:=i-1) (by omega) (by omega)
    apply Fin.ext
    rw [Fin.val_castSucc]
    dsimp [a]
    omega
  have h₂ : site N (i+1) = b.succ := by
    have := site_index (N:=N) (i:=i+1) (by omega) (by omega)
    apply Fin.ext
    rw [Fin.val_succ]
    dsimp [b]
    omega
  unfold JacobiAt magnon
  rw [xxz_action, diagonal_ket, exchange_sum a b _ he₁ he₂, Finset.sum_singleton, h₁, h₂,
    fields, hi]
  module

end TruthMines.SpinResonance
