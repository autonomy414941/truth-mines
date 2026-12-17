module

public import TruthMines.SpinResonance.Vacuum
public import TruthMines.SpinResonance.Distant

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

variable {J : Type*} {w : Sites N → ℝ}

/-- Complete commuting binary conserved observables. The last condition
says that joint eigenspaces have complex dimension at most one. -/
structure Labels (w : Sites N → ℝ) (J : Type*) where
  bit : J → Bit (xxz w)
  linear : ∀ j (a : ℂ) (u : Spin N), (bit j).P (a • u) = a • (bit j).P u
  compatible : Compatible bit
  complete : ∀ u v : Spin N, u ≠ 0 →
    (∀ i, ((bit i).P u = 0 ∧ (bit i).P v = 0) ∨
      ((bit i).P u = u ∧ (bit i).P v = v)) → ∃ z : ℂ, v = z • u

theorem vacuum_ne (N : ℕ) : vacuum N ≠ 0 := by
  intro h
  have he := ket_norm (∅ : Config N)
  rw [← vacuum,h,norm_zero] at he
  norm_num at he

namespace Labels
variable (L : Labels w J)

theorem vacuum_bit (hs : PolarizedSimple w) (i : J) :
    (L.bit i).P (vacuum N) = 0 ∨ (L.bit i).P (vacuum N) = vacuum N := by
  let P := (L.bit i).P
  obtain ⟨z,hz⟩ := hs (P (vacuum N)) (by
    unfold P
    rw [← Bit.conserved, vacuum_energy, map_smul])
  have he : z • (z • vacuum N) = z • vacuum N := by
    calc z • (z • vacuum N) = z • P (vacuum N) := by rw [hz]
      _ = P (P (vacuum N)) := by rw [← L.linear, hz]
      _ = P (vacuum N) := Bit.twice _ _
      _ = z • vacuum N := hz
  rw [smul_smul] at he
  have h : z * z = z := smul_left_injective ℂ (vacuum_ne N) he
  change P (vacuum N) = 0 ∨ P (vacuum N) = vacuum N
  rw [hz]
  rcases mul_eq_zero.mp (show z * (z-1) = 0 by rw [mul_sub,h,mul_one,sub_self]) with h₀ | h₁
  · left; simp [h₀]
  · right; simp [sub_eq_zero.mp h₁]

/-- Orient each projection so that the reference state has label zero. -/
def centered (i : J) : Bit (xxz w) := by
  classical
  exact if (L.bit i).P (vacuum N) = 0 then L.bit i else (L.bit i).complement

theorem centered_compatible : Compatible L.centered := by
  intro i j u
  unfold centered
  split_ifs <;> simp only [Bit.complement, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, L.compatible i j u]
  abel

theorem centered_zero (hs : PolarizedSimple w) (i : J) :
    (L.centered i).P (vacuum N) = 0 := by
  unfold centered
  split
  next h => exact h
  next h => simp [Bit.complement, (L.vacuum_bit hs i).resolve_left h]

theorem detected (hs : PolarizedSimple w) (p : ℤ) :
    Detected L.centered (magnon N p) := by
  intro v hv
  have h : ∀ i, ((L.bit i).P (vacuum N) = 0 ∧ (L.bit i).P v = 0) ∨
      ((L.bit i).P (vacuum N) = vacuum N ∧ (L.bit i).P v = v) := by
    intro i
    have hh := hv i
    unfold centered at hh
    split at hh
    next he => exact Or.inl ⟨he,hh⟩
    next he =>
      exact Or.inr ⟨(L.vacuum_bit hs i).resolve_left he,
        (sub_eq_zero.mp (show v - (L.bit i).P v = 0 from hh)).symm⟩
  obtain ⟨z,rfl⟩ := L.complete _ _ (vacuum_ne N) h
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t = ∅ <;> simp [vacuum,magnon,ht]

end Labels

end TruthMines.SpinResonance
