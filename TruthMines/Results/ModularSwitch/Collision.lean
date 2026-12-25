module

public import TruthMines.Results.ModularSwitch.Layer

/-!
# Collisions in the top prime-power component
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {t s p a c m : ℕ}

def contribution (C : Bank t s m) (i : Fin s) (S : Point t) : ℕ :=
  C.table i (C.shift i + ∑ j ∈ S, C.weight i j)

/-- The indicator of a collision has the same degree bound as a
single test of the sum, by using the two banks with opposite signs. -/
theorem collision_degree [Fact p.Prime] (a : ℕ) (B B' : Bank t s (p^c)) :
    (degree t (ZMod p)).mem (cost (p^a) (p^c))
      (fun S => if (B.total S : ZMod (p^a)) = B'.total S then 1 else 0) := by
  let v : Fin s ⊕ Fin s → Point t → ZMod (p^a) := Sum.elim
    (fun i S => (contribution B i S : ZMod (p^a)))
    (fun i S => -(contribution B' i S : ZMod (p^a)))
  have hv (i : Fin s ⊕ Fin s) (g : ZMod (p^a) → ZMod p) :
      (degree t (ZMod p)).mem (p^c-1) (fun S => g (v i S)) := by
    cases i with
    | inl j =>
      exact affine_table (B.weight j) (B.shift j) (fun u => g ((B.table j u:ℕ) : ZMod (p^a)))
    | inr j =>
      exact affine_table (B'.weight j) (B'.shift j)
        (fun u => g (-((B'.table j u:ℕ) : ZMod (p^a))))
  have he (S : Point t) : ∑ i, v i S = (B.total S : ZMod (p^a)) - B'.total S := by
    rw [Fintype.sum_sum_type]
    simp [v, Bank.total, contribution, sub_eq_add_neg]
  have h := (degree t (ZMod p)).residue_affine (w := v) (s := univ) (d := p^c-1)
    (p := p) (a := a) (fun i _ => hv i) 0 (fun z => if z = 0 then 1 else 0)
  simpa only [cost, zero_add, he, sub_eq_zero] using h

theorem cost_lt (P M : ℕ) (hp : 0 < P) (hm : 0 < M) : cost P M < P*M := by
  unfold cost
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le M 1))
    (Nat.mul_lt_mul_of_pos_right (by omega) hm)

theorem collision [Fact p.Prime] (a : ℕ) {B B' : Bank t s (p^c)}
    (ht : t = copies (p^a) (p^c)) (h0 : B.total ∅ = B'.total ∅) :
    ∃ S : Point t, S.card = p^a*p^c ∧ (B.total S : ZMod (p^a)) = B'.total S := by
  have hJ : p^a*p^c = p^(a+c) := (pow_add _ _ _).symm
  have hp := (Fact.out : Nat.Prime p).pos
  obtain ⟨S, hs, he⟩ := exists_on_layer hJ ht
    (cost_lt _ _ (Nat.pow_pos hp) (Nat.pow_pos hp)) (collision_degree a B B') (by simp [h0])
  exact ⟨S, hs, by simpa using he⟩


end TruthMines.Results.ModularSwitch
