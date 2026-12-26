module

public import TruthMines.Results.CyclicTripleBasis.Shorten

/-! # Exact covering with a fixed set of row offsets

The row moduli have the form P + D rᵢ with P = 1 modulo D. Multiplying
a target in row i by one minus its modulus clears all denominators at
once, so existence of an integer representative is immediate. The
correction to a carry of size P is independent of P.
-/

@[expose] public section

open Matrix

namespace TruthMines.Results.CyclicTripleBasis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def FitsBox (M : Matrix ι ι ℤ) (m : ι → ℕ) (W : ℕ) :=
  ∀ y : ι → ℤ, ∃ u : ι → Fin W,
    ∀ j, (m j : ℤ) ∣ (M *ᵥ (signed ∘ u)) j - y j

lemma box_bound (M : Matrix ι ι ℤ) (r : ι → ℕ) (D : ℕ) (hd : M.det ∣ (D : ℤ)) :
    ∃ B : ℕ, ∀ P W : ℕ, D ∣ P - 1 → B < P → P + B < W →
      FitsBox M (fun j => P + D * r j) W := by
  obtain ⟨d, hd⟩ := hd
  let c (i : ι) := M.adjugate *ᵥ (fun j => d * r j * M j i)
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => cost (c i)).bddAbove
  refine ⟨b.toNat, ?_⟩
  intro P W hp hB hW y
  let m (j : ι) := P + D * r j
  let F (x : ι → ℤ) := ∀ j, (m j : ℤ) ∣ (M *ᵥ x) j - y j
  have hf : ∃ x, F x := by
    obtain ⟨k, hk⟩ := hp
    have hh : (P : ℤ) = 1 + (D : ℤ) * k := by omega
    refine ⟨M.adjugate *ᵥ (fun j => -d * (k + (r j : ℤ)) * y j), ?_⟩
    intro j
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    refine ⟨-y j, ?_⟩
    unfold m
    push_cast
    rw [hh, hd]
    ring
  have hmove (i : ι) : ∃ c : ι → ℤ, cost c ≤ b.toNat ∧
      ∀ x, F x → ∀ e : ℤ, F (x - e • (Pi.single i (P : ℤ) + c)) := by
    refine ⟨c i, (show cost (c i) ≤ b from hb ⟨i, rfl⟩).trans (Int.self_le_toNat _), ?_⟩
    intro x hx e j
    have hc : (M *ᵥ (Pi.single i (P : ℤ) + c i)) j = m j * M j i := by
      unfold c m
      rw [mulVec_add, mulVec_single, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Nat.cast_add, Nat.cast_mul, hd]
      ring
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc, sub_right_comm]
    exact dvd_sub (hx j) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨x, hx, hs⟩ := small_digits P b.toNat hB F hf hmove
  choose u hu using fun i => signed_range (W := W) (x := x i)
    ((hs i).trans_lt (by exact_mod_cast hW))
  exact ⟨u, by rw [show signed ∘ u = x from funext hu]; exact hx⟩

end TruthMines.Results.CyclicTripleBasis
