module

public import TruthMines.Results.CyclicCover.Orbit

/-! In extension degrees coprime to the original orbit length, vanishing of one
split coordinate implies vanishing of the entire vector. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset Module
noncomputable section

variable {F K C E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Field C] [Algebra F C] [Field E] [Fintype E] [Algebra F E] [Algebra E C] {L : ℕ}

private theorem permutes {m : ℕ} (hm : Nat.Coprime L m) (t : Fin L) :
    ∃ a : ℕ, m * a ≡ t.val [MOD L] := by
  let f : Fin L → Fin L := fun i =>
    ⟨m * i.val % L, Nat.mod_lt _ (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
  have hf : Function.Injective f := by
    intro i j h
    have hh : m * i.val ≡ m * j.val [MOD L] := congrArg Fin.val h
    have he := Nat.ModEq.cancel_left_of_coprime hm hh
    exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans he (Nat.mod_eq_of_lt j.isLt)))
  obtain ⟨i,hi⟩ := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩ |>.2 t
  exact ⟨i.val, (congrArg Fin.val hi).trans (Nat.mod_eq_of_lt t.isLt).symm⟩

theorem descend (hL : finrank F K = L) (b : Basis (Fin L) F K) (φ : K →ₐ[F] C)
    (v : Fin L → E) (hm : Nat.Coprime L (finrank F E))
    (h : (∑ j, φ (b j) * algebraMap E C (v j)) = 0) : ∀ i, v i = 0 := by
  let w := fun j => algebraMap E C (v j)
  have hz (t : Fin L) : orbit b φ w t.val = 0 := by
    obtain ⟨a,ha⟩ := permutes hm t
    have he : orbit b φ w (finrank F E * a) = 0 := by
      have hh := congrArg (shift E a (K := C)) h
      rw [map_sum, map_zero] at hh
      simp only [map_mul, AlgHom.commutes] at hh
      simpa only [orbit, w, shift_apply, map_pow, pow_mul,
        Module.card_eq_pow_finrank (K := F) (V := E)] using hh
    rw [← orbit_mod hL, ← show (finrank F E * a) % L = t.val % L from ha, orbit_mod hL]
    exact he
  intro i
  have hh := orbit_inverse hL b φ w i
  apply (algebraMap E C).injective
  change w i = _
  rw [← hh]
  simp [hz]

end
end TruthMines.Results.CyclicCover
