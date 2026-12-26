module

public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LogData

/-!
# Kummer translations fixing the cyclotomic tower

The finite-level simultaneous openness theorem applies uniformly in the
level. Compactness gives a *single* automorphism for the whole tower,
with a prescribed integer vector of translations up to a common factor.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence PadicLogarithms

variable {K : IntermediateField ℚ ℂ} [NumberField K] {I : Type*} [Fintype I]

theorem kummer_tower (L : LogData K I)
    (hi : ∀ a : I → ℤ, ∏ i, L.alpha i ^ a i = 1 → a = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ b : I → ℕ, ∃ s : GK K,
      (∀ n : ℕ, modCyc (2^n) s.val = 1) ∧
      ∀ (n : ℕ) (i : I), L.kum (2^n) s i = ((D * b i : ℕ) : ZMod (2^n)) := by
  obtain ⟨D, hd, E, -, h⟩ := L.exists_gal hi
  refine ⟨D, hd, fun b => ?_⟩
  let S (n : ℕ) : Set (GK K) :=
    {s | modCyc (2^n) s.val = 1} ∩
    {s | L.kum (2^n) s = fun i => ((D * b i : ℕ) : ZMod (2^n))}
  have nonempty (n) : (S n).Nonempty := by
    obtain ⟨s, hk, hc⟩ := h (2^n) (by positivity) (fun i => b i) 1
    refine ⟨s, hc.trans (one_pow _), ?_⟩
    change L.kum _ _ = _
    rw [hk]
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul]
  have closed (n) : IsClosed (S n) := by
    exact (((isLocallyConstant_modCyc _).isClosed_fiber 1).preimage
      continuous_subtype_val).inter ((L.isLocallyConstant_kum _).isClosed_fiber _)
  have step (n) : S (n+1) ⊆ S n := by
    rintro s ⟨hc, hk⟩
    change modCyc _ _ = 1 at hc
    change L.kum _ _ = _ at hk
    have d : 2^n ∣ (2:ℕ)^(n+1) := pow_dvd_pow _ (by omega)
    constructor
    · apply Units.ext
      rw [← cast_modCyc d, hc, Units.val_one, Units.val_one, ZMod.cast_one d]
    · funext i
      rw [← L.cast_kum d, hk, ZMod.cast_natCast d]
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S step nonempty (closed 0).isCompact closed
  have h' := Set.mem_iInter.mp hs
  exact ⟨s, fun n => (h' n).1, fun n i => congrFun (h' n).2 i⟩

end TruthMines.Results.DeligneEulerSums
