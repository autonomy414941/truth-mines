module

public import TruthMines.Results.StrictStability.Effective
public import TruthMines.Results.StrictStability.Critical
public import TruthMines.Results.StrictStability.Universal

/-!
# Undecidability of strict stability of finite rational matrix families

The input consists of ordinary square matrices of a common positive
dimension. No start state, graph constraint, or auxiliary parameters are
part of the question. The reduction varies only the dimension and the
entries, keeping the number of matrices fixed.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

/-- A primitive recursive map from machine indices to valid, nonempty
lists of square rational matrices. Every image has bounded products,
and strict stability corresponds to halting. -/
theorem halting_reduction_aux :
    ∃ (k : ℕ) (f : ℕ → Table), 0 < k ∧ Primrec f ∧
      ∀ n : ℕ, ∃ (d : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℚ),
        0 < d ∧ f n = table A ∧ ProductBounded A ∧ (StrictlyStable A ↔ halts n) := by
  classical
  obtain ⟨E,I,hE,hI,D,hD⟩ := universal_clock halts_re
  obtain ⟨U,hU,decU,⟨A⟩⟩ := rational_clock
  have : Nonempty U := A.states
  have hn : ∃ n, ¬halts n := by
    by_contra! h
    apply halts_not_computable
    exact ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const _, by
      funext n
      simp [h n]⟩
  obtain ⟨n,hn⟩ := hn
  obtain ⟨_,e,_⟩ := (hD n).mpr hn
  have : Nonempty (Packet D) := ⟨e 0,fun i =>
    ⟨List.replicate (D.speed (e 0) i - 1) false,by simp⟩⟩
  refine ⟨Fintype.card (Packet D),_,Fintype.card_pos,display_primrec D A,fun m =>
    ⟨_,display D A (2^m),Nat.mul_pos (by positivity) (width_pos I U),rfl,
      display_bounded D A (by positivity),?_⟩⟩
  rw [display_iff _ _ (by positivity),hD,not_not]

private theorem critical_iff {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (h : ProductBounded A) :
    jointSpectralRadius A = 1 ↔ ¬StrictlyStable A := by
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  rw [←radius_iff,not_lt]
  exact ⟨fun h => h.ge,fun he => le_antisymm (bounded_radius A h) he⟩

/-- Even on families with uniformly bounded products there is no
semidecision procedure for the critical equality. No behavior is
specified on malformed tables or on product-unbounded families. -/
theorem boundary_not_re_aux :
    ¬ ∃ p : Table → Prop, REPred p ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
      ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, ProductBounded A →
        (p (table A) ↔ jointSpectralRadius A = 1) := by
  rintro ⟨p,hp,h⟩
  obtain ⟨k,f,hk,hf,hr⟩ := halting_reduction_aux
  apply halts_not_computable
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨halts_re,(hp.comp hf.to_comp).of_eq (fun n => ?_)⟩
  obtain ⟨d,A,hd,he,hb,ha⟩ := hr n
  rw [he,h k d hk hd A hb,critical_iff hk hd hb,ha]

/-- The strict joint spectral radius threshold is undecidable, even
with the promise that the family has uniformly bounded products. -/
theorem joint_spectral_radius_undecidable_aux :
    ¬ ∃ test : Table → Bool, Computable test ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
      ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, ProductBounded A →
        (test (table A) = true ↔ jointSpectralRadius A < 1) := by
  rintro ⟨test,ht,h⟩
  have hp : ComputablePred (fun t => test t = true) :=
    ComputablePred.computable_iff.mpr ⟨test,ht,rfl⟩
  refine boundary_not_re_aux ⟨_,hp.not.to_re,fun k d hk hd A hb => ?_⟩
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  rw [h k d hk hd A hb,critical_iff hk hd hb,radius_iff]

/-- No algorithm decides uniform exponential stability under arbitrary
switching for nonempty finite families of rational square matrices. -/
theorem strict_stability_undecidable_aux :
    ¬ ∃ test : Table → Bool, Computable test ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
      ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, test (table A) = true ↔ StrictlyStable A := by
  rintro ⟨test,ht,h⟩
  refine joint_spectral_radius_undecidable_aux ⟨test,ht,fun k d hk hd A _ => ?_⟩
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  rw [h k d hk hd A,radius_iff]

end TruthMines.Results.StrictStability
