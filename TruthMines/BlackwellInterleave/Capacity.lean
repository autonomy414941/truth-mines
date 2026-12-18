module

public import TruthMines.BlackwellInterleave.Rates
public import TruthMines.BlackwellConverse.Capacity

/-!
# Symmetric capacity at least 0.6331358 bits per use

The code has two independent uniform messages. Pad to the chosen
common length, enumerate each message set, and use the exact same
notion of achievability as in the exponential converse.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Filter Real Corner Corner.Interleave
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {A B : Type} {k n : ℕ} {f : A → B → B} {g : A → B → A}

private theorem lengthen (h : Talk k f g) (hk : k ≤ n) : Talk n f g := by
  induction hk with
  | refl => exact h
  | step _ ih =>
    exact Talk.send (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ f) (fun _ ↦ g) (fun _ ↦ ih)

private theorem enumerate [Fintype A] [Fintype B] {ε : ℝ} (h : Talk n f g)
    (he : error f g ≤ ε) :
    let a := Fintype.card A
    let b := Fintype.card B
    ∃ (l : Fin a → Fin b → Fin b) (r : Fin a → Fin b → Fin a),
      Talk n l r ∧ error l r ≤ ε := by
  let u := (Fintype.equivFin A).symm
  let v := (Fintype.equivFin B).symm
  have ht := (h.pre u v).post (fun _ ↦ v.symm) (fun _ ↦ u.symm)
  refine ⟨_,_,ht,le_trans (le_of_eq ?_) he⟩
  apply avg_equiv u
  intro i
  apply avg_equiv v
  intro j
  simp [Equiv.symm_apply_eq]

/-- Every sufficiently long block admits independent uniform
messages of rate at least 0.6331358 − ε and joint error at most ε. -/
theorem interleaving_codes (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (0.6331358 - ε) * n * log 2 ≤ log a ∧ (0.6331358 - ε) * n * log 2 ≤ log b ∧
      ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
        Talk n f g ∧ error f g ≤ ε := by
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ' : δ ≤ 1/2 := min_le_right ..
  have hr : (0.6331358-ε)*log 2 < (1-δ)*target := by
    rw [target,← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [show δ ≤ ε/2 from min_le_left ..]) ln2_pos
  filter_upwards [(Interleave.rates.scale (show 0 < 1-δ by linarith))
    1 (by linarith) _ hr _ hr ε hε] with n hn
  obtain ⟨L,R,k,f,g,hL,hR,hk,ht,he⟩ := hn
  rw [mul_one] at hk
  rw [mul_comm (0.6331358-ε),mul_assoc]
  exact ⟨_,_,Fintype.card_pos (α := L.type),Fintype.card_pos (α := R.type),
    hL,hR,enumerate (lengthen ht (Nat.cast_le.mp hk)) he⟩

/-- Symmetric capacity of Blackwell's binary multiplying channel, in bits per use. -/
theorem le_symmetricCapacity : 0.6331358 ≤ symmetricCapacity := by
  apply le_csSup (s := {r | SymmetricAchievable r})
    (show BddAbove {r | SymmetricAchievable r} from ⟨0.639083,fun _ h ↦ SymmetricAchievable.le h⟩)
  intro ε hε N
  obtain ⟨n,hn,a,b,h⟩ := ((eventually_ge_atTop N).and (interleaving_codes ε hε)).exists
  exact ⟨n,a,b,hn,h⟩

end TruthMines.BMC
