module

public import TruthMines.Results.BlackwellCorner.Products

/-!
# Recovering the rate per source symbol

The final incomplete block is filled with independent samples. The
resulting word is uniform by a change of coordinates, so the sampling
lemma fixes the fill without increasing average error.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Blocks

variable {n d m k : ℕ} (e : Fin n ⊕ Fin d ≃ Fin m × Fin k)

def join (Ω : Type) : Word Ω n × Word Ω d ≃ Word (Word Ω k) m where
  toFun w := fun i j ↦ Sum.elim w.1 w.2 (e.symm (i,j))
  invFun v := (fun i ↦ Function.uncurry v (e (.inl i)),fun j ↦ Function.uncurry v (e (.inr j)))
  left_inv w := by ext i <;> simp [Function.uncurry]
  right_inv v := by
    funext i j
    dsimp only
    generalize h : e.symm (i,j) = q
    have hh := e.symm_apply_eq.mp h
    cases q with
    | inl l => change Function.uncurry v (e (.inl l)) = _; rw [← hh]; rfl
    | inr l => change Function.uncurry v (e (.inr l)) = _; rw [← hh]; rfl

variable {Ω X Y : Type} [Fintype Ω] [Nonempty Ω]

omit [Fintype Ω] [Nonempty Ω] in
private theorem view (x : Ω → X) (w : Word Ω n) (z : Word Ω d) :
    join e X (block n x w, block d x z) =
      block m (block k x) (join e Ω (w,z)) := by
  funext i j
  change Sum.elim (x ∘ w) (x ∘ z) (e.symm (i,j)) = x (Sum.elim w z (e.symm (i,j)))
  cases e.symm (i,j) <;> rfl

theorem pad {x : Ω → X} {y : Ω → Y} {L R : Labels} {l : ℕ} {ε δ : ℝ} (hd : 0 < δ)
    (h : Batch (block m (block k x)) (block m (block k y)) id id L R l ε)
    (he : n ≤ m*k) : Batch (block n x) (block n y) id id L R l (ε+δ) := by
  let e := Fintype.equivOfCardEq (α := Fin n ⊕ Fin (m*k-n)) (β := Fin m × Fin k)
    (by simp [Nat.add_sub_of_le he])
  apply h.simulate (uniform_equiv (join e Ω)) (bad := fun _ ↦ False)
    (by simpa using hd.le)
    (fun z a ↦ join e X (a,block _ x z)) (fun z a ↦ join e Y (a,block _ y z))
    (fun _ z ↦ ((join e Ω).symm z).1) (fun _ z ↦ ((join e Ω).symm z).1)
  · exact view e x
  · exact view e y
  all_goals intro w z _; simp

end Blocks

variable {Ω X Y : Type} [Fintype Ω] [Nonempty Ω]
  {P : Point} {x : Ω → X} {y : Ω → Y} {t r s : ℝ} {k : ℕ}

theorem Gain.unblock (h : Gain P (block k x) (block k y) t r s) (hk : 0 < k) :
    Gain P x y (t/k) (r/k) (s/k) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have j : Simulates (fun n ↦ block n x) (fun n ↦ block n y)
      (fun _ ↦ id) (fun _ ↦ id)
      (fun m ↦ block m (block k x)) (fun m ↦ block m (block k y))
      (fun _ ↦ id) (fun _ ↦ id) (1 / (k : ℝ)) := by
    intro ε hε
    filter_upwards with n
    intro L R l δ m hm
    apply Blocks.pad hε hm
    have he : (n : ℝ) / k ≤ m := by
      simpa [m, div_eq_mul_inv] using (Nat.le_ceil ((n : ℝ) * (1 / (k : ℝ))))
    exact_mod_cast (div_le_iff₀ hp).mp he
  unfold Gain at h
  rw [avg_logCount_block,avg_logCount_block] at h
  have hh := Deal.sim h (one_div_pos.mpr hp) j
  simp only [mul_sub, ← mul_assoc, one_div, inv_mul_cancel₀ hp.ne', one_mul, inv_mul_eq_div] at hh
  exact hh

end TruthMines.BMC.Corner
