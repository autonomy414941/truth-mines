module

public import TruthMines.Results.BlackwellInterleave.Plan
public import TruthMines.Results.BlackwellSharp.Uncertainty

/-!
# Packets and their profiles

Run the same decision tree on each coordinate of a packet. Even
after fixing a profile, one global log-probability penalty per
terminal suffices for the whole packet.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

open Sharp
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y I : Type} [Fintype Ω] [Fintype X] [Fintype Y]
  {x : Ω → X} {y : Ω → Y} {c : Ω → ℝ}

theorem Robust.zero (hj : Joint x y) : Robust x y (fun _ ↦ 0) := by
  intro W _ _ e he
  have hh : Joint (x ∘ e) (y ∘ e) := hj.comp he
  apply (Profit.zero hh).mono
  rw [avg_net,Function.comp_def,avg_const]
  linarith [avg_nonneg (dropAt_nonneg x he),avg_nonneg (dropAt_nonneg y he)]

omit [Fintype Ω] [Fintype X] in
private theorem same_head (x : Ω → X) (n : ℕ) :
    Same (Fin.consEquiv (fun _ : Fin (n+1) ↦ Ω)).symm (block (n+1) x)
      (Prod.map x (block n x)) := by
  apply Same.symm
  rintro ⟨w,a⟩ ⟨v,b⟩
  simp only [Prod.map_apply,Prod.mk.injEq,block,funext_iff,Function.comp_apply,
    Fin.forall_fin_succ]
  simp

def score (n : ℕ) (c : Ω → ℝ) (w : Word Ω n) := ∑ i, c (w i)

theorem Plan.packet (h : Plan x y c) (n : ℕ) :
    Robust (block n x) (block n y) (score n c) := by
  induction n with
  | zero =>
    have hj : Joint (block 0 x) (block 0 y) := fun _ _ _ ↦ Subsingleton.elim _ _
    rw [show score 0 c = fun _ ↦ 0 by funext w; simp [score]]
    exact Robust.zero hj
  | succ n ih =>
    apply Robust.relabel (h ih) (same_head _ n) (same_head _ n)
    intro w
    rw [score,Fin.sum_univ_succ]
    rfl

theorem Robust.profile (h : Robust x y c) (f : Ω → I) (i : I)
    [Nonempty {w // f w = i}] :
    Profit (piece f i x) (piece f i y)
      (avg (piece f i c) - 2 * (log (mass Ω) - log (mass {w // f w = i}))) := by
  let e : {w // f w = i} → Ω := Subtype.val
  apply (h e Subtype.val_injective).mono
  rw [avg_net]
  change avg (c ∘ e) - _ ≤ _
  linarith [dropAt_bound x e,dropAt_bound y e]

theorem log_cost (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, 2 * log (mass (Fin (n+1))) ≤ n * p := by
  have hh : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ ↦ (n:ℝ)) (by intro n; linarith)
      tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (isLittleO_log_id_atTop.def (show 0 < p/4 by positivity)),
    eventually_ge_atTop 1] with n hn hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hm
  rw [Real.norm_eq_abs,id,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at hn
  simp only [mass,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  nlinarith [le_abs_self (log ((n:ℝ)+1))]

end TruthMines.BMC.Corner.Interleave
