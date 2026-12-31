module

public import TruthMines.Results.SyncTrace.Histories

/-!
# Worst-case separation on a source with a common suffix
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}
variable {S X Y : ℝ} {p : Parameter}

lemma source_gap (h : Horizon p n R S) (hx : Pairing x y (localLength n) d)
    (hd : d ≤ n) :
    ∃ (a : ℝ) (r : ℕ) (U : Mark) (z : ℂ), 0 < a ∧ r ≤ R ∧ Live a (angular S) r U ∧
      Disk a (angular S) 1 z ∧ exp (-(S^131)) ≤ ‖totalMark z U x-totalMark z U y‖ := by
  obtain ⟨X,⟨ht,hu,r,hr,U,v,hU,hv,hv',hg⟩,hl⟩ := h.reach hx
  have hh : X ≤ 40*S := by linarith [h.pos]
  have hw := Disk.of_phase (exp_pos _) ((h.small ht).trans (by norm_num)) hv hv'
    (h.angular_ok ht le_rfl (by linarith [h.pos]))
  refine ⟨_,_,_,_,exp_pos _,h.rank_le ht hh hr,hU,hw,?_⟩
  rw [hx.total,norm_mul,norm_pow,norm_damped v hv,← exp_nat_mul]
  have hE := h.loss_upper ht hh
  have hE' : 1 ≤ loss S X := by linarith [h.loss_lower ht,h.loss_large]
  have hp : (d:ℝ)*exp (-X) ≤ 1 := by
    have hu : (d:ℝ) ≤ ↑(n^19:ℕ) := by
      exact_mod_cast hd.trans (Nat.le_self_pow (by decide : 19 ≠ 0) n)
    linarith only [mul_le_mul_of_nonneg_right hu (exp_pos (-X)).le,h.phase_near hl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith

lemma reads_append (C : Emission) (x y : Bits) (f : Test) :
    (reads C (x++y)).E f = (reads C x).E (fun u => (reads C y).E fun w => f (u++w)) := by
  induction x generalizing f with
  | nil => simp [reads]
  | cons b x ih =>
    rw [List.cons_append,reads_cons,reads_cons]
    simp_rw [ih,List.append_assoc]

lemma cm_join (C : Emission) (x y : Bits) (f : Signal) :
    cm (reads C (x++y)) f = cm (reads C x) (fun u => cm (reads C y) (fun w => f (u++w))) := by
  apply Complex.ext <;> simp only [cm,reads_append]

lemma common_suffix (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    ∃ (w : Bits) (d : ℕ), d ≤ n ∧ Pairing (x++w) (y++w) (localLength n) d := by
  obtain ⟨d,hd,hs⟩ := split_exists hx hy hne
  have hl : n ≤ localLength n := (Nat.le_self_pow (by decide : 40 ≠ 0) n).trans
    (Nat.le_add_right _ _)
  let w : Bits := List.replicate (localLength n - n) 0
  refine ⟨w,d,hd.le,?_,?_,hd.trans_le hl,hs.padded (by omega) (by omega) w⟩ <;>
    simp [w,hx,hy,Nat.add_sub_of_le hl]

end

end TruthMines.Results.SyncTrace
