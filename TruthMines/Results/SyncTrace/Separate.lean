module

public import TruthMines.Results.SyncTrace.Cost

/-!
# Bounded tests for each pair of input words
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

def tolerance (S : ℝ) := exp (-(3*S^131))

lemma real_gap (h : Horizon p n R S) (hP : ∀ u, 0 < P.mass u → u.length ≤ N)
    (hQ : ∀ u, 0 < Q.mass u → u.length ≤ N)
    (hf : ∀ u : Bits, u.length ≤ N → ‖f u‖ ≤ exp (S^16))
    (hgap : exp (-(S^131)) ≤ ‖cm P f - cm Q f‖) :
    ∃ T : Test, bounded T ∧ 2*tolerance S ≤ |P.E T-Q.E T| := by
  obtain ⟨T,hT,he⟩ := exists_real_test_of_cm_gap P Q (exp_pos (S^16))
    (fun u hu => hf u (hP u hu)) (fun u hu => hf u (hQ u hu))
    ((exp_pos _).trans_le hgap)
  refine ⟨T,hT,?_⟩
  rw [he,← exp_neg,abs_of_nonneg (by positivity)]
  have hs : S ≤ S^131 := by simpa using h.power (show 1 ≤ 131 by decide)
  have hu : 4*tolerance S ≤ exp (-(S^16))*exp (-(S^131)) := by
    rw [← exp_add,tolerance]
    exact times_exp (by linarith [h.large,h.power (show 16 ≤ 131 by decide)])
  have ht : 0 ≤ tolerance S := (exp_pos _).le
  exact (show 2*tolerance S ≤ 4*tolerance S by linarith).trans
    (hu.trans (mul_le_mul_of_nonneg_left hgap (exp_pos _).le))

lemma Regular.separate (hC : Regular C H n) (hm : Margin H δ) (h : Horizon p n R S)
    (hHS : H ≤ S) (hδ : 10^22 ≤ S*δ)
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    ∃ T : Test, bounded T ∧ 2*tolerance S ≤ |(reads C x).E T - (reads C y).E T| := by
  have hS := h.pos
  obtain ⟨w,d,hd,hp⟩ := common_suffix hx hy hne
  obtain ⟨a,r,U,z,ha,hr,hU,hz,hh⟩ := source_gap h hp hd
  obtain ⟨g,hg,hg'⟩ := hC.total hm (by unfold angular; positivity) ha.le
    (fit_angle h hδ) hz hU hr
  rw [← hg',← hg',cm_join,cm_join] at hh
  refine real_gap (N := n*n) h (fun u hu => by simpa [hx] using hC.length hu)
    (fun u hu => by simpa [hy] using hC.length hu) ?_ hh
  intro u hu
  apply cm_bound
  intro v hv
  refine (hg.bound ?_).trans (cost_test h hC.large hHS hr)
  have hl := hp.left
  rw [List.length_append,hx] at hl
  rw [List.length_append,← hl,add_mul]
  exact Nat.add_le_add hu (hC.length hv)

end

end TruthMines.Results.SyncTrace
