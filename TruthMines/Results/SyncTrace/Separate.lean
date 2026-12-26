module

public import TruthMines.Results.SyncTrace.Cost

/-!
# Bounded tests for each pair of input words
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace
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
  have hc : ∃ T : Test, (∀ u : Bits, u.length ≤ N → |T u| ≤ exp (S^16)) ∧
      exp (-(S^131)) ≤ 2*|P.E T-Q.E T| := by
    have hh := hgap.trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im] at hh
    by_cases hr : exp (-(S^131)) ≤ 2*|(cm P f).re-(cm Q f).re|
    · exact ⟨fun u => (f u).re,fun u hu => (Complex.abs_re_le_norm _).trans (hf u hu),hr⟩
    exact ⟨fun u => (f u).im,fun u hu => (Complex.abs_im_le_norm _).trans (hf u hu),
      show exp (-(S^131)) ≤ 2*|(cm P f).im-(cm Q f).im| by linarith⟩
  obtain ⟨T,ht,hg⟩ := hc
  let G (u : Bits) := exp (-(S^16))*T (u.take N)
  have he (A : Experiment Bits) (hA : ∀ u, 0 < A.mass u → u.length ≤ N) :
      A.E G = exp (-(S^16))*A.E T := by
    rw [← A.mul]
    exact le_antisymm (A.mono_mass fun u hu => by simp [G,List.take_of_length_le (hA u hu)])
      (A.mono_mass fun u hu => by simp [G,List.take_of_length_le (hA u hu)])
  refine ⟨G,fun u => ?_,?_⟩
  · unfold G
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (ht (u.take N) (by simp)) (exp_pos _).le).trans_eq
      (by rw [← exp_add,neg_add_cancel,exp_zero])
  rw [he P hP,he Q hQ,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  have hs : S ≤ S^131 := by simpa using h.power (show 1 ≤ 131 by decide)
  have hu : 4*tolerance S ≤ exp (-(S^16))*exp (-(S^131)) := by
    rw [← exp_add,tolerance]
    exact times_exp (by linarith [h.large,h.power (show 16 ≤ 131 by decide)])
  linarith only [hu,mul_le_mul_of_nonneg_left hg (exp_pos (-(S^16))).le]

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
