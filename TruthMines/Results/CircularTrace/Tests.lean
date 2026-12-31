module

public import TruthMines.Results.CircularTrace.Allocation
public import TruthMines.Core.InformationTheory.FiniteExperiment.ComplexExpectation

/-!
# Bounded tests distinguishing any two circular words
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace SyncTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

lemma projection (hp : ∀ u, 0 < P.mass u → u.length ≤ n)
    (hq : ∀ u, 0 < Q.mass u → u.length ≤ n)
    (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ exp A)
    (hg : 0 < ‖cm P f-cm Q f‖) :
    ∃ T : Test, bounded T ∧ P.E T - Q.E T = exp (-A)*‖cm P f - cm Q f‖ := by
  obtain ⟨T,hT,he⟩ := exists_real_test_of_cm_gap P Q (exp_pos A)
    (fun u hu => hf u (hp u hu)) (fun u hu => hf u (hq u hu)) hg
  exact ⟨T,hT,by simpa only [Real.exp_neg] using he⟩

lemma Plan.test (h : Plan p n R (2*k) S) (hk : 0 < k) (hm : n ≤ k^3)
    (hx : x.length = n) (hy : y.length = n) (hne : ¬List.IsRotated x y) :
    ∃ T : Test, bounded T ∧
      2*exp (-(budgetLog p (2*k) S)) ≤ (circular p x).E T - (circular p y).E T := by
  obtain ⟨u,hu,ht⟩ := anchor h.spos hx hy hk (show n ≤ k^2*k by rwa [← pow_succ])
  obtain ⟨f,hf,hg⟩ := h.signal hx hy hne (by gcongr; omega : k^2 ≤ (2*k)^2) hu ht
  obtain ⟨T,hT,he⟩ := projection (n := n) (P := circular p x) (Q := circular p y)
    (fun _ hw => (circular_length hw).trans hx.le)
    (fun _ hw => (circular_length hw).trans hy.le) hf ((exp_pos _).trans_le hg)
  refine ⟨T,hT,?_⟩
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add]
  exact times_exp (by linarith [h.floor_log,h.floor_cost,h.large])

end

end TruthMines.Results.CircularTrace
