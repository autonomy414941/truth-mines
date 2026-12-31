module

public import TruthMines.Results.SyncTrace.Invert

/-!
# Solving for two prescribed letter responses by rank elimination
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}

lemma Regular.eliminate (hC : Regular C H n) (hm : Margin H δ)
    (hz : Near (2*H*δ) z) (hr : r ≤ R) :
    CanInvert C (2*H*δ) z (gain H n R) r := by
  induction r using Nat.strong_induction_on with
  | h r prev =>
    intro K f hf e he
    have hH := hC.pos
    induction hf with
    | @scalar r K c hc =>
      obtain ⟨u,hu,hu'⟩ := hC.solve hm hz (Near.one hz.nonneg) he
      refine ⟨fun j _ => u j*c,fun j => .scalar ?_,fun b y => ?_⟩
      · rw [norm_mul,mul_comm]
        exact mul_le_mul hc ((hu j).trans (gain_base hm.large n R r))
          (norm_nonneg _) ((norm_nonneg _).trans hc)
      rw [responseTo,funext (feed_const z u c y),cm_mul',hu']
    | @mix r A B K f g α β hf hg hab ih₁ ih₂ =>
      obtain ⟨U,hu,hu'⟩ := ih₁ prev hr
      obtain ⟨V,hv,hv'⟩ := ih₂ prev hr
      refine ⟨fun j x => α*U j x+β*V j x,fun j => (hu j).mix (hv j) ?_,fun b y => ?_⟩
      · rw [← mul_assoc,← mul_assoc,← add_mul]
        exact mul_le_mul_of_nonneg_right hab
          (pow_nonneg (zero_le_one.trans (gain_low hm.large n R)) _)
      rw [response_mix,hu',hv']
      ring
    | @step r K f q hq h0 hs _ =>
      have hi : CanInvert C (2*H*δ) z (gain H n R) r := prev r (Nat.lt_succ_self _) (by omega)
      obtain ⟨u,hu,hu'⟩ := hC.solve hm hz hq he
      let F (j : Sym) (x : Bits) := u j*f x
      have hK := (hs 0).nonneg
      have hF (j : Sym) : Shape (2*H*δ) (r+1) (4*H^3*K) (F j) :=
        (Shape.step hq h0 hs).scale (mul_le_mul_of_nonneg_right (hu j) hK)
      let D (b : Sym) (x : Bits) := responseTo C z F b x - e b*f x
      have ht (b : Sym) : Shape (2*H*δ) r (4*H^3*(↑n+1)^(r+2)*K) (D b) :=
        block_error hC hz hq hs (by positivity) hu hu' b
      obtain ⟨U,hu₁,hu₂⟩ := hi.both ht
      refine ⟨fun j x => 1*F j x + (-1)*U j x,fun j => (hF j).mix
        ((hu₁ j).weaken (Nat.le_succ r)) ?_,fun b y => ?_⟩
      · simpa only [norm_neg,norm_one,one_mul] using
          gain_step hm.large n R (show r ≤ R by omega) hK
      rw [response_mix,hu₂]
      unfold D
      ring

end

end TruthMines.Results.SyncTrace
