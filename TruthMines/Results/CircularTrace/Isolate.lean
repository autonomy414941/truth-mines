module

public import TruthMines.Results.CircularTrace.Distance

/-!
# A test that vanishes on all competing continuations
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

def expense (M : ℕ) (S : ℝ) : ℝ := M*(M*S^131)

namespace Plan

variable (h : Plan p n R M S)
include h

lemma isolate {T : Finset Bits} (hx : x.length ≤ n) (ht : T.card ≤ M)
    (hy : ∀ y ∈ T, (y : Bits).length = x.length) (hne : ∀ y ∈ T, x ≠ y) :
    ∃ f, (∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ exp (expense M S)) ∧
      (∀ y ∈ T, cm (trace p y) f = 0) ∧
      exp (-(3*expense M S)) ≤ ‖cm (trace p x) f‖ := by
  classical
  have he (y : Bits) : ∃ f, y ∈ T → State 0 (angular S/M) R f ∧ f y = 0 ∧
      exp (-(3*(M*S^131))) ≤ ‖f x‖ := by
    by_cases hmem : y ∈ T
    · obtain ⟨f,hf⟩ := h.factor hx rfl (hy y hmem) (hne y hmem)
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => 0,fun h => (hmem h).elim⟩
  choose F hf using he
  let G (x : Bits) := ∏ y ∈ T, F y x
  have hh : State 0 (angular S/M) (R*T.card) G :=
    state_product h.aperture (fun y hy => (hf y hy).1)
  have hc : (capacity S^M)^(R*M) ≤ exp (expense M S) := by
    rw [pow_mul,expense,exp_nat_mul]
    exact pow_le_pow_left₀ (by unfold AverageTrace.capacity; positivity) h.rank_budget _
  refine ⟨invTest p G,fun u hu => ?_,fun y hy => ?_,?_⟩
  · have H := h.room_many (le_refl n)
    have hR := Nat.mul_le_mul_left R ht
    exact (inverse_bound hh H hR hu).trans ((pow_le_pow_right₀ H.one hR).trans hc)
  · rw [unbiased]
    exact prod_eq_zero hy (hf y hy).2.1
  rw [unbiased]
  unfold G
  rw [norm_prod]
  refine le_trans ?_ (prod_le_prod₀ (s := T)
    (f := fun _ => exp (-(3*(M*S^131)))) (fun _ _ => (exp_pos _).le)
    (fun y hy => (hf y hy).2.2))
  rw [prod_const,← exp_nat_mul,expense,exp_le_exp]
  have hu : (T.card:ℝ) ≤ M := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans h.one_scale)]

lemma isolate_at (hn : 0 < n) (hx : x.length = n) (hy : y.length = n)
    (hu : u ∈ representatives x y) (ht : (starts (representatives x y) m u).card ≤ M) :
    ∃ f, (∀ v : Bits, v.length ≤ n → ‖f v‖ ≤ exp (expense M S)) ∧
      (∀ v ∈ representatives x y, v ≠ u → v.take m = u.take m →
        cm (trace p (v.drop m)) f = 0) ∧
      exp (-(3*expense M S)) ≤ ‖cm (trace p (u.drop m)) f‖ := by
  have hu' := rep_length hn hx hy hu
  have hlen (w : Bits) (hw : w ∈ alternatives (representatives x y) m u) :
      w.length = (u.drop m).length := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have hh := (mem_filter.mp (mem_erase.mp hv).2).1
    rw [List.length_drop,List.length_drop,rep_length hn hx hy hh,hu']
  obtain ⟨f,hf,hf',hg⟩ := h.isolate (by rw [List.length_drop,hu']; omega)
    (alternatives_card ht) hlen (fun _ hw => alternatives_ne hw)
  refine ⟨f,hf,fun v hv hne he => hf' _ ?_,hg⟩
  exact mem_image.mpr ⟨v,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hv,he⟩⟩,rfl⟩

end Plan

end

end TruthMines.Results.CircularTrace
