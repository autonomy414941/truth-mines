module

public import TruthMines.Core.InformationTheory.SubsetEntropy

/-!
# Finite conditional laws and expectations

For the existing finite law, restrict and normalize on the observation fiber.
On a cell of zero mass use the original law; the disintegration and
expectation identities are independent of this choice. The last inequality
is the single-bit conditional entropy bound for a random finite subset.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.Law

open Finset Real
open scoped Classical

variable {Ω Γ I : Type} [Fintype Ω]

variable (p : Law Ω) (f : Ω → Γ)

/-- The normalized law on a positive-mass observation fiber, with the
original law as the null-fiber default. -/
def posterior (i : Γ) : Law Ω :=
  if h : 0 < p.cell f i then
    { w := fun a ↦ if f a = i then p.w a / p.cell f i else 0
      nonneg := fun a ↦ by split <;> first | exact div_nonneg (p.nonneg a) h.le | exact le_rfl
      total := by
        rw [← sum_filter]
        simp only [div_eq_mul_inv,← sum_mul]
        exact mul_inv_cancel₀ h.ne' }
  else p

theorem posterior_support {a b : Ω} (ha : 0 < p.w a)
    (hb : 0 < (posterior p f (f a)).w b) : f b = f a := by
  by_contra hn
  simp [posterior,p.cell_pos f ha,hn] at hb

theorem posterior_pos {a : Ω} (ha : 0 < p.w a) : 0 < (posterior p f (f a)).w a := by
  have hh := p.cell_pos f ha
  simpa only [posterior,dite_eq_left hh,ite_true] using div_pos ha hh

private theorem disintegrate (i : Γ) (a : Ω) :
    p.cell f i * (posterior p f i).w a = if f a = i then p.w a else 0 := by
  rcases (p.cell_nonneg f i).eq_or_lt with he|hp
  · rw [← he,zero_mul]
    split
    · rename_i h
      subst i
      exact (p.nonneg a).eq_or_lt.elim id fun hp ↦ ((p.cell_pos f hp).ne he).elim
    · rfl
  · simp [posterior,hp,mul_ite,mul_div_cancel₀ _ hp.ne']

variable [Fintype Γ]

theorem condition_mean (g : Ω → ℝ) :
    p.mean (fun a ↦ (posterior p f (f a)).mean g) = p.mean g := by
  rw [← p.mean_observe f (fun i ↦ (posterior p f i).mean g)]
  simp only [Law.mean,Law.observe,mul_sum,← mul_assoc,disintegrate]
  rw [sum_comm]
  simp [ite_mul]

theorem condition_eval (g : Γ → Ω → ℝ) :
    p.mean (fun a ↦ (posterior p f (f a)).mean (g (f a))) = p.mean (fun a ↦ g (f a) a) := by
  rw [← condition_mean p f (fun a ↦ g (f a) a)]
  apply p.congr
  intro a ha
  apply Law.congr
  intro b hb
  rw [posterior_support p f ha hb]

theorem bit_step (X : Ω → Finset I) (i : I) :
    p.info (Law.join f (Law.bit X i)) ≤
      p.info f + p.mean (fun a ↦ binEntropy ((posterior p f (f a)).absent X i)) := by
  have hh := p.code_cond f (Law.bit X i) (fun z ↦ (posterior p f z).cell (Law.bit X i))
    (fun z _ ↦ Law.cell_nonneg ..)
    (fun z ↦ ((posterior p f z).observe (Law.bit X i)).total.le)
    (fun a ha ↦ Law.cell_pos _ _ (posterior_pos p f ha))
  refine hh.trans_eq (congrArg (p.info f + ·) ?_)
  rw [← condition_eval p f (fun z a ↦ -log ((posterior p f z).cell (Law.bit X i) (Law.bit X i a)))]
  exact p.congr fun a _ ↦ (posterior p f (f a)).info_bit X i


end TruthMines.Core.InformationTheory.Law
