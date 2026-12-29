module

public import TruthMines.Results.SandglassCoupling.Spectrum

/-!
# Previously exposed bits retain their joint law

After conditioning, any function of the previous observations
is constant. Its product mean is unaffected by the next step.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

namespace Controlled

variable {p : Law Ω} (q : Controlled p)

private theorem supported {z : Ω × Ω} (hz : 0 < q.joint.w z) : 0 < p.w z.1 ∧ 0 < p.w z.2 := by
  let f (a : Ω) : ℝ := if p.w a = 0 then 1 else 0
  have hn (a : Ω) : 0 ≤ f a := by unfold f; split <;> norm_num
  have he : p.mean f = 0 :=
    (p.congr (g := fun _ ↦ 0) fun a ha ↦ by simp [f,ha.ne']).trans (p.const 0)
  have hh (a : Ω) (h : f a = 0) : 0 < p.w a :=
    (p.nonneg _).lt_of_ne (by intro h'; simp [f,h'.symm] at h)
  exact ⟨hh _ (atom_zero q.joint (fun x ↦ hn x.1) ((q.left f).trans he) hz),
    hh _ (atom_zero q.joint (fun x ↦ hn x.2) ((q.right f).trans he) hz)⟩

theorem retained [Fintype Γ] (o : Ω → Γ) (u : ∀ a : Ω, Signal (Law.posterior p o (o a)))
    (f : Ω → ℝ) (hf : ∀ a b, o a = o b → f a = f b) :
    productMean (q.step o u).joint f = productMean q.joint f := by
  have hc (a : Ω) (ha : 0 < p.w a) (b : Ω) (hb : 0 < (Law.posterior p o (o a)).w b) :
      f b = f a := hf b a (Law.posterior_support p o ha hb)
  have he (a : Ω) (ha : 0 < p.w a) : smooth p o f a = f a :=
    ((Law.posterior p o (o a)).congr (g := fun _ ↦ f a) (hc a ha)).trans (Law.const ..)
  have hz (a : Ω) (ha : 0 < p.w a) : drift o u f a = 0 := by
    refine Eq.trans ?_ ((u a).cross_const (f a))
    exact Law.congr _ fun b hb ↦ by rw [hc a ha b hb]
  change productMean (q.refresh o u) f = _
  rw [q.refresh_product,productMean,productMean,productMean,← Law.sub]
  apply Law.congr
  intro z h
  obtain ⟨ha,hb⟩ := q.supported h
  rw [he _ ha,he _ hb,hz _ ha,zero_mul,sub_zero]

end Controlled


end TruthMines.Sandglass.Antithetic
