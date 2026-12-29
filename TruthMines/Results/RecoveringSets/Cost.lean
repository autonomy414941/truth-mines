module

public import TruthMines.Results.RecoveringSets.Transport

/-!
# A cost bound for two conditional samples

For a uniform law, independent resampling within each observation
cell is doubly stochastic. Perturb each transition by a product
of centered signals. The conditional loss in joint entropy is
bounded by the product of their energies.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

variable {Ω Γ : Type} [Fintype Ω] [Nonempty Ω]

def energy {p : Law Ω} (s : Signal p) := s.cross s.u

private theorem column (o : Ω → Γ) (b : Ω) :
    ∑ a, (Law.posterior (Law.uniform Ω) o (o a)).w b = 1 := by
  let p := Law.uniform Ω
  have hp (x : Ω) : 0 < p.w x := by simp [p,Law.uniform]; positivity
  refine Eq.trans ?_ (Law.posterior p o (o b)).total
  apply sum_congr rfl
  intro a _
  change (Law.posterior p o (o a)).w b = _
  by_cases h : o a = o b
  · rw [h]
    simp only [Law.posterior,dite_eq_left (p.cell_pos o (hp b)),ite_eq_left h,ite_true]
    rfl
  simp [Law.posterior,p.cell_pos o (hp a),p.cell_pos o (hp b),h,Ne.symm h]

theorem loss [Fintype Γ] (q : Controlled (Law.uniform Ω)) (o : Ω → Γ)
    (u : ∀ a : Ω, Signal (Law.posterior (Law.uniform Ω) o (o a))) :
    q.joint.entropy - (q.step o u).joint.entropy ≤
      productMean q.joint (fun a ↦ energy (u a)) := by
  let c (a : Ω) := Law.posterior (Law.uniform Ω) o (o a)
  let K (z w : Ω × Ω) := (c z.1).w w.1 * (c z.2).w w.2
  let D (z w : Ω × Ω) := 1 - (u z.1).u w.1 * (u z.2).u w.2
  let R (z : Ω × Ω) := (u z.1).joint (u z.2)
  have hc (w : Ω × Ω) : ∑ z, K z w = 1 := by
    simp only [K,c,Fintype.sum_prod_type,← mul_sum,column,mul_one]
  refine (transport q.joint R K D (fun z w ↦ mul_nonneg (Law.nonneg ..) (Law.nonneg ..))
    hc (fun _ _ ↦ rfl)).trans_eq ?_
  apply q.joint.congr
  intro z _
  have h := (u z.1).product (u z.2) (u z.1).u (u z.2).u
  unfold R D energy
  rw [Law.sub,Law.const,Law.sub,Law.const,h,(u z.1).zero,(u z.2).zero]
  ring

omit [Nonempty Ω] in
theorem independent_entropy (p : Law Ω) :
    (Controlled.independent p).joint.entropy = 2 * p.entropy := by
  let s := Signal.neutral p
  have he (z : Ω × Ω) : (s.joint s).w z = p.w z.1 * p.w z.2 := by
    change s.raw s z = _
    simp [Signal.raw,s,Signal.neutral]
  change (s.joint s).entropy = _
  calc
    _ = (s.joint s).mean (fun z ↦ -log (p.w z.1) + -log (p.w z.2)) := by
      apply Law.congr
      intro z hz
      rw [he] at hz ⊢
      rw [log_mul (left_ne_zero_of_mul hz.ne') (right_ne_zero_of_mul hz.ne'),neg_add]
    _ = _ := by
      rw [Law.add,s.left s (fun a ↦ -log (p.w a)),s.right s (fun a ↦ -log (p.w a)),two_mul]
      rfl


end TruthMines.RecoveringSets
