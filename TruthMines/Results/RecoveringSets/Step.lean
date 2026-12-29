module

public import TruthMines.Results.RecoveringSets.Curvature
public import TruthMines.Results.RecoveringSets.Spectrum

/-!
# Trading entropy for covariance in one coordinate

Write V for the mean conditional variance of the next bit.
The squared cross moment is V²/4, while the entropy cost is
at most V²/16 plus a small covariance correction.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

variable {Ω Γ I : Type} [Fintype Ω]

def debit {p : Law Ω} (q : Controlled p) (X : Ω → Finset I) (i : I) :=
  1.0986 * (productMean q.joint (miss X i) - (p.absent X i)^2 - 1/1024)

variable (X : Ω → Finset I) (i : I) (o : Ω → Γ) [Fintype Γ]

private theorem bit_cost (p : Law Ω) :
    p.info (Law.join o (Law.bit X i)) ≤
      p.info o + 0.193148 + 2 * p.mean (localVar X i o p) := by
  have hh := p.mono (fun a _ ↦ half ((Law.posterior p o (o a)).absent_nonneg X i)
    ((Law.posterior p o (o a)).absent_le X i))
  rw [Law.add,Law.const,Law.mul] at hh
  unfold localVar
  linarith only [hh,Law.bit_step p o X i]

omit [Fintype Γ] in
private theorem energy_spread (p : Law Ω) :
    spread p (localVar X i o p) ≤ 1/16 := by
  rw [spread_eq]
  refine (sub_le_self _ (sq_nonneg _)).trans (p.mean_le ?_)
  intro a _
  let b := (Law.posterior p o (o a)).absent X i
  have hb : 0 ≤ variance b :=
    mul_nonneg (Law.absent_nonneg ..) (sub_nonneg.mpr (Law.absent_le ..))
  change (variance b)^2 ≤ _
  nlinarith only [hb,variance_bound b]

variable [Nonempty Ω] {q : Controlled (Law.uniform Ω)} (hq : Small q)
include hq

theorem entropy_cost :
    q.joint.entropy - (expose X i o q).joint.entropy ≤
      0.0625 * ((Law.uniform Ω).mean (localVar X i o (Law.uniform Ω)))^2 + 0.000016 := by
  let p := Law.uniform Ω
  let v := localVar X i o p
  have he : (fun a ↦ energy (signals X i o p a)) = fun a ↦ 0.25 * v a := by
    funext a
    exact score_energy ..
  refine (loss q o (signals X i o p)).trans ?_
  rw [he,show productMean q.joint (fun a ↦ 0.25 * v a) =
      0.0625 * productMean q.joint v by
    unfold productMean
    rw [← Law.mul]
    exact q.joint.congr fun z _ ↦ by ring]
  change _ ≤ 0.0625 * (p.mean v)^2 + _
  linarith only [hq.high v,energy_spread X i o p]

theorem balance :
    q.joint.entropy - (expose X i o q).joint.entropy +
      debit (expose X i o q) X i +
      0.042 * ((Law.uniform Ω).info (Law.join o (Law.bit X i)) - (Law.uniform Ω).info o)
      ≤ 0.01583 := by
  let v := (Law.uniform Ω).mean (localVar X i o (Law.uniform Ω))
  have hs : 0.084 * v ≤ 0.229315625 * v^2 + 0.00770 := by
    linarith only [sq_nonneg (0.229315625 * v - 0.042)]
  unfold debit
  linarith only [hs,hq.bonus X i o,entropy_cost X i o hq,bit_cost X i o (Law.uniform Ω)]


end TruthMines.RecoveringSets
