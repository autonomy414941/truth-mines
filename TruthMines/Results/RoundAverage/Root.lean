module

public import TruthMines.Results.RoundAverage.Stopping
public import TruthMines.Results.CircularTrace.Polynomial

/-!
# Moving the random cut from the observation to the source

A uniformly selected survivor is a biased choice of input cut. The test
averages over retained positions and mixes two possible treatments of
the first surviving symbol. It implements a uniform input cut with a
constant loss in the gap.
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

def randomRead (p : Parameter) (x : Bits) := (spin x).bind (trace p)

lemma spin_sum (hx : x.length = n) (hn : 0 < n) (f : Test) :
    (spin x).E f = (n:ℝ)⁻¹ * ∑ i ∈ range n, f (x.rotate i) := by
  subst n
  rw [spin,dite_eq_left hn,eval_push,← Fin.sum_univ_eq_sum_range
    (fun i => f (x.rotate i)) x.length,mul_sum]
  simp only [fair,law,Fintype.card_fin]

lemma from_spin (hx : 0 < x.length) (hu : 0 < (spin x).mass u) : List.IsRotated x u := by
  rw [spin,dite_eq_left hx] at hu
  obtain ⟨i,_,rfl⟩ := from_push hu
  exact ⟨_,rfl⟩

lemma random_rotate (p : Parameter) (hx : 0 < x.length) (i : ℕ) (f : Test) :
    (randomRead p (x.rotate i)).E f = (randomRead p x).E f := by
  rw [randomRead,randomRead,Experiment.bind_eval,Experiment.bind_eval,
    spin_sum (List.length_rotate _ _) hx,spin_sum rfl hx]
  have h := congrArg Complex.re (cuts_rotate (fun u => ((trace p u).E f:ℂ)) x i)
  simp only [cuts,List.length_rotate,Complex.re_sum,Complex.ofReal_re] at h
  rw [h]

def lifted (p : Parameter) (n : ℕ) (f : Test) : Test :=
  fun u => rate p * ((n:ℝ)⁻¹ * (cuts (reroot p (fun y => (f y:ℂ))) (u.take n)).re)

lemma lifted_bound (p : Parameter) (hn : 0 < n) (hf : bounded f) : bounded (lifted p n f) := by
  have hp := rate_pos p
  have h (u : Bits) (_ : u.length ≤ n) : ‖(f u:ℂ)‖ ≤ 1 := by simpa using hf u
  intro u
  rw [lifted,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (cuts_le (fun _ hv => reroot_bound h hv)
      (by positivity) (show (u.take n).length ≤ n by simp))) (by positivity)) hp.le).trans_eq ?_
  field_simp

lemma lifted_mean (p : Parameter) (hn : 0 < n) (hx : x.length = n) (f : Test) :
    (circular p x).E (lifted p n f) = rate p * (randomRead p x).E f := by
  let F := fun y => (f y:ℂ)
  have he (u : Bits) : score p F u = ((trace p u).E f:ℂ) := cm_real _ _
  have h := congrArg Complex.re (transfer_cuts p F x)
  simp only [cuts,he,hx,Complex.re_sum,Complex.ofReal_re] at h
  unfold lifted
  rw [randomRead,Experiment.bind_eval,spin_sum hx hn,Experiment.mul,Experiment.mul]
  refine congrArg (fun t => rate p*((n:ℝ)⁻¹*t)) (Eq.trans ?_ h)
  change _ = (circular p x).E (fun u => (cuts (reroot p F) u).re)
  apply econgr
  intro u hu
  rw [List.take_of_length_le ((circular_length hu).trans hx.le)]

end

end TruthMines.Results.RoundAverage
