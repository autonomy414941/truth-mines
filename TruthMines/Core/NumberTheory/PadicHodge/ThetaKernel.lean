module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.WittVector.Complete
public import TruthMines.Core.NumberTheory.PadicHodge.Tilt

/-!
# The kernel of Fontaine's map `θ`

Let `R` be a `p`-adically complete ring in which `p` is a nonzerodivisor and not a unit.
If `ξ ∈ ker θ` and the reduction of `ξ` modulo `p` generates the kernel of `R♭ → R / p`, then `ξ`
generates the kernel of `θ : W(R♭) → R` (Fontaine 1982, Proposition 2.4). When `R` is an integrally
closed domain it is enough that the untilt of the reduction of `ξ` is associated to `p`; for example
`ξ = [p♭] - p`, where `p♭` has untilt `p`.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

/-- One step of the approximation: an element of `ker θ` is a multiple of `ξ` up to `p • ker θ`. -/
theorem exists_eq_mul_add_p_mul (hp : (p : R) ∈ nonZeroDivisors R)
    {ξ : WittVector p (PreTilt R p)} (hξ : fontaineTheta R p ξ = 0)
    (hgen : RingHom.ker (PreTilt.coeff (O := R) (p := p) 0) = span {ξ.coeff 0})
    {x : WittVector p (PreTilt R p)} (hx : fontaineTheta R p x = 0) :
    ∃ y z : WittVector p (PreTilt R p),
      x = ξ * y + (p : WittVector p (PreTilt R p)) * z ∧ fontaineTheta R p z = 0 := by
  have h0 : x.coeff 0 ∈ span {ξ.coeff 0} := by
    rw [← hgen, RingHom.mem_ker, ← mk_fontaineTheta, hx, map_zero]
  obtain ⟨a, ha⟩ := mem_span_singleton.1 h0
  have hmem : x - ξ * teichmuller p a ∈ span {(p : WittVector p (PreTilt R p))} := by
    rw [← ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul]
    change x.coeff 0 - ξ.coeff 0 * (teichmuller p a).coeff 0 = 0
    rw [teichmuller_coeff_zero, ha, sub_self]
  obtain ⟨z, hz⟩ := mem_span_singleton.1 hmem
  refine ⟨teichmuller p a, z, by rw [← hz]; ring, ?_⟩
  have := congrArg (fontaineTheta R p) hz
  rw [map_sub, map_mul, map_mul, hx, hξ, zero_mul, sub_zero, map_natCast] at this
  exact (mem_nonZeroDivisors_iff.1 hp).1 _ this.symm

/-- **The kernel of `θ` is principal** (Fontaine). -/
theorem ker_fontaineTheta_eq_span (hp : (p : R) ∈ nonZeroDivisors R)
    {ξ : WittVector p (PreTilt R p)} (hξ : fontaineTheta R p ξ = 0)
    (hgen : RingHom.ker (PreTilt.coeff (O := R) (p := p) 0) = span {ξ.coeff 0}) :
    RingHom.ker (fontaineTheta R p) = span {ξ} := by
  refine le_antisymm (fun x hx => ?_) ((span_singleton_le_iff_mem _).2 hξ)
  rw [RingHom.mem_ker] at hx
  choose! f g hfg hg using fun (x : WittVector p (PreTilt R p)) (h : fontaineTheta R p x = 0) =>
    exists_eq_mul_add_p_mul hp hξ hgen h
  set P : WittVector p (PreTilt R p) := (p : WittVector p (PreTilt R p)) with hP
  have hrem (n : ℕ) : fontaineTheta R p (g^[n] x) = 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hg _ ih
  -- the partial sums `∑ i < n, p ^ i * f (g^[i] x)`
  let s (n : ℕ) : WittVector p (PreTilt R p) := ∑ i ∈ Finset.range n, P ^ i * f (g^[i] x)
  have hs (n : ℕ) : x = ξ * s n + P ^ n * g^[n] x := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have h1 := hfg _ (hrem n)
      have h2 : s (n + 1) = s n + P ^ n * f (g^[n] x) := Finset.sum_range_succ _ _
      rw [h2, Function.iterate_succ_apply']
      calc x = ξ * s n + P ^ n * g^[n] x := ih
        _ = ξ * s n + P ^ n * (ξ * f (g^[n] x) + P * g (g^[n] x)) := by rw [← h1]
        _ = _ := by ring
  have hprec : IsPrecomplete (span {P}) (WittVector p (PreTilt R p)) :=
    (WittVector.isAdicCompleteIdealSpanP (p := p) (k := PreTilt R p)).toIsPrecomplete
  have hhaus : IsHausdorff (span {P}) (WittVector p (PreTilt R p)) :=
    (WittVector.isAdicCompleteIdealSpanP (p := p) (k := PreTilt R p)).toIsHausdorff
  obtain ⟨y, hy⟩ := hprec.prec (f := s) (by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton, ← dvd_neg,
        neg_sub]
      change P ^ m ∣ ∑ i ∈ Finset.range n, _ - ∑ i ∈ Finset.range m, _
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
      refine Finset.dvd_sum fun i hi => ?_
      exact (pow_dvd_pow P (Finset.mem_Ico.1 hi).1).mul_right _)
  refine mem_span_singleton.2 ⟨y, ?_⟩
  refine hhaus.eq_iff_smodEq.2 fun n => ?_
  have hyn := hy n
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton] at hyn ⊢
  obtain ⟨c, hc⟩ := hyn
  refine ⟨g^[n] x + ξ * c, ?_⟩
  calc x - ξ * y = (ξ * s n + P ^ n * g^[n] x) - ξ * y := by rw [← hs n]
    _ = P ^ n * g^[n] x + ξ * (s n - y) := by ring
    _ = _ := by rw [hc]; ring

section Domain

variable [IsDomain R] [IsIntegrallyClosed R]

/-- An element of `ker θ` whose reduction has untilt associated to `p` generates `ker θ`. -/
theorem ker_fontaineTheta_eq_span_of_associated (hp : (p : R) ≠ 0) {ξ : WittVector p (PreTilt R p)}
    (hξ : fontaineTheta R p ξ = 0) (hξp : Associated (ξ.coeff 0).untilt (p : R)) :
    RingHom.ker (fontaineTheta R p) = span {ξ} :=
  ker_fontaineTheta_eq_span (mem_nonZeroDivisors_of_ne_zero hp) hξ (ker_coeff_zero_eq_span hξp)

omit [IsAdicComplete (span {(p : R)}) R] [IsDomain R] [IsIntegrallyClosed R] in
theorem coeff_zero_teichmuller_sub_p (ϖ : PreTilt R p) :
    (teichmuller p ϖ - (p : WittVector p (PreTilt R p))).coeff 0 = ϖ := by
  have := map_sub (constantCoeff (p := p) (R := PreTilt R p)) (teichmuller p ϖ) p
  simpa using this

/-- If `ϖ` has untilt `p`, then `ker θ` is generated by `[ϖ] - p`. -/
theorem ker_fontaineTheta_eq_span_teichmuller_sub (hp : (p : R) ≠ 0) {ϖ : PreTilt R p}
    (hϖ : ϖ.untilt = (p : R)) :
    RingHom.ker (fontaineTheta R p) =
      span {teichmuller p ϖ - (p : WittVector p (PreTilt R p))} := by
  refine ker_fontaineTheta_eq_span_of_associated hp ?_ ?_
  · rw [map_sub, fontaineTheta_teichmuller, hϖ, map_natCast, sub_self]
  · rw [coeff_zero_teichmuller_sub_p, hϖ]

end Domain

end TruthMines.Core.NumberTheory.PadicHodge
