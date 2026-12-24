module

public import TruthMines.Core.NumberTheory.Sieve.BetaSieve.Weighted
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms

/-!
# Rosser–Iwaniec sieve for the existing integer linear forms

Apply the fundamental lemma to the earlier Core linear-forms sieve:
the density is precisely the congruence-root proportion, the sifted
quantity is the existing integer count, and the remainder is bounded
by the number of congruence roots.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Sieve.BetaSieve

open Finset
open scoped Classical

/-- Two-sided fundamental-lemma estimate for the existing Core count of
integer arguments for which the product of the linear forms is coprime to
the sieving modulus. The congruence-root count gives the actual remainder
majorant, not an independent assumed approximation. -/
theorem rosserIwaniec_linearForms (κ:ℝ) (hκ:0≤κ) :
    ∃ C:ℝ→ℝ, (∀ K:ℝ,1≤K→0<C K) ∧
    ∀ (g:ℕ) (a b:Fin g→ℤ) (y:ℝ) (P:ℕ)
      (_hP:Squarefree P)
      (_hpos:∀ p:ℕ,p.Prime→p∣P→0<linearFormSolutionCount g a b p)
      (_hlt:∀ p:ℕ,p.Prime→p∣P→linearFormSolutionCount g a b p<p)
      (z s K:ℝ), 2≤z → 1≤s → 1≤K →
      (∀ p∈P.primeFactors,(p:ℝ)<z) →
      HasSieveDimension P.primeFactors (fun p:ℕ=>(linearFormSolutionCount g a b p:ℝ)/p) z K κ →
      |(linearFormsSiftedCount g a b y P:ℝ)-
        max y 0*sieveProduct P.primeFactors (fun p:ℕ=>(linearFormSolutionCount g a b p:ℝ)/p) z|≤
        C K*Real.exp (-s)*max y 0*
          sieveProduct P.primeFactors (fun p:ℕ=>(linearFormSolutionCount g a b p:ℝ)/p) z+
        ∑ d∈P.divisors.filter (fun d:ℕ=>(d:ℝ)≤z^s),(linearFormSolutionCount g a b d:ℝ) := by
  obtain ⟨C,hC,hbound⟩:=rosserIwaniec_boundingSieve κ hκ
  refine ⟨C,hC,?_⟩
  intro g a b y P hP hpos hlt z s K hz hs hK hcut hdim
  let S:=linearFormsBoundingSieve g a b y P hP hpos hlt
  have hν : (S.nu:ℕ→ℝ)=fun p:ℕ=>(linearFormSolutionCount g a b p:ℝ)/p := by
    funext p
    by_cases hp:p=0
    · subst p; simp
    · exact linearFormsBoundingSieve_nu_apply g a b y P hP hpos hlt hp
  have hprod:S.prodPrimes=P := linearFormsBoundingSieve_prodPrimes g a b y P hP hpos hlt
  have hX:S.totalMass=max y 0 := linearFormsBoundingSieve_totalMass g a b y P hP hpos hlt
  have hY:S.siftedSum=(linearFormsSiftedCount g a b y P:ℝ) :=
    linearFormsBoundingSieve_siftedSum g a b y P hP hpos hlt
  have h := hbound S z s K hz hs hK (by rw [hX]; exact le_max_right _ _)
    (by rw [hprod]; exact hcut) (by rw [hprod,hν]; exact hdim)
  rw [hY,hX,hprod,hν] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum fun d hd=>?_))
  have hdP:=Nat.mem_divisors.mp (mem_filter.mp hd).1
  exact abs_linearFormsBoundingSieve_rem_le g a b y P hP hpos hlt
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hdP.2 hdP.1))

end TruthMines.Core.NumberTheory.Sieve.BetaSieve
