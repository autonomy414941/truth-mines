module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularRegister
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! Coefficient arrays represent the first J terms of a polynomial
over a prime residue field. Truncation is exact for every later
coefficient computation up to degree J-1. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial

open FiniteStackTM2.Structured BoundedLanguage ModularRegister RegisterBinary Polynomial

variable {p : ℕ} [Fact p.Prime]

structure Prefix (J n : ℕ) (P : Polynomial (ZMod p)) (xs : List ℕ) : Prop where
  length : xs.length=J
  residue : ∀ x∈xs,x<p
  coeff : ∀ i<n, i<J → xs[i]?.getD 0=(P.coeff i).val

abbrev Coeffs (J : ℕ) (P : Polynomial (ZMod p)) (xs : List ℕ) := Prefix J J P xs

theorem Prefix.extend {J n : ℕ} {P : Polynomial (ZMod p)} {xs : List ℕ}
    (h : Prefix J n P xs) (hn : n<J) :
    Prefix J (n+1) P (xs.set n (P.coeff n).val) := by
  have hn' : n<xs.length := by rwa [h.length]
  constructor
  · simp [h.length]
  · intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_set] at he
    split at he
    · rw [← he]; exact ZMod.val_lt _
    · rw [← he]; exact h.residue _ (List.getElem_mem _)
  · intro i hi hJ
    have hi' : i<xs.length := by rwa [h.length]
    have hi'' : i<(xs.set n (P.coeff n).val).length := by simpa using hi'
    rw [List.getElem?_eq_getElem hi'',Option.getD_some,List.getElem_set]
    by_cases he : i=n
    · subst i; simp
    · have hne : n≠i := Ne.symm he
      simp [hne]
      have hh := h.coeff i (by omega) hJ
      simpa [List.getElem?_eq_getElem hi'] using hh

theorem Prefix.zero (J : ℕ) (P : Polynomial (ZMod p)) : Prefix J 0 P (List.replicate J 0) := by
  constructor
  · simp
  · intro x hx
    have he := List.eq_of_mem_replicate hx
    subst x
    exact (Fact.out : p.Prime).pos
  · intro i hi; omega

theorem zeroCoeffs (J : ℕ) : Coeffs J (0 : Polynomial (ZMod p)) (List.replicate J 0) := by
  refine ⟨by simp,(Prefix.zero J (0 : Polynomial (ZMod p))).residue,?_⟩
  intro i hi _
  have hi' : i<(List.replicate J (0:ℕ)).length := by simpa
  simp [List.getElem?_eq_getElem hi']

omit [Fact p.Prime] in
theorem coeff_mul_range (P Q : Polynomial (ZMod p)) (j : ℕ) :
    (P*Q).coeff j = ∑ i ∈ Finset.range (j+1),P.coeff i*Q.coeff (j-i) := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [Fact p.Prime] in
/-- Read one exact residue coefficient using genuine array access. -/
theorem readCoeff_exec (M : Registers S A) (a : A) (idx dst : S) (hne : idx≠dst)
    (B J i : ℕ) (P : Polynomial (ZMod p)) (hb : Bounded B M)
    (hP : Coeffs J P (M.array a)) (hi : i<J) (hI : M.scalar idx=i) :
    BoundedLanguage.Exec B (.get a idx dst hne) M (M.setScalar dst (P.coeff i).val) 1 ∧
      Bounded B (M.setScalar dst (P.coeff i).val) := by
  have hi' : M.scalar idx<(M.array a).length := by rwa [hI,hP.length]
  have hi'' : i<(M.array a).length := by rwa [hP.length]
  have he : (M.array a)[i]'hi''=(P.coeff i).val := by
    simpa [List.getElem?_eq_getElem hi''] using hP.coeff i hi hi
  have hv : (P.coeff i).val≤B := he ▸ hb.cell a _ (List.getElem_mem hi'')
  refine ⟨?_,hb.setScalar _ _ hv⟩
  simpa [hI,he] using BoundedLanguage.Exec.get M a idx dst hne hb hi'

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial
