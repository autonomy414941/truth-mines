module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialAffine

/-! A standard truncated coefficient-array copy using indexed reads
and writes. The source may then be used as a scratch buffer. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary Polynomial
variable {S A : Type} [DecidableEq S] [DecidableEq A]

def copyLoop (idx rem one : S) (src dst : A) : Stmt S A :=
  fillRange idx rem one dst (.lookup src (.reg idx))

theorem copyLoop_run {p J : ℕ} [Fact p.Prime] (idx rem one : S) (src dst : A) (P : Polynomial (ZMod p))
    (M : Registers S A) (B : ℕ) (hm : BoundedLanguage.Bounded B M) (hI : M.scalar idx=0) (hR : M.scalar rem=J)
    (ho : M.scalar one=1) (hSrc : Coeffs J P (M.array src))
    (hLen : (M.array dst).length=J) (hne : src≠dst) (hir : idx≠rem) (hio : idx≠one) (hro : rem≠one) :
    ∃ N u,u≤13*J+1 ∧ Run B (copyLoop idx rem one src dst) M N u ∧ BoundedLanguage.Bounded B N ∧
      FillFrame idx rem dst M N ∧ Coeffs J P (N.array dst) := by
  obtain ⟨N,u,hu,hN,hNb,hFr,hD⟩ := fillRange_run idx rem one dst hir hio hro (.lookup src (.reg idx)) B
    (fun j : Fin J => (P.coeff j.val).val) M hm hI hR ho hLen (by
      intro j Q hQ hFr hQI _ _
      exact lookup_index Q B src idx hQ (by simpa [hFr.array src hne] using hSrc.arraySpec) j hQI)
  exact ⟨N,u,hu,hN,hNb,hFr,ArraySpec.coeffs hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial
