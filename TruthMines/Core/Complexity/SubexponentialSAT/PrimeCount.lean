module

public import TruthMines.Core.Complexity.SubexponentialSAT.PrimeScan

/-! Complete exact leaf-count decision using the finite prime scan.
The same linear cutoff constant works for all sparse leaves of the
specified fixed incidence bound. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression
open scoped Classical

theorem countAssignments_le {d k Q g b : ℕ} (C : Context d k Q g b) :
    countAssignments (familyIncidences C.G)≤2^d := by
  unfold countAssignments
  exact (card_filter_le _ _).trans_eq (by simp)

theorem exists_primeScan_decides_count (Q g R K : ℕ) :
    ∃ c : ℕ,0<c ∧ Q≤c ∧ ∀ {d k b J B : ℕ} (C : Context d k Q g b)
      (M : Registers Scalar Buffer) (_h : RawLeafData C R J B M),
      Fintype.card (LiteralIndex C.G)≤K*d →
      M.scalar primeLimit=c*(d+1) →
      (c*(d+1)+1)^2≤B →
      0<J →
      Fintype.card (LiteralIndex C.G)*(2*R)<Q*J →
      ∃ N u,u≤primeScanCost C R (c*(d+1)) J ∧
        Run B (primeScan Q g R (exceptionalModes (Fin g) Q R).card (localScale (α:=Fin g) (Q:=Q) R)) M N u ∧
        RawLeafData C R J B N ∧ RawLeafFrame M N ∧
        N.scalar primeFound=(if countAssignments (familyIncidences C.G)=0 then 0 else 1) := by
  obtain ⟨c,hc,hQc,hZero⟩ := scaledCount_zero_iff Q (localScale (α:=Fin g) (Q:=Q) R) K (localScale_pos R)
  refine ⟨c,hc,hQc,?_⟩
  intro d k b J B C M h hInc hLimit hB hJ hdeg
  have hFirst : firstCandidate Q≤c*(d+1)+1 := by
    have hC : c≤c*(d+1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold firstCandidate
    omega
  obtain ⟨N,u,hu,hN,hND,hNF,hFound⟩ := primeScan_run C M h hLimit hB hFirst hJ hdeg
  have hz := hZero d (Fintype.card (LiteralIndex C.G)) (countAssignments (familyIncidences C.G)) hInc (countAssignments_le C)
  have he :
      (∃ p∈primeModuli Q (c*(d+1)),¬p∣scaledLeafCount C R) ↔ countAssignments (familyIncidences C.G)≠0 := by
    constructor
    · rintro ⟨p,hp,hn⟩ hC
      exact hn ((hz.mpr hC) p hp)
    · intro hC
      by_contra! hn
      exact hC (hz.mp hn)
  refine ⟨N,u,hu,hN,hND,hNF,?_⟩
  rw [hFound]
  by_cases hCount : countAssignments (familyIncidences C.G)=0 <;> simp [he,hCount]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
