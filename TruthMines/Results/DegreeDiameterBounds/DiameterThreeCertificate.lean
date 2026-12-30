module

public import TruthMines.Core.Verification.DegreeDiameterCertificate
public import TruthMines.Results.DegreeDiameterBounds.PureKernelCert

set_option autoImplicit false

/-!
# Degree-Diameter Simple-Graph Certificate Soundness Re-Exports

Re-exports the general `SimpleGraph` degree-diameter definitions and pure-kernel slice soundness
theorems from `TruthMines.Core.DegreeDiameterCertificate` for `TruthMines.Results.DegreeDiameterBounds`.
-/

@[expose] public section

namespace TruthMines.Results.DegreeDiameterBounds

export TruthMines.Core.Verification.PureKernelStream (
  listLen_add listLen_eq natLt_iff mem_of_memSorted strictListNat_eq
  splitEO_lengths splitEO_getElem? strictPTreeList_eq strictPTreeNat_eq
  ptreeLookupFast_eq
)

namespace PTree
export TruthMines.Core.Verification.PureKernelStream.PTree (lookup_ofList)
end PTree

export TruthMines.Core.Verification.DegreeDiameter (
  IsDegreeDiameterGraph DegreeDiameterLowerBound DegreeDiameterUpperBound
  rawAdjFast_eq checkNeighborsFast_spec checkAllAdjFast_spec checkAllAdjFast_append
  prodList_eq checkCoprimeSeq_spec certSimpleGraph certSimpleGraphDecidable
  ProdValidAt mulLookupsFast_valid buildMulStepFast_spec
  verifyAdjSliceFast_combine verifyDiamMulSliceWithWeightsFast_combine
  degreeDiameterLowerBound_of_twoSlices
)

namespace ProdValidAt
export TruthMines.Core.Verification.DegreeDiameter.ProdValidAt (base mono)
end ProdValidAt

lemma checkB3MulFast_append (tB2 : PTree ℕ) (fullP : ℕ) :
    ∀ (nss1 nss2 : List (List ℕ)) (m1s1 m1s2 : List ℕ),
      nss1.length = m1s1.length →
      checkB3MulFast tB2 fullP nss1 m1s1 = true →
      checkB3MulFast tB2 fullP nss2 m1s2 = true →
      checkB3MulFast tB2 fullP (nss1 ++ nss2) (m1s1 ++ m1s2) = true :=
  TruthMines.Core.Verification.DegreeDiameter.checkFinalMulFast_append tB2 fullP

lemma checkB3MulFast_spec (tB2 : PTree ℕ) (fullP : ℕ) :
    ∀ (nss : List (List ℕ)) (m1s : List ℕ),
      nss.length = m1s.length →
      checkB3MulFast tB2 fullP nss m1s = true →
      ∀ idx < nss.length,
        ∃ m1 m3, m1s[idx]? = some m1 ∧
          mulLookupsFast tB2 m1 (nss[idx]?.getD []) = some m3 ∧
          fullP ∣ m3 :=
  TruthMines.Core.Verification.DegreeDiameter.checkFinalMulFast_spec tB2 fullP

lemma edist_le_three_of_fullProd_dvd {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ)
    (hps_len : ps.length = n)
    (hps_ge2 : ∀ q ∈ ps, 2 ≤ q)
    (hps_pw  : ps.Pairwise Nat.Coprime)
    (u v : Fin n) {M3 : ℕ}
    (hvalid : ProdValidAt G ps 3 u M3)
    (hdvd : ps.prod ∣ M3) :
    G.edist u v ≤ (3 : ℕ∞) :=
  TruthMines.Core.Verification.DegreeDiameter.edist_le_of_fullProd_dvd G ps 3 hps_len hps_ge2 hps_pw u v hvalid hdvd

end TruthMines.Results.DegreeDiameterBounds
