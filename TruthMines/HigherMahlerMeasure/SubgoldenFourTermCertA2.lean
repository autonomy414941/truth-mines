import TruthMines.HigherMahlerMeasure.SubgoldenFourTermCertA2C2
import TruthMines.HigherMahlerMeasure.SubgoldenFourTermCertA2S13
import TruthMines.HigherMahlerMeasure.SubgoldenFourTermPureBridge

/-!
# Top-Level K-d Tree & SOS Bridge Assembly for Subgolden Branch `A2`

Lifts the zero-import `PureSpineProof` covering `(a_i, b_i) = (1, 1)` across
`530` K-d tree shards and `19` kernel-verified SOS certificates to
`SpineProofSigma`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096

namespace TruthMines.HigherMahlerMeasure

def gcerts_A2 : Array GroupedCertSigma := #[gc_A2_0, gc_A2_1, gc_A2_2, gc_A2_3, gc_A2_4, gc_A2_5, gc_A2_6, gc_A2_7, gc_A2_8, gc_A2_9, gc_A2_10, gc_A2_11, gc_A2_12, gc_A2_13, gc_A2_14, gc_A2_15, gc_A2_16, gc_A2_17, gc_A2_18]
def rhsMax_A2 : Array (Option ℤ) := #[some (536209846556), some (883652042242), some (424646926790), some (1217706533259), some (878274538607), some (991737121674), some (847171378020), some (434956981672), some (1010297927798), some (1001997165830), some (831244487572), some (701898465995), some (1093138565201), some (1127638760382), some (1107660375588), some (1004668753920), some (1187254287918), some (1255610667481), some (664090712018)]

theorem rhsMax_A2_eq : rhsMax_A2 = gcerts_A2.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2) := by
  apply Array.ext'
  rw [Array.toList_map]
  decide +kernel

private theorem pTbl_A2_eq :
    pTbl_A2 = buildPureTbl gcerts_A2.toList rhsMax_A2.toList := by
  decide +kernel

theorem gcerts_A2_meta :
    gcerts_A2.toList.all (fun gc ↦ checkGroupedCertMeta gc 1 1) = true := by
  decide +kernel

theorem gcerts_A2_compiled (c_idx : Nat) (gc : GroupedCertSigma)
    (hget : gcerts_A2[c_idx]? = some gc) :
    ∃ fc : FullCertData, compileFullCert fc = some gc ∧ fc.a_i = 1 ∧ fc.b_i = 1 := by
  match c_idx with
  | 0 => injection hget with hEq; subst hEq; exact ⟨fc_A2_0, cert_A2_0_ok, rfl, rfl⟩
  | 1 => injection hget with hEq; subst hEq; exact ⟨fc_A2_1, cert_A2_1_ok, rfl, rfl⟩
  | 2 => injection hget with hEq; subst hEq; exact ⟨fc_A2_2, cert_A2_2_ok, rfl, rfl⟩
  | 3 => injection hget with hEq; subst hEq; exact ⟨fc_A2_3, cert_A2_3_ok, rfl, rfl⟩
  | 4 => injection hget with hEq; subst hEq; exact ⟨fc_A2_4, cert_A2_4_ok, rfl, rfl⟩
  | 5 => injection hget with hEq; subst hEq; exact ⟨fc_A2_5, cert_A2_5_ok, rfl, rfl⟩
  | 6 => injection hget with hEq; subst hEq; exact ⟨fc_A2_6, cert_A2_6_ok, rfl, rfl⟩
  | 7 => injection hget with hEq; subst hEq; exact ⟨fc_A2_7, cert_A2_7_ok, rfl, rfl⟩
  | 8 => injection hget with hEq; subst hEq; exact ⟨fc_A2_8, cert_A2_8_ok, rfl, rfl⟩
  | 9 => injection hget with hEq; subst hEq; exact ⟨fc_A2_9, cert_A2_9_ok, rfl, rfl⟩
  | 10 => injection hget with hEq; subst hEq; exact ⟨fc_A2_10, cert_A2_10_ok, rfl, rfl⟩
  | 11 => injection hget with hEq; subst hEq; exact ⟨fc_A2_11, cert_A2_11_ok, rfl, rfl⟩
  | 12 => injection hget with hEq; subst hEq; exact ⟨fc_A2_12, cert_A2_12_ok, rfl, rfl⟩
  | 13 => injection hget with hEq; subst hEq; exact ⟨fc_A2_13, cert_A2_13_ok, rfl, rfl⟩
  | 14 => injection hget with hEq; subst hEq; exact ⟨fc_A2_14, cert_A2_14_ok, rfl, rfl⟩
  | 15 => injection hget with hEq; subst hEq; exact ⟨fc_A2_15, cert_A2_15_ok, rfl, rfl⟩
  | 16 => injection hget with hEq; subst hEq; exact ⟨fc_A2_16, cert_A2_16_ok, rfl, rfl⟩
  | 17 => injection hget with hEq; subst hEq; exact ⟨fc_A2_17, cert_A2_17_ok, rfl, rfl⟩
  | 18 => injection hget with hEq; subst hEq; exact ⟨fc_A2_18, cert_A2_18_ok, rfl, rfl⟩
  | n + 19 =>
      have hnone : gcerts_A2[n + 19]? = none :=
        Array.getElem?_eq_none (by change 19 ≤ n + 19; omega)
      rw [hnone] at hget; cases hget

theorem spine_A2_ok :
    SpineProofSigma gcerts_A2 (gcerts_A2.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2)) 1 1
      { m_lo := 1187500, m_hi := 1618035, e_lo := 0, e_hi := 614740, h_lo := -2100000, h_hi := 100000, p_lo := -1000000, p_hi := 1000000, s_lo := -1618100, s_hi := 1618100 } :=
  spineProofSigma_of_pure gcerts_A2 rhsMax_A2 pTbl_A2 1 1
    rfl pTbl_A2_eq rhsMax_A2_eq pspine_A2_root

end TruthMines.HigherMahlerMeasure
