module

public import TruthMines.Results.KrzyzUniformBound.LowerFlankCertificates
public import TruthMines.Results.KrzyzUniformBound.AscendingPeakCertificates
public import TruthMines.Results.KrzyzUniformBound.DescendingPeakCertificates
public import TruthMines.Results.KrzyzUniformBound.UpperMassCertificates

/-!
# Assembled Eighth-Coefficient Bidisk Harmonic SOS Certificate Chains

Combines the 76 pure-kernel verified rational-node certificates across `[264 / 400, 2820 / 400]`
(`= [33 / 50, 141 / 20] = [0.66, 7.05]`) and verifies in Lean's kernel:

1. `allCoeff8Chain_lt_76000`: every subinterval of `[33 / 50, 141 / 20]` satisfies the quadratic
   `B_2`-interpolation bound strictly below `76000 / 100000 = 19 / 25 = 0.76`.
2. `lowerWindowChain_lt_73500`: every subinterval of `[33 / 50, 181 / 200]` (`u ∈ [264, 362]`)
   satisfies the bound strictly below `73500 / 100000 = 147 / 200 = 0.735 < 2 / e`.
3. `upperWindowChain_lt_73500`: every subinterval of `[27 / 8, 141 / 20]` (`u ∈ [1350, 2820]`)
   satisfies the bound strictly below `73500 / 100000 = 147 / 200 = 0.735 < 2 / e`.
4. `tailB0At2820_valid`: `B_0(141 / 20) < 147 / 200 < 2 / e`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.KrzyzUniformBound

/-- Full 76-node ordered certificate schedule covering `t ∈ [33 / 50, 141 / 20]`. -/
def allCoeff8Certs : List BidiskNodeCert :=
  lowerFlankCerts ++ ascendingPeakCerts ++ descendingPeakCerts ++ upperMassCerts

/-- Every certificate in `allCoeff8Certs` passes `checkBidiskNode`. -/
theorem allCoeff8Certs_valid : ∀ c ∈ allCoeff8Certs, checkBidiskNode c = true := by
  intro c hc
  simp only [allCoeff8Certs, List.mem_append] at hc
  rcases hc with ((h1 | h2) | h3) | h4
  · exact lowerFlankCerts_valid c h1
  · exact ascendingPeakCerts_valid c h2
  · exact descendingPeakCerts_valid c h3
  · exact upperMassCerts_valid c h4

/-- First node of `allCoeff8Certs` lies at `u = 264` (`t = 33 / 50`). -/
theorem allCoeff8Certs_head_u :
    (allCoeff8Certs.head?.map BidiskNodeCert.u) = some 264 := by
  decide +kernel

/-- Last node of `allCoeff8Certs` lies at `u = 2820` (`t = 141 / 20`). -/
theorem allCoeff8Certs_last_u :
    (allCoeff8Certs.getLast?.map BidiskNodeCert.u) = some 2820 := by
  decide +kernel

/-- Kernel verification that the full 76-node schedule certifies `< 76000 / 100000 = 19 / 25`
across every subinterval of `[33 / 50, 141 / 20]`. -/
theorem allCoeff8Chain_lt_76000 :
    checkIntervalChain 76000 (allCoeff8Certs.map BidiskNodeCert.summary) = true := by
  decide +kernel

/-- Lower sub-`2 / e` certificate subchain covering `u ∈ [264, 362]` (`t ∈ [33 / 50, 181 / 200]`). -/
def lowerWindowCerts : List BidiskNodeCert :=
  lowerFlankCerts.filter (fun c => decide (c.u ≤ 362))

/-- Every certificate in `lowerWindowCerts` passes `checkBidiskNode`. -/
theorem lowerWindowCerts_valid : ∀ c ∈ lowerWindowCerts, checkBidiskNode c = true := by
  intro c hc
  rw [lowerWindowCerts, List.mem_filter] at hc
  exact lowerFlankCerts_valid c hc.1

/-- Endpoints of `lowerWindowCerts` are `u = 264` and `u = 362`. -/
theorem lowerWindowCerts_endpoints :
    (lowerWindowCerts.head?.map BidiskNodeCert.u) = some 264 ∧
      (lowerWindowCerts.getLast?.map BidiskNodeCert.u) = some 362 := by
  decide +kernel

/-- Kernel verification that `lowerWindowCerts` certifies `< 73500 / 100000 = 147 / 200 < 2 / e`
across `[33 / 50, 181 / 200]`. -/
theorem lowerWindowChain_lt_73500 :
    checkIntervalChain 73500 (lowerWindowCerts.map BidiskNodeCert.summary) = true := by
  decide +kernel

/-- Upper sub-`2 / e` certificate subchain covering `u ∈ [1350, 2820]` (`t ∈ [27 / 8, 141 / 20]`). -/
def upperWindowCerts : List BidiskNodeCert :=
  upperMassCerts.filter (fun c => decide (1350 ≤ c.u))

/-- Every certificate in `upperWindowCerts` passes `checkBidiskNode`. -/
theorem upperWindowCerts_valid : ∀ c ∈ upperWindowCerts, checkBidiskNode c = true := by
  intro c hc
  rw [upperWindowCerts, List.mem_filter] at hc
  exact upperMassCerts_valid c hc.1

/-- Endpoints of `upperWindowCerts` are `u = 1350` and `u = 2820`. -/
theorem upperWindowCerts_endpoints :
    (upperWindowCerts.head?.map BidiskNodeCert.u) = some 1350 ∧
      (upperWindowCerts.getLast?.map BidiskNodeCert.u) = some 2820 := by
  decide +kernel

/-- Kernel verification that `upperWindowCerts` certifies `< 73500 / 100000 = 147 / 200 < 2 / e`
across `[27 / 8, 141 / 20]`. -/
theorem upperWindowChain_lt_73500 :
    checkIntervalChain 73500 (upperWindowCerts.map BidiskNodeCert.summary) = true := by
  decide +kernel

/-- Kernel verification that `B_0(141 / 20) < 147 / 200 < 2 / e`. -/
theorem tailB0At2820_valid : checkTailB0At2820 = true := by
  decide +kernel

end TruthMines.Results.KrzyzUniformBound
