/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ForcedGasWindingLog
public import TruthMines.Results.YangMills4DMassGap.CommonLocalGasMatching
import Mathlib.Tactic

/-! # The exact short-coefficient match for original forced-gas polymers

The zero-activity singleton probes used to formulate the site
bounds do not alter the coefficient of any actual ordered
cluster of original polymers. Consequently the common local
rooted lift preserves the actual real unconstrained-gas
coefficient, while the long-cluster remainder has the bound
from ForcedGasWindingLog. No actual matching of unrelated
periodic gas laws is inferred. -/

@[expose] public noncomputable section
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
open TruthMines.Results.YangMills4DMassGap.CommonLocalGas
namespace TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation

variable {P X:Type*}

def originalCluster (c:Cluster P):Cluster (X⊕P):=
  ⟨c.1,fun i=>Sum.inr (c.2 i)⟩

theorem originalCluster_weight (support:P→Finset X)(K:P→ℂ)(c:Cluster P):
    clusterWeight support K (originalCluster c)=
      polymerClusterWeight (supportGraph support) K c:=by
  have hG:incompatibilityGraph (gasGraph support) (originalCluster c).2=
      incompatibilityGraph (supportGraph support) c.2:=by
    ext i j
    simp [incompatibilityGraph,gasGraph,originalCluster,supportGraph,objectSupport]
  simp only [clusterWeight,polymerClusterWeight,hG]
  rfl

theorem originalCluster_rooted_lift_real {P' X':Type*}[DecidableEq X][DecidableEq X']
    (s:P→Finset X)(K:P→ℝ)(o:P→ℕ)(x:X)
    (s':P'→Finset X')(K':P'→ℝ)(o':P'→ℕ)(x':X')(m:ℕ)
    (c:Cluster P)(d:Cluster P')
    (hc:originalCluster (X:=X) c∈
      {c | x∈clusterSites s c ∧ clusterOrder o c<m ∧
        (incompatibilityGraph (gasGraph s) c.2).Connected})
    (hd:originalCluster (X:=X') d∈
      {c | x'∈clusterSites s' c ∧ clusterOrder o' c<m ∧
        (incompatibilityGraph (gasGraph s') c.2).Connected})
    (L:RootedLift s (fun p=>(K p:ℂ)) o x s' (fun p=>(K' p:ℂ)) o' x' m
        ⟨originalCluster c,hc⟩ ⟨originalCluster d,hd⟩):
    clusterReal s K c=clusterReal s' K' d:=by
  have he := L.clusterWeight_eq
  rw [originalCluster_weight,originalCluster_weight] at he
  exact congrArg Complex.re he

end TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation
end
