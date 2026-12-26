module

public import TruthMines.Results.PairCoveringBounds.Statement
import TruthMines.Results.PairCoveringBounds.Affine
import TruthMines.Results.PairCoveringBounds.Table
import TruthMines.Results.PairCoveringBounds.Exact

/-!
# Solution for Pair Covering Number Partition Bounds and Exact Values
-/

namespace TruthMines.Results.PairCoveringBounds

public theorem partitionBound : Claim.partitionBound :=
  fun h hp hr hdef hd hprod hD => partition_bound h hp hr hdef hd hprod hD

public theorem affineLower : Claim.affineLower :=
  fun hq hs hv => affine_lower hq hs hv

public theorem affineExact : Claim.affineExact :=
  fun hq hs lo hi => affine_exact hq hs lo hi

public theorem affineEndpointGap : Claim.affineEndpointGap :=
  fun hq => affine_endpoint_gap hq

public theorem doubleReplication : Claim.doubleReplication :=
  fun m hm => double_replication m hm

public theorem doubleReplicationGap : Claim.doubleReplicationGap :=
  fun m hm => double_replication_gap m hm

public theorem tableSize : Claim.tableSize :=
  table_size

public theorem tableLower : Claim.tableLower :=
  fun h i hi => table_lower h i hi

public theorem coveringNumber_29_7 : Claim.coveringNumber_29_7 :=
  coveringNumber_29_7_proof

public theorem coveringNumber_34_7 : Claim.coveringNumber_34_7 :=
  coveringNumber_34_7_proof

public theorem coveringNumber_35_7 : Claim.coveringNumber_35_7 :=
  coveringNumber_35_7_proof

public theorem coveringNumber_40_9 : Claim.coveringNumber_40_9 :=
  coveringNumber_40_9_proof

public theorem coveringNumber_41_9 : Claim.coveringNumber_41_9 :=
  coveringNumber_41_9_proof

public theorem coveringNumber_47_9 : Claim.coveringNumber_47_9 :=
  coveringNumber_47_9_proof

public theorem coveringNumber_36_10 : Claim.coveringNumber_36_10 :=
  coveringNumber_36_10_proof

public theorem coveringNumber_41_11 : Claim.coveringNumber_41_11 :=
  coveringNumber_41_11_proof

public theorem coveringNumber_45_12 : Claim.coveringNumber_45_12 :=
  coveringNumber_45_12_proof

public theorem coveringNumber_65_14 : Claim.coveringNumber_65_14 :=
  coveringNumber_65_14_proof

public theorem coveringNumber_70_15 : Claim.coveringNumber_70_15 :=
  coveringNumber_70_15_proof

public theorem coveringNumber_86_18 : Claim.coveringNumber_86_18 :=
  coveringNumber_86_18_proof

public theorem coveringNumber_90_19 : Claim.coveringNumber_90_19 :=
  coveringNumber_90_19_proof

public theorem coveringNumber_77_20 : Claim.coveringNumber_77_20 :=
  coveringNumber_77_20_proof

public theorem coveringNumber_85_22 : Claim.coveringNumber_85_22 :=
  coveringNumber_85_22_proof

public theorem coveringNumber_89_23 : Claim.coveringNumber_89_23 :=
  coveringNumber_89_23_proof

public theorem coveringNumber_93_24 : Claim.coveringNumber_93_24 :=
  coveringNumber_93_24_proof

public theorem coveringNumber_97_25 : Claim.coveringNumber_97_25 :=
  coveringNumber_97_25_proof

end TruthMines.Results.PairCoveringBounds
