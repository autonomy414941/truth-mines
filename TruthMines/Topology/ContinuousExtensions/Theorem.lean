module

public import TruthMines.Topology.ContinuousExtensions.Statement
import TruthMines.Topology.ContinuousExtensions.Proof.Extension
import TruthMines.Topology.ContinuousExtensions.Proof.SphereRetraction

set_option autoImplicit false

namespace TruthMines.Topology.ContinuousExtensions

universe u v

public theorem dugundji_simultaneous_linear_extension :
    Claim.dugundji_simultaneous_linear_extension.{u, v} :=
  Proof.dugundji_simultaneous_linear_extension_proof

public theorem dugundji_isometric_linear_extension :
    Claim.dugundji_isometric_linear_extension.{u, v} :=
  Proof.dugundji_isometric_linear_extension_proof

public theorem infinite_dim_sphere_retraction_and_contractibility :
    Claim.infinite_dim_sphere_retraction_and_contractibility.{u} :=
  Proof.infinite_dim_sphere_retraction_and_contractibility_proof

end TruthMines.Topology.ContinuousExtensions
