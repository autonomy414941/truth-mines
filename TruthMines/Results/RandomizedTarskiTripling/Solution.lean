module

public import TruthMines.Results.RandomizedTarskiTripling.Statement
import TruthMines.Results.RandomizedTarskiTripling.LasVegas

/-!
# Solution: Randomized and Las Vegas Dimension-Tripling Lower Bounds for Tarski Fixed Points
-/

namespace TruthMines.Results.RandomizedTarskiTripling

public theorem exists_unique_tarski_hard_instance : Claim.exists_unique_tarski_hard_instance :=
  fun k b n d hb hd hn A Q hQ =>
    exists_unique_tarski_hard_instance_aux k b n d hb hd hn A Q hQ

public theorem randomized_tarski_parametric_lower_bound :
    Claim.randomized_tarski_parametric_lower_bound :=
  fun k b n d hb hd hn A δ Q hsucc hQ =>
    randomized_tarski_parametric_lower_bound_aux k b n d hb hd hn A δ Q hsucc hQ

public theorem six_dim_randomized_tarski_cubic_lower_bound :
    Claim.six_dim_randomized_tarski_cubic_lower_bound :=
  fun n d hd hn A Q hsucc hQ =>
    six_dim_randomized_tarski_cubic_lower_bound_aux n d hd hn A Q hsucc hQ

public theorem randomized_tarski_tripling_lower_bound :
    Claim.randomized_tarski_tripling_lower_bound :=
  fun n d hd hn A Q hsucc hQ =>
    randomized_tarski_tripling_lower_bound_aux n d hd hn A Q hsucc hQ

public theorem exists_unique_tarski_hard_instance_unbounded_tape.{u} :
    Claim.exists_unique_tarski_hard_instance_unbounded_tape.{u} :=
  fun k b n d hb hd hn {_ _} μ _ alg halg Q hQ0 hQ =>
    exists_unique_tarski_hard_instance_unbounded_tape_aux k b n d hb hd hn μ alg halg Q hQ0 hQ

public theorem las_vegas_unbounded_tape_parametric_lower_bound.{u} :
    Claim.las_vegas_unbounded_tape_parametric_lower_bound.{u} :=
  fun k b n d hb hd hn {_ _} μ _ alg halg δ Q hQ0 hsucc hQ =>
    las_vegas_unbounded_tape_parametric_lower_bound_aux k b n d hb hd hn μ alg halg δ Q hQ0 hsucc hQ

public theorem six_dim_las_vegas_unbounded_tape_cubic_lower_bound.{u} :
    Claim.six_dim_las_vegas_unbounded_tape_cubic_lower_bound.{u} :=
  fun n d hd hn {_ _} μ _ alg halg Q hsucc hQ =>
    six_dim_las_vegas_unbounded_tape_cubic_lower_bound_aux n d hd hn μ alg halg Q hsucc hQ

public theorem six_dim_zero_error_las_vegas_cubic_lower_bound.{u} :
    Claim.six_dim_zero_error_las_vegas_cubic_lower_bound.{u} :=
  fun n d hd hn {_ _} μ _ alg halg Q hsucc hQ =>
    six_dim_zero_error_las_vegas_cubic_lower_bound_aux n d hd hn μ alg halg Q hsucc hQ

public theorem las_vegas_unbounded_tape_tripling_lower_bound.{u} :
    Claim.las_vegas_unbounded_tape_tripling_lower_bound.{u} :=
  fun n d hd hn {_ _} μ _ alg halg Q hsucc hQ =>
    las_vegas_unbounded_tape_tripling_lower_bound_aux n d hd hn μ alg halg Q hsucc hQ

public theorem zero_error_las_vegas_tripling_lower_bound.{u} :
    Claim.zero_error_las_vegas_tripling_lower_bound.{u} :=
  fun n d hd hn {_ _} μ _ alg halg Q hsucc hQ =>
    zero_error_las_vegas_tripling_lower_bound_aux n d hd hn μ alg halg Q hsucc hQ

end TruthMines.Results.RandomizedTarskiTripling
