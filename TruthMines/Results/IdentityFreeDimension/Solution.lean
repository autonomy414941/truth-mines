module

public import TruthMines.Results.IdentityFreeDimension.Statement
import TruthMines.Results.IdentityFreeDimension.Main
import TruthMines.Results.IdentityFreeDimension.NonCommutativeMain

namespace TruthMines.Results.IdentityFreeDimension

public theorem exists_multilinear_identity_of_finrank_le.{u, v} :
    Claim.exists_multilinear_identity_of_finrank_le.{u, v} :=
  fun K _ k A _ _ _ _ _ hA => exists_multilinear_identity_of_finrank_le_aux K k A hA

public theorem minimal_dimension_of_char_ne_two.{u, v, w, x} :
    Claim.minimal_dimension_of_char_ne_two.{u, v, w, x} :=
  fun K _ _ h2 k => minimal_dimension_of_char_ne_two_aux K h2 k

public theorem unital_dimension_of_char_ne_two.{u, v, x} :
    Claim.unital_dimension_of_char_ne_two.{u, v, x} :=
  fun K _ _ h2 k => unital_dimension_of_char_ne_two_aux K h2 k

public theorem exists_multilinear_identity_of_unital.{u, v} :
    Claim.exists_multilinear_identity_of_unital.{u, v} :=
  fun K _ k hk A _ _ _ _ _ hA => exists_multilinear_identity_of_unital_aux K k hk A hA

public theorem unital_minimal_dimension_odd.{u, v, w, x} :
    Claim.unital_minimal_dimension_odd.{u, v, w, x} :=
  fun K _ _ h2 k hk => unital_minimal_dimension_odd_aux K h2 k hk

public theorem minimal_dimension.{u, v, w} :
    Claim.minimal_dimension.{u, v, w} :=
  fun K _ k => minimal_dimension_aux K k

public theorem unital_dimension.{u, v} :
    Claim.unital_dimension.{u, v} :=
  fun K _ k => unital_dimension_aux K k

public theorem noncommutative_dimension_of_infinite.{u, w, x} :
    Claim.noncommutative_dimension_of_infinite.{u, w, x} :=
  fun K _ _ k => noncommutative_dimension_of_infinite_aux K k

public theorem noncommutative_dimension.{u, w} :
    Claim.noncommutative_dimension.{u, w} :=
  fun K _ k => noncommutative_dimension_aux K k

end TruthMines.Results.IdentityFreeDimension
