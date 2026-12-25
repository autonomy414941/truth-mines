module

public import TruthMines.Results.LefschetzMatrixDeterminantDegree.Statement
import TruthMines.Results.LefschetzMatrixDeterminantDegree.Main

set_option autoImplicit false

namespace TruthMines.Results.LefschetzMatrixDeterminantDegree

public theorem exactDetDegree_eq_sup : Claim.exactDetDegree_eq_sup :=
  @exactDetDegree_eq_sup_aux

public theorem lefschetzMatrix_det_nonvanishing.{v} :
    Claim.lefschetzMatrix_det_nonvanishing.{v} :=
  @lefschetzMatrix_det_nonvanishing_aux.{v}

public theorem lefschetzMatrix_det_natDegree.{v} :
    Claim.lefschetzMatrix_det_natDegree.{v} :=
  @lefschetzMatrix_det_natDegree_aux.{v}

public theorem boothVraciuConjecture_holds_iff.{v} :
    Claim.boothVraciuConjecture_holds_iff.{v} :=
  @boothVraciuConjecture_holds_iff_aux.{v}

public theorem boothVraciuConjecture_counterexample_smallest.{v} :
    Claim.boothVraciuConjecture_counterexample_smallest.{v} :=
  @boothVraciuConjecture_counterexample_smallest_aux.{v}

public theorem boothVraciuConjecture_quadratic_discrepancy.{v} :
    Claim.boothVraciuConjecture_quadratic_discrepancy.{v} :=
  @boothVraciuConjecture_quadratic_discrepancy_aux.{v}

public theorem boothVraciuDeterminantDegreeConjecture_refuted :
    Claim.boothVraciuDeterminantDegreeConjecture_refuted :=
  boothVraciuDeterminantDegreeConjecture_refuted_aux

public theorem lefschetzMatrixExactDegreeAndClassification_proved :
    Claim.lefschetzMatrixExactDegreeAndClassification_proved :=
  lefschetzMatrixExactDegreeAndClassification_proved_aux

end TruthMines.Results.LefschetzMatrixDeterminantDegree
