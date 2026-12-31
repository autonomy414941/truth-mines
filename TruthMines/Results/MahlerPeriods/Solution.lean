module

public import TruthMines.Results.MahlerPeriods.Statement
import TruthMines.Results.MahlerPeriods.ProductDisjoint
import TruthMines.Results.MahlerPeriods.ProductDigits
import TruthMines.Results.MahlerPeriods.DigitIdeal
import TruthMines.Results.MahlerPeriods.Fredholm
import TruthMines.Results.MahlerPeriods.Logarithms
import TruthMines.Results.MahlerPeriods.ComplexityGrowth

/-!
# Solution: Digit complexity, Mahler values, lacunary series, and curve periods
-/

noncomputable section

namespace TruthMines.Results.MahlerPeriods

open TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)

public theorem combined_disjoint : Claim.combined_disjoint :=
  fun hK => TruthMines.MahlerPeriods.ProductField.combined_disjoint hK

public theorem product_complexity_growth : Claim.product_complexity_growth :=
  TruthMines.MahlerPeriods.ProductField.complexity_growth

public theorem product_prefix_distance : Claim.product_prefix_distance :=
  TruthMines.MahlerPeriods.ProductField.prefix_distance

public theorem algebraic_complexity_growth : Claim.algebraic_complexity_growth :=
  fun hb hx ha => Digits.algebraic_complexity_growth hb hx ha

public theorem automatic_transcendental : Claim.automatic_transcendental :=
  fun hq hb hx h => Digits.automatic_transcendental hq hb hx h

public theorem prefix_distance_growth : Claim.prefix_distance_growth :=
  fun hb hx ha K C => Digits.prefix_distance_growth hb hx ha K C

public theorem mahlerField_linearDisjoint : Claim.mahlerField_linearDisjoint :=
  TruthMines.MahlerPeriods.mahlerField_linearDisjoint

public theorem combinedField_linearDisjoint : Claim.combinedField_linearDisjoint :=
  TruthMines.MahlerPeriods.combinedField_linearDisjoint

public theorem fredholm_value : Claim.fredholm_value :=
  fun hq hb => TruthMines.MahlerPeriods.fredholm_value hq hb

public theorem sparseValue_algebraicIndependent : Claim.sparseValue_algebraicIndependent :=
  TruthMines.MahlerPeriods.sparseValue_algebraicIndependent

public theorem digitSum_relation_ideal : Claim.digitSum_relation_ideal :=
  TruthMines.MahlerPeriods.digitSum_relation_ideal

public theorem digitSum_algebraicIndependent_iff : Claim.digitSum_algebraicIndependent_iff :=
  fun hq hb u hu => TruthMines.MahlerPeriods.digitSum_algebraicIndependent_iff hq hb u hu

public theorem digitSum_affine_iff : Claim.digitSum_affine_iff :=
  fun hq hb u hu s c a => TruthMines.MahlerPeriods.digitSum_affine_iff hq hb u hu s c a

public theorem logs_over_compositum : Claim.logs_over_compositum :=
  fun hm hi => TruthMines.MahlerPeriods.logs_over_compositum hm hi

public theorem logs_and_values : Claim.logs_and_values :=
  fun hm hy => TruthMines.MahlerPeriods.logs_and_values hm hy

public theorem pi_primeLogs_over_compositum : Claim.pi_primeLogs_over_compositum :=
  TruthMines.MahlerPeriods.pi_primeLogs_over_compositum

end TruthMines.Results.MahlerPeriods
