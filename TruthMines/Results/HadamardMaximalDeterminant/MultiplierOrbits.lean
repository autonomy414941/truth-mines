module

public import TruthMines.Results.HadamardMaximalDeterminant.ExactBicirculant

/-!
# Bordered bicirculants from multiplier orbits

Each theorem certifies the absolute determinant of the displayed matrix and
a strict lower bound on D(n)/E(n) in trillionths. Generator bits run from
index zero on the left. The lag masks use bit s (counting from the right)
for shift s. The search restricted each generator to be constant on the
orbits of multiplication by the indicated unit modulo the generator length.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant

set_option maxRecDepth 2048

theorem order123_certified_aux : order123.Certified 801373575947 :=
  order123.certify _ (by decide) (by decide) rfl rfl rfl

theorem order127_certified_aux : order127.Certified 810327933533 :=
  order127.certify _ (by decide) (by decide) rfl rfl rfl

theorem order131_certified_aux : order131.Certified 833893710619 :=
  order131.certify _ (by decide) (by decide) rfl rfl rfl

theorem order135_certified_aux : order135.Certified 807534477267 :=
  order135.certify _ (by decide) (by decide) rfl rfl rfl

theorem order139_certified_aux : order139.Certified 718478386185 :=
  order139.certify _ (by decide) (by decide) rfl rfl rfl

theorem order143_certified_aux : order143.Certified 738377604094 :=
  order143.certify _ (by decide) (by decide) rfl rfl rfl

theorem order147_certified_aux : order147.Certified 810449945629 :=
  order147.certify _ (by decide) (by decide) rfl rfl rfl

theorem order155_certified_aux : order155.Certified 790823577136 :=
  order155.certify _ (by decide) (by decide) rfl rfl rfl

theorem order159_certified_aux : order159.Certified 810929240468 :=
  order159.certify _ (by decide) (by decide) rfl rfl rfl

theorem order187_certified_aux : order187.Certified 773634603388 :=
  order187.certify _ (by decide) (by decide) rfl rfl rfl

theorem order203_certified_aux : order203.Certified 797669318383 :=
  order203.certify _ (by decide) (by decide) rfl rfl rfl

theorem order243_certified_aux : order243.Certified 808322424898 :=
  order243.certify _ (by decide) (by decide) rfl rfl rfl

theorem order247_certified_aux : order247.Certified 814557421161 :=
  order247.certify _ (by decide) (by decide) rfl rfl rfl

end TruthMines.Results.HadamardMaximalDeterminant
