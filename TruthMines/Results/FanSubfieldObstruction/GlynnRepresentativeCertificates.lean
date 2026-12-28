module

public import TruthMines.Results.FanSubfieldObstruction.GlynnFastProduct
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplitRepresentative
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10011
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10012
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10013
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10014
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10015
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10016
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10017
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10018
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10023
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10024
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10034
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10035
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10037
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10102
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10103
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Products10105
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0123
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0124
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0125
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0126
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0128
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height014
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0170
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0171
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0172
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0173
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0174
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0175
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0177
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0178
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height018
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height1001
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height1002
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height1003
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height101

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

open GlynnBoundary GlynnPacked GlynnOrbitTable GlynnSplitWords

private theorem ofProductsAt {n : Nat} {hn : n < 71} {u v : Nat} {a b q : Nat → Nat × Nat}
    {p undo l r : Nat → Nat}
    (ha : HeightCheck u a) (hb : HeightCheck v b)
    (hq : ∀ k : Fin 77, wide q k.val = GlynnFast.encode (cached q k))
    (prod : Products a b q p undo l r)
    (hu : repOrigin (Fin.ofNat 71 n) = u) (hv : repDirection (Fin.ofNat 71 n) = v) :
    Nonempty (SplitRowCertificate (mixed (rep ⟨n, hn⟩).origin) (mixed (rep ⟨n, hn⟩).direction)) := by
  have hj : (⟨n, hn⟩ : Fin 71) = Fin.ofNat 71 n := Fin.ext (Nat.mod_eq_of_lt hn).symm
  change Nonempty (SplitRowCertificate (mixed (decode (repOrigin ⟨n, hn⟩))) (mixed (decode (repDirection ⟨n, hn⟩))))
  rw [hj, hu, hv]
  exact ⟨GlynnFast.split _ _ (cached a) (cached b) (cached q) (wide a) (wide b) (wide q)
    p undo l r ha.read hb.read ha.wide_eq hb.wide_eq hq
    prod.left_eq prod.right_eq prod.inverse_eq prod.nonzero⟩

private theorem first : Nonempty (SplitRowCertificate
    (mixed (rep 0).origin) (mixed (rep 0).direction)) := by
  have hA : (rep 0).origin = GlynnSplitRepresentative.line.origin := by
    funext i; fin_cases i <;> decide
  have hB : (rep 0).direction = GlynnSplitRepresentative.line.direction := by
    funext i; fin_cases i <;> decide
  rw [hA, hB]
  exact ⟨GlynnSplitRepresentative.certificate⟩

/-- A split-row basis for each of the 71 representative pencils. -/
theorem representative_certificates (j : Fin 71) :
    Nonempty (SplitRowCertificate (mixed (rep j).origin) (mixed (rep j).direction)) := by
  rcases j with ⟨jv, hjv⟩
  match jv, hjv with
  | 0, _ => exact first
  | 1, _ => exact ofProductsAt height10011 height01248 basisEncoding10011x01248 products10011x01248 (by decide) (by decide)
  | 2, _ => exact ofProductsAt height10011 height01257 basisEncoding10011x01257 products10011x01257 (by decide) (by decide)
  | 3, _ => exact ofProductsAt height10012 height01248 basisEncoding10012x01248 products10012x01248 (by decide) (by decide)
  | 4, _ => exact ofProductsAt height10012 height01257 basisEncoding10012x01257 products10012x01257 (by decide) (by decide)
  | 5, _ => exact ofProductsAt height10013 height01230 basisEncoding10013x01230 products10013x01230 (by decide) (by decide)
  | 6, _ => exact ofProductsAt height10013 height01231 basisEncoding10013x01231 products10013x01231 (by decide) (by decide)
  | 7, _ => exact ofProductsAt height10013 height01235 basisEncoding10013x01235 products10013x01235 (by decide) (by decide)
  | 8, _ => exact ofProductsAt height10013 height01238 basisEncoding10013x01238 products10013x01238 (by decide) (by decide)
  | 9, _ => exact ofProductsAt height10013 height01241 basisEncoding10013x01241 products10013x01241 (by decide) (by decide)
  | 10, _ => exact ofProductsAt height10013 height01255 basisEncoding10013x01255 products10013x01255 (by decide) (by decide)
  | 11, _ => exact ofProductsAt height10013 height01256 basisEncoding10013x01256 products10013x01256 (by decide) (by decide)
  | 12, _ => exact ofProductsAt height10013 height01281 basisEncoding10013x01281 products10013x01281 (by decide) (by decide)
  | 13, _ => exact ofProductsAt height10013 height01707 basisEncoding10013x01707 products10013x01707 (by decide) (by decide)
  | 14, _ => exact ofProductsAt height10013 height01720 basisEncoding10013x01720 products10013x01720 (by decide) (by decide)
  | 15, _ => exact ofProductsAt height10013 height01725 basisEncoding10013x01725 products10013x01725 (by decide) (by decide)
  | 16, _ => exact ofProductsAt height10013 height01730 basisEncoding10013x01730 products10013x01730 (by decide) (by decide)
  | 17, _ => exact ofProductsAt height10013 height01737 basisEncoding10013x01737 products10013x01737 (by decide) (by decide)
  | 18, _ => exact ofProductsAt height10013 height01750 basisEncoding10013x01750 products10013x01750 (by decide) (by decide)
  | 19, _ => exact ofProductsAt height10013 height01782 basisEncoding10013x01782 products10013x01782 (by decide) (by decide)
  | 20, _ => exact ofProductsAt height10014 height01233 basisEncoding10014x01233 products10014x01233 (by decide) (by decide)
  | 21, _ => exact ofProductsAt height10014 height01255 basisEncoding10014x01255 products10014x01255 (by decide) (by decide)
  | 22, _ => exact ofProductsAt height10014 height01701 basisEncoding10014x01701 products10014x01701 (by decide) (by decide)
  | 23, _ => exact ofProductsAt height10014 height01725 basisEncoding10014x01725 products10014x01725 (by decide) (by decide)
  | 24, _ => exact ofProductsAt height10014 height01731 basisEncoding10014x01731 products10014x01731 (by decide) (by decide)
  | 25, _ => exact ofProductsAt height10015 height01255 basisEncoding10015x01255 products10015x01255 (by decide) (by decide)
  | 26, _ => exact ofProductsAt height10015 height01705 basisEncoding10015x01705 products10015x01705 (by decide) (by decide)
  | 27, _ => exact ofProductsAt height10015 height01736 basisEncoding10015x01736 products10015x01736 (by decide) (by decide)
  | 28, _ => exact ofProductsAt height10016 height01244 basisEncoding10016x01244 products10016x01244 (by decide) (by decide)
  | 29, _ => exact ofProductsAt height10016 height01251 basisEncoding10016x01251 products10016x01251 (by decide) (by decide)
  | 30, _ => exact ofProductsAt height10016 height01257 basisEncoding10016x01257 products10016x01257 (by decide) (by decide)
  | 31, _ => exact ofProductsAt height10016 height01287 basisEncoding10016x01287 products10016x01287 (by decide) (by decide)
  | 32, _ => exact ofProductsAt height10016 height01787 basisEncoding10016x01787 products10016x01787 (by decide) (by decide)
  | 33, _ => exact ofProductsAt height10017 height01233 basisEncoding10017x01233 products10017x01233 (by decide) (by decide)
  | 34, _ => exact ofProductsAt height10017 height01236 basisEncoding10017x01236 products10017x01236 (by decide) (by decide)
  | 35, _ => exact ofProductsAt height10017 height01245 basisEncoding10017x01245 products10017x01245 (by decide) (by decide)
  | 36, _ => exact ofProductsAt height10017 height01247 basisEncoding10017x01247 products10017x01247 (by decide) (by decide)
  | 37, _ => exact ofProductsAt height10017 height01255 basisEncoding10017x01255 products10017x01255 (by decide) (by decide)
  | 38, _ => exact ofProductsAt height10017 height01286 basisEncoding10017x01286 products10017x01286 (by decide) (by decide)
  | 39, _ => exact ofProductsAt height10017 height01733 basisEncoding10017x01733 products10017x01733 (by decide) (by decide)
  | 40, _ => exact ofProductsAt height10018 height01230 basisEncoding10018x01230 products10018x01230 (by decide) (by decide)
  | 41, _ => exact ofProductsAt height10018 height01234 basisEncoding10018x01234 products10018x01234 (by decide) (by decide)
  | 42, _ => exact ofProductsAt height10018 height01288 basisEncoding10018x01288 products10018x01288 (by decide) (by decide)
  | 43, _ => exact ofProductsAt height10018 height01735 basisEncoding10018x01735 products10018x01735 (by decide) (by decide)
  | 44, _ => exact ofProductsAt height10018 height01781 basisEncoding10018x01781 products10018x01781 (by decide) (by decide)
  | 45, _ => exact ofProductsAt height10023 height01246 basisEncoding10023x01246 products10023x01246 (by decide) (by decide)
  | 46, _ => exact ofProductsAt height10023 height01265 basisEncoding10023x01265 products10023x01265 (by decide) (by decide)
  | 47, _ => exact ofProductsAt height10023 height01268 basisEncoding10023x01268 products10023x01268 (by decide) (by decide)
  | 48, _ => exact ofProductsAt height10023 height01287 basisEncoding10023x01287 products10023x01287 (by decide) (by decide)
  | 49, _ => exact ofProductsAt height10023 height01728 basisEncoding10023x01728 products10023x01728 (by decide) (by decide)
  | 50, _ => exact ofProductsAt height10023 height01740 basisEncoding10023x01740 products10023x01740 (by decide) (by decide)
  | 51, _ => exact ofProductsAt height10023 height01742 basisEncoding10023x01742 products10023x01742 (by decide) (by decide)
  | 52, _ => exact ofProductsAt height10023 height01858 basisEncoding10023x01858 products10023x01858 (by decide) (by decide)
  | 53, _ => exact ofProductsAt height10023 height01861 basisEncoding10023x01861 products10023x01861 (by decide) (by decide)
  | 54, _ => exact ofProductsAt height10023 height01865 basisEncoding10023x01865 products10023x01865 (by decide) (by decide)
  | 55, _ => exact ofProductsAt height10024 height01234 basisEncoding10024x01234 products10024x01234 (by decide) (by decide)
  | 56, _ => exact ofProductsAt height10024 height01253 basisEncoding10024x01253 products10024x01253 (by decide) (by decide)
  | 57, _ => exact ofProductsAt height10024 height01285 basisEncoding10024x01285 products10024x01285 (by decide) (by decide)
  | 58, _ => exact ofProductsAt height10024 height01753 basisEncoding10024x01753 products10024x01753 (by decide) (by decide)
  | 59, _ => exact ofProductsAt height10034 height01805 basisEncoding10034x01805 products10034x01805 (by decide) (by decide)
  | 60, _ => exact ofProductsAt height10034 height01864 basisEncoding10034x01864 products10034x01864 (by decide) (by decide)
  | 61, _ => exact ofProductsAt height10035 height01806 basisEncoding10035x01806 products10035x01806 (by decide) (by decide)
  | 62, _ => exact ofProductsAt height10037 height01711 basisEncoding10037x01711 products10037x01711 (by decide) (by decide)
  | 63, _ => exact ofProductsAt height10037 height01777 basisEncoding10037x01777 products10037x01777 (by decide) (by decide)
  | 64, _ => exact ofProductsAt height10102 height01245 basisEncoding10102x01245 products10102x01245 (by decide) (by decide)
  | 65, _ => exact ofProductsAt height10102 height01267 basisEncoding10102x01267 products10102x01267 (by decide) (by decide)
  | 66, _ => exact ofProductsAt height10102 height01286 basisEncoding10102x01286 products10102x01286 (by decide) (by decide)
  | 67, _ => exact ofProductsAt height10103 height01288 basisEncoding10103x01288 products10103x01288 (by decide) (by decide)
  | 68, _ => exact ofProductsAt height10103 height01862 basisEncoding10103x01862 products10103x01862 (by decide) (by decide)
  | 69, _ => exact ofProductsAt height10105 height01266 basisEncoding10105x01266 products10105x01266 (by decide) (by decide)
  | 70, _ => exact ofProductsAt height10105 height01463 basisEncoding10105x01463 products10105x01463 (by decide) (by decide)
  | _ + 71, hjv => omega

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs
