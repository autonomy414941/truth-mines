import TruthMines.FanSubfieldObstruction.GlynnFastProduct
import TruthMines.FanSubfieldObstruction.GlynnSplitRepresentative
import TruthMines.FanSubfieldObstruction.GlynnSplit.BasisEncodings
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10011
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10012
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10013
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10014
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10015
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10016
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10017
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10018
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10023
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10024
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10034
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10035
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10037
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10102
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10103
import TruthMines.FanSubfieldObstruction.GlynnSplit.Products10105
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0123
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0124
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0125
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0126
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0128
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height014
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0170
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0171
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0172
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0173
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0174
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0175
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0177
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0178
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height018
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height1001
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height1002
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height1003
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height101

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

open GlynnBoundary GlynnPacked GlynnOrbitTable GlynnSplitWords

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ofProducts {u v : Nat} {a b q : Nat → Nat × Nat} {p undo l r : Nat → Nat}
    (ha : HeightCheck u a) (hb : HeightCheck v b)
    (hq : ∀ j : Fin 77, wide q j.val = GlynnFast.encode (cached q j))
    (prod : Products a b q p undo l r) :
    SplitRowCertificate (mixed (decode u)) (mixed (decode v)) :=
  GlynnFast.split _ _ (cached a) (cached b) (cached q) (wide a) (wide b) (wide q)
    p undo l r ha.read hb.read ha.wide_eq hb.wide_eq hq
    prod.left_eq prod.right_eq prod.inverse_eq prod.nonzero

private theorem first : Nonempty (SplitRowCertificate
    (mixed (rep 0).origin) (mixed (rep 0).direction)) := by
  have hA : (rep 0).origin = GlynnSplitRepresentative.line.origin := funext (by decide +kernel)
  have hB : (rep 0).direction = GlynnSplitRepresentative.line.direction := funext (by decide +kernel)
  rw [hA, hB]
  exact ⟨GlynnSplitRepresentative.certificate⟩

/-- A split-row basis for each of the 71 representative pencils. -/
theorem representative_certificates (j : Fin 71) :
    Nonempty (SplitRowCertificate (mixed (rep j).origin) (mixed (rep j).direction)) := by
  fin_cases j
  · exact first
  · exact ⟨ofProducts height10011 height01248 basisEncoding10011x01248 products10011x01248⟩
  · exact ⟨ofProducts height10011 height01257 basisEncoding10011x01257 products10011x01257⟩
  · exact ⟨ofProducts height10012 height01248 basisEncoding10012x01248 products10012x01248⟩
  · exact ⟨ofProducts height10012 height01257 basisEncoding10012x01257 products10012x01257⟩
  · exact ⟨ofProducts height10013 height01230 basisEncoding10013x01230 products10013x01230⟩
  · exact ⟨ofProducts height10013 height01231 basisEncoding10013x01231 products10013x01231⟩
  · exact ⟨ofProducts height10013 height01235 basisEncoding10013x01235 products10013x01235⟩
  · exact ⟨ofProducts height10013 height01238 basisEncoding10013x01238 products10013x01238⟩
  · exact ⟨ofProducts height10013 height01241 basisEncoding10013x01241 products10013x01241⟩
  · exact ⟨ofProducts height10013 height01255 basisEncoding10013x01255 products10013x01255⟩
  · exact ⟨ofProducts height10013 height01256 basisEncoding10013x01256 products10013x01256⟩
  · exact ⟨ofProducts height10013 height01281 basisEncoding10013x01281 products10013x01281⟩
  · exact ⟨ofProducts height10013 height01707 basisEncoding10013x01707 products10013x01707⟩
  · exact ⟨ofProducts height10013 height01720 basisEncoding10013x01720 products10013x01720⟩
  · exact ⟨ofProducts height10013 height01725 basisEncoding10013x01725 products10013x01725⟩
  · exact ⟨ofProducts height10013 height01730 basisEncoding10013x01730 products10013x01730⟩
  · exact ⟨ofProducts height10013 height01737 basisEncoding10013x01737 products10013x01737⟩
  · exact ⟨ofProducts height10013 height01750 basisEncoding10013x01750 products10013x01750⟩
  · exact ⟨ofProducts height10013 height01782 basisEncoding10013x01782 products10013x01782⟩
  · exact ⟨ofProducts height10014 height01233 basisEncoding10014x01233 products10014x01233⟩
  · exact ⟨ofProducts height10014 height01255 basisEncoding10014x01255 products10014x01255⟩
  · exact ⟨ofProducts height10014 height01701 basisEncoding10014x01701 products10014x01701⟩
  · exact ⟨ofProducts height10014 height01725 basisEncoding10014x01725 products10014x01725⟩
  · exact ⟨ofProducts height10014 height01731 basisEncoding10014x01731 products10014x01731⟩
  · exact ⟨ofProducts height10015 height01255 basisEncoding10015x01255 products10015x01255⟩
  · exact ⟨ofProducts height10015 height01705 basisEncoding10015x01705 products10015x01705⟩
  · exact ⟨ofProducts height10015 height01736 basisEncoding10015x01736 products10015x01736⟩
  · exact ⟨ofProducts height10016 height01244 basisEncoding10016x01244 products10016x01244⟩
  · exact ⟨ofProducts height10016 height01251 basisEncoding10016x01251 products10016x01251⟩
  · exact ⟨ofProducts height10016 height01257 basisEncoding10016x01257 products10016x01257⟩
  · exact ⟨ofProducts height10016 height01287 basisEncoding10016x01287 products10016x01287⟩
  · exact ⟨ofProducts height10016 height01787 basisEncoding10016x01787 products10016x01787⟩
  · exact ⟨ofProducts height10017 height01233 basisEncoding10017x01233 products10017x01233⟩
  · exact ⟨ofProducts height10017 height01236 basisEncoding10017x01236 products10017x01236⟩
  · exact ⟨ofProducts height10017 height01245 basisEncoding10017x01245 products10017x01245⟩
  · exact ⟨ofProducts height10017 height01247 basisEncoding10017x01247 products10017x01247⟩
  · exact ⟨ofProducts height10017 height01255 basisEncoding10017x01255 products10017x01255⟩
  · exact ⟨ofProducts height10017 height01286 basisEncoding10017x01286 products10017x01286⟩
  · exact ⟨ofProducts height10017 height01733 basisEncoding10017x01733 products10017x01733⟩
  · exact ⟨ofProducts height10018 height01230 basisEncoding10018x01230 products10018x01230⟩
  · exact ⟨ofProducts height10018 height01234 basisEncoding10018x01234 products10018x01234⟩
  · exact ⟨ofProducts height10018 height01288 basisEncoding10018x01288 products10018x01288⟩
  · exact ⟨ofProducts height10018 height01735 basisEncoding10018x01735 products10018x01735⟩
  · exact ⟨ofProducts height10018 height01781 basisEncoding10018x01781 products10018x01781⟩
  · exact ⟨ofProducts height10023 height01246 basisEncoding10023x01246 products10023x01246⟩
  · exact ⟨ofProducts height10023 height01265 basisEncoding10023x01265 products10023x01265⟩
  · exact ⟨ofProducts height10023 height01268 basisEncoding10023x01268 products10023x01268⟩
  · exact ⟨ofProducts height10023 height01287 basisEncoding10023x01287 products10023x01287⟩
  · exact ⟨ofProducts height10023 height01728 basisEncoding10023x01728 products10023x01728⟩
  · exact ⟨ofProducts height10023 height01740 basisEncoding10023x01740 products10023x01740⟩
  · exact ⟨ofProducts height10023 height01742 basisEncoding10023x01742 products10023x01742⟩
  · exact ⟨ofProducts height10023 height01858 basisEncoding10023x01858 products10023x01858⟩
  · exact ⟨ofProducts height10023 height01861 basisEncoding10023x01861 products10023x01861⟩
  · exact ⟨ofProducts height10023 height01865 basisEncoding10023x01865 products10023x01865⟩
  · exact ⟨ofProducts height10024 height01234 basisEncoding10024x01234 products10024x01234⟩
  · exact ⟨ofProducts height10024 height01253 basisEncoding10024x01253 products10024x01253⟩
  · exact ⟨ofProducts height10024 height01285 basisEncoding10024x01285 products10024x01285⟩
  · exact ⟨ofProducts height10024 height01753 basisEncoding10024x01753 products10024x01753⟩
  · exact ⟨ofProducts height10034 height01805 basisEncoding10034x01805 products10034x01805⟩
  · exact ⟨ofProducts height10034 height01864 basisEncoding10034x01864 products10034x01864⟩
  · exact ⟨ofProducts height10035 height01806 basisEncoding10035x01806 products10035x01806⟩
  · exact ⟨ofProducts height10037 height01711 basisEncoding10037x01711 products10037x01711⟩
  · exact ⟨ofProducts height10037 height01777 basisEncoding10037x01777 products10037x01777⟩
  · exact ⟨ofProducts height10102 height01245 basisEncoding10102x01245 products10102x01245⟩
  · exact ⟨ofProducts height10102 height01267 basisEncoding10102x01267 products10102x01267⟩
  · exact ⟨ofProducts height10102 height01286 basisEncoding10102x01286 products10102x01286⟩
  · exact ⟨ofProducts height10103 height01288 basisEncoding10103x01288 products10103x01288⟩
  · exact ⟨ofProducts height10103 height01862 basisEncoding10103x01862 products10103x01862⟩
  · exact ⟨ofProducts height10105 height01266 basisEncoding10105x01266 products10105x01266⟩
  · exact ⟨ofProducts height10105 height01463 basisEncoding10105x01463 products10105x01463⟩

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs
