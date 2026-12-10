import TruthMines.MulticolorRamsey.SubBoundReductions

/-!
# Four-Color Ramsey Threshold `R(3, 3, 4, 4) ≤ 429` and Four/Five-Color Corollaries

The certificate for `R(3, 3, 4, 4) ≤ 429` uses only `R(3, 3, 4) ≤ 30`. Neighborhood recurrences give the four- and five-color corollaries below.
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

open scoped BigOperators

private def fourColorThresholdTarget : Fin 4 → ℕ := ![3, 3, 4, 4]

private def fourColorThresholdDegCap : Fin 4 → ℕ := ![76, 76, 153, 153]

private def fourColorThresholdSubBounds : Fin 11 → (Fin 4 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 3, 3, 4], 30)
  | ⟨1, _⟩ => (![2, 3, 4, 3], 30)
  | ⟨2, _⟩ => (![2, 2, 3, 4], 9)
  | ⟨3, _⟩ => (![2, 2, 4, 4], 18)
  | ⟨4, _⟩ => (![3, 2, 3, 4], 30)
  | ⟨5, _⟩ => (![3, 3, 2, 4], 30)
  | ⟨6, _⟩ => (![3, 2, 2, 4], 9)
  | ⟨7, _⟩ => (![2, 3, 3, 3], 17)
  | ⟨8, _⟩ => (![3, 2, 3, 3], 17)
  | ⟨9, _⟩ => (![3, 3, 2, 3], 17)
  | ⟨10, _⟩ => (![3, 3, 4, 2], 30)

private def fourColorThresholdSPos : Quad (Quad (Quad ℕ)) := ⟨⟨⟨165526890796253, 41022860731233, 0, 0⟩, ⟨41022860731233, 41022860731233, 0, 0⟩, ⟨0, 0, 11491470426833, 22248227119330⟩, ⟨0, 0, 22248227119330, 11491470426833⟩⟩, ⟨⟨41022860731233, 41022860731233, 0, 0⟩, ⟨41022860731233, 165526890796253, 0, 0⟩, ⟨0, 0, 11491470426833, 22248227119330⟩, ⟨0, 0, 22248227119330, 11491470426833⟩⟩, ⟨⟨0, 0, 11491470426833, 22248227119330⟩, ⟨0, 0, 11491470426833, 22248227119330⟩, ⟨11491470426833, 11491470426833, 0, 39746617810982⟩, ⟨22248227119330, 22248227119330, 39746617810982, 39746617810982⟩⟩, ⟨⟨0, 0, 22248227119330, 11491470426833⟩, ⟨0, 0, 22248227119330, 11491470426833⟩, ⟨22248227119330, 22248227119330, 39746617810982, 39746617810982⟩, ⟨11491470426833, 11491470426833, 39746617810982, 0⟩⟩⟩

private def fourColorThresholdSNeg : Quad (Quad (Quad ℕ)) := ⟨⟨⟨0, 0, 68560083658527, 68560083658527⟩, ⟨0, 0, 1335527295605, 1335527295605⟩, ⟨68560083658527, 1335527295605, 0, 0⟩, ⟨68560083658527, 1335527295605, 0, 0⟩⟩, ⟨⟨0, 0, 1335527295605, 1335527295605⟩, ⟨0, 0, 68560083658527, 68560083658527⟩, ⟨1335527295605, 68560083658527, 0, 0⟩, ⟨1335527295605, 68560083658527, 0, 0⟩⟩, ⟨⟨68560083658527, 1335527295605, 0, 0⟩, ⟨1335527295605, 68560083658527, 0, 0⟩, ⟨0, 0, 154246527198115, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨68560083658527, 1335527295605, 0, 0⟩, ⟨1335527295605, 68560083658527, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 154246527198115⟩⟩⟩

private def fourColorThresholdCaps : Quad (Quad (Quad (List CapNat))) := ⟨⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[⟨1281253937101, (some 0), none, (some 2), 29, 0, ⟨1, 0, 4, 0⟩⟩, ⟨1192183348155, (some 0), none, (some 3), 29, 1, ⟨1, 0, 0, 4⟩⟩, ⟨1733024303072, none, (some 2), (some 0), 28, 0, ⟨4, 0, 2, 0⟩⟩, ⟨641326505053, (some 1), (some 2), (some 0), 8, 2, ⟨4, 1, 2, 0⟩⟩], [], [], []⟩, ⟨[⟨985045908520, none, (some 0), (some 2), 29, 0, ⟨2, 0, 4, 0⟩⟩, ⟨2137190775383, none, (some 0), (some 3), 29, 1, ⟨2, 0, 0, 4⟩⟩, ⟨2876467718249, (some 0), (some 2), none, 29, 0, ⟨1, 0, 2, 0⟩⟩, ⟨639344730987, (some 0), (some 2), (some 1), 8, 2, ⟨1, 4, 2, 0⟩⟩, ⟨3299113448954, none, (some 3), (some 0), 29, 1, ⟨4, 0, 0, 2⟩⟩, ⟨934094111, (some 1), (some 0), none, 16, 3, ⟨2, 1, 0, 0⟩⟩, ⟨3131008591050, (some 1), (some 2), none, 29, 4, ⟨0, 1, 2, 0⟩⟩, ⟨2999886697811, (some 2), (some 2), none, 29, 5, ⟨0, 0, 3, 0⟩⟩], [], [], []⟩, ⟨[⟨6170843584, (some 1), none, (some 2), 29, 4, ⟨0, 1, 4, 0⟩⟩, ⟨4136074649046, (some 2), (some 0), none, 28, 0, ⟨2, 0, 1, 0⟩⟩, ⟨1556769884701, (some 2), none, (some 1), 29, 4, ⟨0, 4, 1, 0⟩⟩, ⟨643308279119, (some 2), (some 0), (some 1), 8, 2, ⟨2, 4, 1, 0⟩⟩, ⟨20751743065, (some 2), none, (some 2), 29, 5, ⟨0, 0, 5, 0⟩⟩, ⟨3963548131, (some 2), (some 1), (some 2), 8, 6, ⟨0, 2, 5, 0⟩⟩], [], [⟨5123437462117, (some 0), none, (some 2), 29, 0, ⟨1, 0, 4, 0⟩⟩, ⟨1149879626052, none, (some 2), (some 2), 28, 5, ⟨0, 0, 6, 0⟩⟩], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[⟨5058463164810, none, (some 0), (some 2), 29, 0, ⟨2, 0, 4, 0⟩⟩, ⟨3208473015109, none, (some 0), (some 3), 29, 1, ⟨2, 0, 0, 4⟩⟩, ⟨67058950727, (some 0), (some 3), (some 2), 16, 7, ⟨1, 0, 4, 2⟩⟩, ⟨180314817713, (some 1), none, (some 2), 29, 4, ⟨0, 1, 4, 0⟩⟩, ⟨65077176661, (some 1), (some 3), (some 2), 16, 8, ⟨0, 1, 4, 2⟩⟩, ⟨3108396099924, (some 2), none, (some 1), 29, 4, ⟨0, 4, 1, 0⟩⟩, ⟨639344730987, (some 2), (some 0), (some 1), 8, 2, ⟨2, 4, 1, 0⟩⟩, ⟨611489463622, (some 2), none, (some 2), 29, 5, ⟨0, 0, 5, 0⟩⟩, ⟨3963548131, (some 2), (some 3), (some 0), 16, 7, ⟨4, 0, 1, 2⟩⟩], [], [⟨4102905374023, (some 0), none, (some 2), 29, 0, ⟨1, 0, 4, 0⟩⟩, ⟨557230624716, none, (some 2), (some 0), 29, 0, ⟨4, 0, 2, 0⟩⟩, ⟨2298434333017, none, (some 2), (some 2), 29, 5, ⟨0, 0, 6, 0⟩⟩, ⟨123472709047, (some 0), (some 3), none, 29, 1, ⟨1, 0, 0, 2⟩⟩, ⟨131475536033, (some 0), (some 3), (some 2), 16, 7, ⟨1, 0, 4, 2⟩⟩, ⟨660591355, (some 2), (some 3), (some 2), 16, 9, ⟨0, 0, 5, 2⟩⟩, ⟨1181952307807, (some 3), (some 3), none, 29, 10, ⟨0, 0, 0, 3⟩⟩], []⟩, ⟨[], [], [], []⟩⟩⟩

private def fourColorThresholdSqs : Quad (List SqNat) := ⟨[⟨6082319, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 67⟩, ⟨true, 67⟩⟩, ⟨⟨false, 0⟩, ⟨true, 67⟩, ⟨false, 0⟩, ⟨true, 105⟩⟩, ⟨⟨false, 0⟩, ⟨false, 67⟩, ⟨false, 105⟩, ⟨false, 0⟩⟩⟩⟩, ⟨853728, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 92⟩, ⟨true, 92⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 13⟩, ⟨true, 13⟩⟩, ⟨⟨false, 92⟩, ⟨false, 13⟩, ⟨true, 51⟩, ⟨false, 0⟩⟩, ⟨⟨true, 92⟩, ⟨true, 13⟩, ⟨false, 0⟩, ⟨false, 51⟩⟩⟩⟩, ⟨1218168, ⟨⟨⟨false, 0⟩, ⟨true, 132⟩, ⟨true, 8⟩, ⟨true, 8⟩⟩, ⟨⟨true, 132⟩, ⟨false, 40⟩, ⟨false, 27⟩, ⟨false, 27⟩⟩, ⟨⟨true, 8⟩, ⟨false, 27⟩, ⟨false, 10⟩, ⟨false, 6⟩⟩, ⟨⟨true, 8⟩, ⟨false, 27⟩, ⟨false, 6⟩, ⟨false, 10⟩⟩⟩⟩, ⟨3678698, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 100⟩, ⟨true, 100⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 100⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 100⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨22713909, ⟨⟨⟨false, 0⟩, ⟨false, 93⟩, ⟨false, 74⟩, ⟨false, 74⟩⟩, ⟨⟨true, 93⟩, ⟨false, 0⟩, ⟨false, 16⟩, ⟨false, 16⟩⟩, ⟨⟨true, 74⟩, ⟨true, 16⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 74⟩, ⟨true, 16⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨3552483, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 36⟩, ⟨true, 36⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 91⟩, ⟨true, 91⟩⟩, ⟨⟨false, 36⟩, ⟨false, 91⟩, ⟨true, 30⟩, ⟨false, 0⟩⟩, ⟨⟨true, 36⟩, ⟨true, 91⟩, ⟨false, 0⟩, ⟨false, 30⟩⟩⟩⟩, ⟨5108087, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 70⟩, ⟨true, 70⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 71⟩, ⟨true, 71⟩⟩, ⟨⟨true, 70⟩, ⟨true, 71⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 70⟩, ⟨false, 71⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨19497338, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 36⟩, ⟨false, 36⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 62⟩, ⟨true, 62⟩⟩, ⟨⟨true, 36⟩, ⟨false, 62⟩, ⟨false, 98⟩, ⟨false, 0⟩⟩, ⟨⟨false, 36⟩, ⟨true, 62⟩, ⟨false, 0⟩, ⟨true, 98⟩⟩⟩⟩, ⟨10374590, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨false, 78⟩, ⟨false, 78⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨true, 43⟩, ⟨true, 43⟩⟩, ⟨⟨true, 78⟩, ⟨false, 43⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 78⟩, ⟨false, 43⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨1268784, ⟨⟨⟨false, 0⟩, ⟨false, 127⟩, ⟨false, 19⟩, ⟨false, 19⟩⟩, ⟨⟨false, 127⟩, ⟨false, 12⟩, ⟨true, 37⟩, ⟨true, 37⟩⟩, ⟨⟨false, 19⟩, ⟨true, 37⟩, ⟨true, 20⟩, ⟨false, 2⟩⟩, ⟨⟨false, 19⟩, ⟨true, 37⟩, ⟨false, 2⟩, ⟨true, 20⟩⟩⟩⟩, ⟨12854164, ⟨⟨⟨false, 0⟩, ⟨true, 38⟩, ⟨false, 50⟩, ⟨false, 50⟩⟩, ⟨⟨true, 38⟩, ⟨true, 127⟩, ⟨true, 52⟩, ⟨true, 52⟩⟩, ⟨⟨false, 50⟩, ⟨true, 52⟩, ⟨false, 10⟩, ⟨false, 6⟩⟩, ⟨⟨false, 50⟩, ⟨true, 52⟩, ⟨false, 6⟩, ⟨false, 10⟩⟩⟩⟩, ⟨7519275, ⟨⟨⟨false, 0⟩, ⟨false, 115⟩, ⟨false, 33⟩, ⟨false, 33⟩⟩, ⟨⟨false, 115⟩, ⟨false, 20⟩, ⟨true, 42⟩, ⟨true, 42⟩⟩, ⟨⟨false, 33⟩, ⟨true, 42⟩, ⟨true, 26⟩, ⟨false, 7⟩⟩, ⟨⟨false, 33⟩, ⟨true, 42⟩, ⟨false, 7⟩, ⟨true, 26⟩⟩⟩⟩, ⟨42431480, ⟨⟨⟨false, 0⟩, ⟨false, 48⟩, ⟨false, 76⟩, ⟨false, 76⟩⟩, ⟨⟨true, 48⟩, ⟨false, 0⟩, ⟨false, 56⟩, ⟨false, 56⟩⟩, ⟨⟨true, 76⟩, ⟨true, 56⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 76⟩, ⟨true, 56⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨10591043, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 37⟩, ⟨true, 37⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 82⟩, ⟨true, 82⟩⟩, ⟨⟨true, 37⟩, ⟨true, 82⟩, ⟨false, 0⟩, ⟨true, 61⟩⟩, ⟨⟨false, 37⟩, ⟨false, 82⟩, ⟨false, 61⟩, ⟨false, 0⟩⟩⟩⟩, ⟨4032126, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 58⟩, ⟨true, 58⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 70⟩, ⟨true, 70⟩⟩, ⟨⟨false, 58⟩, ⟨false, 70⟩, ⟨false, 60⟩, ⟨false, 0⟩⟩, ⟨⟨true, 58⟩, ⟨true, 70⟩, ⟨false, 0⟩, ⟨true, 60⟩⟩⟩⟩, ⟨21432129, ⟨⟨⟨false, 0⟩, ⟨true, 124⟩, ⟨true, 26⟩, ⟨true, 26⟩⟩, ⟨⟨true, 124⟩, ⟨true, 51⟩, ⟨false, 18⟩, ⟨false, 18⟩⟩, ⟨⟨true, 26⟩, ⟨false, 18⟩, ⟨false, 33⟩, ⟨false, 14⟩⟩, ⟨⟨true, 26⟩, ⟨false, 18⟩, ⟨false, 14⟩, ⟨false, 33⟩⟩⟩⟩], [], [⟨487934, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 29⟩, ⟨false, 88⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 29⟩, ⟨false, 88⟩⟩, ⟨⟨true, 29⟩, ⟨true, 29⟩, ⟨false, 0⟩, ⟨false, 52⟩⟩, ⟨⟨true, 88⟩, ⟨true, 88⟩, ⟨true, 52⟩, ⟨false, 0⟩⟩⟩⟩, ⟨13597242, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 100⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 100⟩, ⟨false, 0⟩⟩, ⟨⟨false, 100⟩, ⟨false, 100⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨26992513, ⟨⟨⟨true, 110⟩, ⟨false, 0⟩, ⟨false, 21⟩, ⟨true, 59⟩⟩, ⟨⟨false, 0⟩, ⟨false, 110⟩, ⟨true, 21⟩, ⟨false, 59⟩⟩, ⟨⟨false, 21⟩, ⟨true, 21⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 59⟩, ⟨false, 59⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨16795768, ⟨⟨⟨false, 0⟩, ⟨false, 115⟩, ⟨false, 0⟩, ⟨false, 58⟩⟩, ⟨⟨true, 115⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 58⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 58⟩, ⟨false, 58⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨493018, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 3⟩, ⟨true, 55⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 3⟩, ⟨true, 55⟩⟩, ⟨⟨false, 3⟩, ⟨false, 3⟩, ⟨false, 0⟩, ⟨true, 118⟩⟩, ⟨⟨false, 55⟩, ⟨false, 55⟩, ⟨false, 118⟩, ⟨false, 0⟩⟩⟩⟩, ⟨373638, ⟨⟨⟨true, 14⟩, ⟨false, 11⟩, ⟨true, 43⟩, ⟨true, 43⟩⟩, ⟨⟨false, 11⟩, ⟨true, 14⟩, ⟨true, 43⟩, ⟨true, 43⟩⟩, ⟨⟨true, 43⟩, ⟨true, 43⟩, ⟨true, 43⟩, ⟨false, 102⟩⟩, ⟨⟨true, 43⟩, ⟨true, 43⟩, ⟨false, 102⟩, ⟨true, 46⟩⟩⟩⟩, ⟨11790565, ⟨⟨⟨false, 0⟩, ⟨false, 105⟩, ⟨true, 35⟩, ⟨false, 57⟩⟩, ⟨⟨true, 105⟩, ⟨false, 0⟩, ⟨false, 35⟩, ⟨true, 57⟩⟩, ⟨⟨false, 35⟩, ⟨true, 35⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 57⟩, ⟨false, 57⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨418553, ⟨⟨⟨true, 88⟩, ⟨false, 0⟩, ⟨false, 65⟩, ⟨true, 45⟩⟩, ⟨⟨false, 0⟩, ⟨false, 88⟩, ⟨true, 65⟩, ⟨false, 45⟩⟩, ⟨⟨false, 65⟩, ⟨true, 65⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 45⟩, ⟨false, 45⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], []⟩

private def fourColorThresholdCols : List (Quad ℕ) := [⟨0, 1, 2, 3⟩, ⟨0, 1, 3, 2⟩, ⟨1, 0, 2, 3⟩, ⟨1, 0, 3, 2⟩]

private def fourColorThresholdReps : List RawPat := [⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 1, 2, 3⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 0, 2, 2, 3⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 1, 2, 3⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 0, 3⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 1, 3⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 1, 2, 2, 3⟩, ⟨0, 0, 1, 2, 3, 3⟩, ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 1, 2, 3⟩, ⟨0, 0, 2, 1, 3, 3⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 0, 3⟩, ⟨0, 0, 2, 2, 1, 1⟩, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 1, 3⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 0, 2, 2, 2, 3⟩, ⟨0, 0, 2, 2, 3, 3⟩, ⟨0, 0, 2, 3, 0, 0⟩, ⟨0, 0, 2, 3, 0, 1⟩, ⟨0, 0, 2, 3, 0, 2⟩, ⟨0, 0, 2, 3, 1, 1⟩, ⟨0, 0, 2, 3, 1, 2⟩, ⟨0, 0, 2, 3, 1, 3⟩, ⟨0, 0, 2, 3, 2, 2⟩, ⟨0, 0, 2, 3, 2, 3⟩, ⟨0, 0, 2, 3, 3, 3⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 1, 3⟩, ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 1, 2, 2, 2, 3⟩, ⟨0, 1, 2, 2, 3, 3⟩, ⟨0, 1, 2, 3, 1, 0⟩, ⟨0, 1, 2, 3, 1, 2⟩, ⟨0, 1, 2, 3, 2, 2⟩, ⟨0, 1, 2, 3, 2, 3⟩, ⟨0, 1, 2, 3, 3, 3⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩, ⟨0, 2, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 3⟩, ⟨0, 2, 2, 2, 3, 0⟩, ⟨0, 2, 2, 2, 3, 1⟩, ⟨0, 2, 2, 2, 3, 2⟩, ⟨0, 2, 2, 2, 3, 3⟩, ⟨0, 2, 2, 3, 3, 0⟩, ⟨0, 2, 2, 3, 3, 1⟩, ⟨0, 2, 2, 3, 3, 2⟩, ⟨0, 2, 3, 2, 3, 2⟩, ⟨0, 2, 3, 3, 2, 0⟩, ⟨0, 2, 3, 3, 2, 1⟩, ⟨0, 2, 3, 3, 2, 2⟩, ⟨2, 2, 2, 2, 2, 3⟩, ⟨2, 2, 2, 2, 3, 3⟩, ⟨2, 2, 2, 3, 3, 3⟩, ⟨2, 2, 3, 3, 2, 2⟩, ⟨2, 2, 3, 3, 2, 3⟩]

private def fourColorThresholdRepsTree : BinLookup RawPat := (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 2⟩) (.leaf ⟨0, 2, 3, 3, 2, 0⟩)) (.leaf ⟨0, 0, 2, 3, 0, 0⟩)) (.node (.leaf ⟨0, 0, 1, 2, 2, 2⟩) (.leaf ⟨0, 1, 2, 3, 1, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 0, 2, 3, 3, 3⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 2⟩) (.leaf ⟨0, 2, 2, 2, 3, 0⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 2, 2, 3⟩) (.leaf ⟨2, 2, 2, 2, 3, 3⟩)) (.leaf ⟨0, 0, 2, 3, 1, 2⟩)) (.node (.leaf ⟨0, 0, 2, 1, 2, 3⟩) (.leaf ⟨0, 2, 2, 2, 2, 0⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 2⟩) (.leaf ⟨0, 1, 2, 2, 2, 2⟩)) (.node (.leaf ⟨0, 0, 2, 2, 1, 3⟩) (.leaf ⟨0, 2, 2, 3, 3, 0⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 2, 3⟩) (.leaf ⟨0, 2, 3, 3, 2, 2⟩)) (.leaf ⟨0, 0, 2, 3, 0, 2⟩)) (.node (.leaf ⟨0, 0, 1, 2, 3, 3⟩) (.leaf ⟨0, 1, 2, 3, 2, 3⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 2, 3⟩) (.leaf ⟨0, 1, 2, 2, 1, 2⟩)) (.node (.leaf ⟨0, 0, 2, 2, 1, 1⟩) (.leaf ⟨0, 2, 2, 2, 3, 2⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨2, 2, 3, 3, 2, 2⟩)) (.leaf ⟨0, 0, 2, 3, 2, 2⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 0⟩) (.leaf ⟨0, 2, 2, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 1, 2⟩) (.leaf ⟨0, 1, 2, 2, 3, 3⟩)) (.node (.leaf ⟨0, 0, 2, 2, 2, 3⟩) (.leaf ⟨0, 2, 2, 3, 3, 2⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 2, 2⟩) (.leaf ⟨0, 2, 3, 3, 2, 1⟩)) (.leaf ⟨0, 0, 2, 3, 0, 1⟩)) (.node (.leaf ⟨0, 0, 1, 2, 2, 3⟩) (.leaf ⟨0, 1, 2, 3, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 0⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 3⟩) (.leaf ⟨0, 2, 2, 2, 3, 1⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 0⟩) (.leaf ⟨2, 2, 2, 3, 3, 3⟩)) (.leaf ⟨0, 0, 2, 3, 1, 3⟩)) (.node (.leaf ⟨0, 0, 2, 1, 3, 3⟩) (.leaf ⟨0, 2, 2, 2, 2, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 3⟩) (.leaf ⟨0, 1, 2, 2, 2, 3⟩)) (.node (.leaf ⟨0, 0, 2, 2, 2, 2⟩) (.leaf ⟨0, 2, 2, 3, 3, 1⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 2, 2, 2⟩) (.leaf ⟨2, 2, 2, 2, 2, 3⟩)) (.leaf ⟨0, 0, 2, 3, 1, 1⟩)) (.node (.leaf ⟨0, 0, 2, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 3, 3, 3⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 0⟩) (.leaf ⟨0, 1, 2, 2, 1, 3⟩)) (.node (.leaf ⟨0, 0, 2, 2, 1, 2⟩) (.leaf ⟨0, 2, 2, 2, 3, 3⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 2⟩) (.leaf ⟨2, 2, 3, 3, 2, 3⟩)) (.leaf ⟨0, 0, 2, 3, 2, 3⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 1⟩) (.leaf ⟨0, 2, 2, 2, 2, 3⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 1, 3⟩) (.leaf ⟨0, 1, 2, 3, 1, 0⟩)) (.node (.leaf ⟨0, 0, 2, 2, 3, 3⟩) (.leaf ⟨0, 2, 3, 2, 3, 2⟩)))))))

private def fourColorThresholdColsTree : BinLookup (Quad ℕ) := (.node (.node (.leaf ⟨0, 1, 2, 3⟩) (.leaf ⟨1, 0, 2, 3⟩)) (.node (.leaf ⟨0, 1, 3, 2⟩) (.leaf ⟨1, 0, 3, 2⟩)))

private def fourColorThresholdWitGrid : Quad (Quad (Quad (Quad ℕ))) := ⟨⟨⟨⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x12002020022ffff020001000002ffff00200000ffffffffffffffffffffffff, 0x42304020204ffff040003000104ffff020101010003ffffffffffffffffffff, 0x32004200124ffff042204030205ffff012102030023ffffffffffffffffffff⟩, ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x9200a02082207220a0009000802070208200800ffff06020720070006000500, 0x120011020f020d02110010000e020c020f000e00004908490d000c00084b0b00, 0x102011200e220c22112212200f220d220e200f20006908690c200d20086b0b20⟩, ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x150014020f740d0a140013000e540c0a0f720e52ffff08520d070c0708540b07, 0x1f001e021c0219021e001d001b0218021c001b001a0017021900180017001600, 0x280027022502222a270026002402220225002400230021022227220021002000⟩, ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x132014200e740c2a142215200f540d2a0e720f52ffff08720c270d2708740b27, 0x2620272024222222272228202522220a242025202320210a2220220721072007, 0x1d201e201b2218221e221f201c2219221b201c201a2017221820192017201620⟩⟩, ⟨⟨0xc210d21086a0b210d010c01084a0b010721070106010501ffffffffffffffff, 0xe210f21006808680f010e010048084808210801ffff0603ffffffffffffffff, 0x112312210f230d23110110010e030c030a01090108030703ffffffffffffffff, 0x102111210e230c23120111030f030d0309210a0308230723ffffffffffffffff⟩, ⟨0xe640f44ffff08640f640e44ffff084408260806ffff060c00260006ffffffff, 0xc640d44ffff07640d640c44ffff07440b640b44ffff054408270807ffff060d, 0x11651144ffff0a4412641044ffff09440d650c45ffff07450f650e45ffff0845, 0x10641244ffff096411641145ffff0a450c650d45ffff07650e650f45ffff0865⟩, ⟨0x142c15260f4a0d34140613060e4a0c140a060906080c070c02060106000cffff, 0x146e144802480a4815681348014809480d720c52ffff074e0f070e07004e084e, 0x2e002d421c4a2b422d002c001b4a2a422b002a00175029001c071b071a07170d, 0x33003242246a306a32003100256a30423027300021572f002427252723272115⟩, ⟨0x132614260e6a0c341506140c0f6a0d1409260a0c082c072c0126020c002cffff, 0x13681548016809681468144e024e0a4e0c720d52ffff076e0e270f27006e086e, 0x31203220254a306232623320244a304a3020300721502f07250724072307210d, 0x2c202d201b6a2a622d622e201c6a2b622a202b20177029201b271c271a27172d⟩⟩, ⟨⟨0x222622012101200119011801170116010d060c0608550b06ffffffffffffffff, 0x25012401230121031c011b011a0117030f730e53ffff0853ffffffffffffffff, 0x27012601240322031e011d011b031803140113010e550c0bffffffffffffffff, 0x280127032503222b1f011e031c031903150114030f750d0bffffffffffffffff⟩, ⟨0x24262526232621141c061b061a06170c0f060e06004f084f02070107000dffff, 0x3026300121562f012b012a01175129010d730c53ffff074f0a070907080d070d, 0x32013101256b30432d012c011b4b2a431569134901490949140713070e4b0c15, 0x33013243246b306b2e012d431c4b2b43146f144902490a49142d15270f4b0d35⟩, ⟨0x272c2826252c22141e061d061b0c180c110610060e0c0c0c040603060112ffff, 0x326c3326245430542d062c061b542a4c12721052ffff0952110710070e0d0c0d, 0x3b003a003900380037003600350034002d072c071b552a4d1e071d071b0d180d, 0x3e263e003d003c003b013a0139013801326d332724553055272d2827252d2215⟩, ⟨0x26262726242c222c1f061e0c1c0c190c1206110c0f0c0d0c042d040c0212ffff, 0x312632262554306c2e062d4c1c542b4c11731152ffff0a52112d12270f2d0d2d, 0x3f213f003d503c103b063a0639063806320731072575304d27072607240d220d, 0x3a273b273927382742214200410040002d6d2e271c752b6d1e2d1f271c2d192d⟩⟩, ⟨⟨0x182119211721162122212206210620060c260d2608750b26ffffffffffffffff, 0x1b211c211a211723242125212321210b0e730f53ffff0873ffffffffffffffff, 0x1e231f211c231923272328212523220b142315210f550d2bffffffffffffffff, 0x1d211e211b2318232621272124232223132114210e750c2bffffffffffffffff⟩, ⟨0x1b261c261a26172c250624062306210c0e260f26006f086f0127020d002dffff, 0x2a212b21177129213021300621512f060c730d53ffff076f09270a0d082d072d, 0x2d632e211c6b2b6332633321244b304b1469144f024f0a4f1507140d0f6b0d15, 0x2c212d211b6b2a6331213221254b30631369154901690969132714270e6b0c35⟩, ⟨0x1e2c1f261c2c192c27062606240c220c112c12260f2c0d2c042c040d0213ffff, 0x2d6c2e261c742b6c320631062574304c11721153ffff0a531207110d0f0d0d0d, 0x42204201410140013b073a07390738072e072d4d1c552b4d1f071e0d1c0d190d, 0x3a263b26392638263f203f013d513c11312732272555306d26272727242d222d⟩, ⟨0x1d261e261b2c182c2806270c250c2234102611260e2c0c2c032604260132ffff, 0x2c262d261b742a6c3306324c2474307410721252ffff0972102711270e2d0c2d, 0x3a213b21392138213e203e063d063c063307324d247530752807270d250d2235, 0x36203720352034203a203b20392038202c272d271b752a6d1d271e271b2d182d⟩⟩⟩, ⟨⟨⟨0xc240d040724ffff0d240c040704ffff086708470604ffff0b240b040504ffff, 0xe240f040824ffff0f240e040804ffff00660046ffffffff086608460605ffff, 0x112511040a04ffff122410040904ffff0f250e050805ffff0d250c050705ffff, 0x102412040924ffff112411050a05ffff0e250f050825ffff0c250d050725ffff⟩, ⟨0xe610f61082800280f410e4108080008ffffffffffffffff08610841060effff, 0xc610d610b61082a0d410c410b41080affffffffffffffff0761074105410610, 0x116312610d630f63114110410c430e43ffffffffffffffff0a41094107430843, 0x106111610c630e63124111430d430f43ffffffffffffffff09610a4307630863⟩, ⟨0x142e14080a08020815281308090801080f470e47080e000e0d320c12070effff, 0x146c15660d740f0a144613460c540e0a02460146ffff004c0a460946074c084c, 0x2e022d022b021c0a2d402c022a021b0a1c471b47174d1a0a2b402a4029021710, 0x33023202302a242a324031023002252a246725672155232a306730402f022117⟩, ⟨0x13281508092801281428140e0a0e020e0e670f67082e002e0c320d12072effff, 0x136614660c740e2a1546144c0d540f2a0166024cffff006c09660a4c076c086c, 0x312232603022250a32223322300a240a25472447214d230a306030472f0a2110, 0x2c222d602a221b2a2d222e222b221c2a1b671c67176d1a2a2a602b6029221730⟩⟩, ⟨⟨0x9600a42076208620a40094007420842076007400540061108600840060fffff, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x124011420d420f42114010400c420e420d400c400b40080b0f400e4008090009, 0x106011600c620e62116212600d620f620c600d600b60082b0e600f6008290029⟩, ⟨0x1600242ffff006202400140ffff0042ffffffffffffffff00600040ffffffff, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x4630442ffff024404400340ffff0144ffffffffffffffff02410141ffff0043, 0x3600460ffff016404620443ffff0245ffffffffffffffff01610243ffff0063⟩, ⟨0x154014420d4a0f34144013400c4a0e140d470c470b4708140f320e120812ffff, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1f401e4219421c421e401d4018421b4219401840164017401c401b4017421a15, 0x28402742226a2542274026402242244222672240204021402540244021422315⟩, ⟨0x136014600c6a0e34146215600d6a0f140c670d670b6708340e320f120832ffff, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x266027602262246227622860224a2562226022472047214724602560214a2335, 0x1d601e6018621b621e621f6019621c6218601960166017601b601c6017621a35⟩⟩, ⟨⟨0x306630412f0321162b412a41290317110a470947074d084d0d330c13070fffff, 0x246625662154232b1c461b46174c1a0b02470147ffff004d0f460e46080f000f, 0x324131033003252b2d412c032a031b0b144713470c550e0b1529130909090109, 0x33033203302b242b2e032d032b031c0b146d15670d750f0b142f14090a090209⟩, ⟨0x25412441214323141c411b4117431a14ffffffffffffffff0f330e130813ffff, 0x22662241204121411941184116411741ffffffffffffffff0d460c460b460815, 0x27412641224324431e411d4118431b43ffffffffffffffff144113410c4b0e15, 0x28412743226b25431f411e4319431c43ffffffffffffffff154114430d4b0f35⟩, ⟨0x322c332c301424142d462c0c2a0c1b14114710470c4d0e4d123210120912ffff, 0x276c28662254256c1e461d46184c1b4c04460346ffff0152114610460c4c0e4c, 0x3b403a403840391037403640344035101e471d47184d1b4d2d472c0d2a0d1b15, 0x3e663e403c403d403b413a4138413911276d28672255256d322d332d30152415⟩, ⟨0x312c3266302c25142e0c2d0c2b0c1c14116d12670d6d0f6d113311120a12ffff, 0x26662766226c246c1f461e4c194c1c4c046d044cffff02521246114c0d4c0f4c, 0x3f613f403c503d103b463a463846391627472647224d244d3247310d300d2535, 0x3a673b673867393742614240404041101e6d1f67196d1c6d2d2d2e2d2b2d1c35⟩⟩, ⟨⟨0x2a612b6129231731306130462f0b211109670a4d076d086d0c330d13072fffff, 0x1b661c66176c1a2b25462446214c230b0167024dffff006d0e660f66082f002f, 0x2d232e232b231c2b32233323300b240b1547144d0d550f2b1429140f0a0f020f, 0x2c232d612a231b2b312332613023250b136714670c750e2b1329150909290129⟩, ⟨0x1b611c6117631a3424612561214b2334ffffffffffffffff0e330f130833ffff, 0x18611961166117612261224620462146ffffffffffffffff0c660d660b660835, 0x1e631f6119631c6327632861224b2563ffffffffffffffff146315610d6b0f15, 0x1d611e6118631b632661276122632463ffffffffffffffff136114610c6b0e35⟩, ⟨0x2d2c2e2c2b2c1c343246310c300c25341247114d0d4d0f4d113211130a13ffff, 0x1e6c1f66196c1c6c27462646224c244c046c044dffff0253116c12660d6c0f6c, 0x42604241404141113b473a47384739171f471e4d194d1c4d2e0d2d0d2b0d1c15, 0x3a663b66386639363f603f413c513d1126672767226d246d312d3267302d2515⟩, ⟨0x2c2c2d662a2c1b34330c320c30342434106711670c6d0e6d103212120932ffff, 0x1d661e66186c1b6c2846274c2274254c03660466ffff0172106611660c6c0e6c, 0x3a613b61386139313e603e463c463d462847274d2275254d330d320d30352435, 0x36603760346035303a603b60386039301d671e67186d1b6d2c2d2d672a2d1b35⟩⟩⟩, ⟨⟨⟨0x222819040d08ffff220418040c08ffff210417040857ffff200416040b08ffff, 0x25041c040f76ffff24041b040e56ffff23041a04ffffffff210517050856ffff, 0x27041e041404ffff26041d041304ffff24051b050e57ffff220518050c09ffff, 0x28041f041504ffff27051e051405ffff25051c050f77ffff222919050d09ffff⟩, ⟨0x24281c080f08020a25281b080e08010a23281a08005100102112170e0851ffff, 0x30282b040d760a0a30042a040c56090a2153174fffff08102f04290407510710, 0x32042d04156b140a31042c04134b130a25691b49014b0e4930452a45094b0c17, 0x33042e041471143032452d45144b152a24691c49024b0f4930692b450a4b0d37⟩, ⟨0x272e1e081108040828281d0810080308252e1b0e0e0e01142212180e0c0effff, 0x326e2d081274110a33282c081054100a24521b52ffff0e1030522a4e09540c10, 0x3b0237022d0a1e0a3a0236022c0a1d0a390235021b571b10380234022a501810, 0x3e283b04327027303e023a04332a282a3d023904245725303c02380430572217⟩, ⟨0x26281f081208043027281e0e110e040e242e1c0e0f0e0214222e190e0d0effff, 0x31282e081176113032282d4e1154122a25521c52ffff0f30306e2b4e0a540d30, 0x3f243b08320a270a3f023a08310a260a3d4d3908257724103c0d380830502210, 0x3a2a42242d701e303b2a42022e2a1f2a392a41021c771c30382a40022b701930⟩⟩, ⟨⟨0x30682b440a4a0d3630442a44094a0c162f052905075007112113170f0850ffff, 0x24681c48024a0f4825681b48014a0e482152174effff081123291a0900500011, 0x32442d44144a152b31052c05134a130b30052a050c57090b25291b090e09010b, 0x33052e051470143132052d05156a140b30292b050d770a0b24291c090f09020b⟩, ⟨0x25441c44ffff0f3624441b44ffff0e1621451745ffff081623121a12ffffffff, 0x22681944ffff0d4822441844ffff0c4820441644ffff0b4821441744ffff0817, 0x27441e44ffff144426441d44ffff134422451845ffff0c4924451b45ffff0e17, 0x28441f44ffff154427451e45ffff144522691945ffff0d4925451c45ffff0f37⟩, ⟨0x322e2d48114a1234332e2c0e104a101430122a0e0c50091424121b120e50ffff, 0x276e1e480448114828681d48034810482252184effff0c4e256e1b4e01540e4e, 0x3b4237421e4a2d4a3a4236421d4a2c103842344218502a10390d350d1b501b17, 0x3e683b44277032303e423a44286a33303c423844225730173d42390f25702417⟩, ⟨0x312e2e0e1170113632682d0e126a1114302e2b0e0d700a1425121c120f70ffff, 0x26681f480470124827681e4e044e114e226e194effff0d4e246e1c4e02540f4e, 0x3f643b48274a324a3f423a48264a31103c4d3848225030103d0d391324502537, 0x3a6a42641e702d303b6a42421f6a2e30386a404219702b303935410d1c701c37⟩⟩, ⟨⟨0x3c03380530562216380334032a51181130532a4f09550c112213180f0c0fffff, 0x3d03390524562531390335031b561b1124531b53ffff0e11252f1b0f0e0f0115, 0x3e033a05332b282b3a0336032c0b1d0b33292c091055100b28291d0910090309, 0x3e293b05327127313b0337032d0b1e0b326f2d091275110b272f1e0911090409⟩, ⟨0x3d43390e25712416390c350c1b511b16256f1b4f01550e4f24131b130e51ffff, 0x3c433845225630163843344318512a112253184fffff0c4f30132a0f0c510915, 0x3e433a45286b33313a4336431d4b2c1128691d4903491049332f2c0f104b1015, 0x3e693b45277132313b4337431e4b2d4b276f1e4904491149322f2d49114b1235⟩, ⟨0x3f0c3a0e311426143a0c360c2c141d1431122c121355131426121d121312ffff, 0x3f4c3a4e265431163a4c364c1d542c1626521d52ffff135231132c1313541315, 0x440043023a503a104300ffff365036103a4d364d1d552c173a0d360d2c151d15, 0x450044043f503f10440143033a513a113f4d3a4f265531173f0d3a0f31152615⟩, ⟨0x3f323b0e321427143b0c370c2d141e1432122d121575141427121e121412ffff, 0x3f723b4e275432543b4c374c1e542d5427521e52ffff145232522d5214541535, 0x452944083e503e104406430c3a563a163e4d3a53287533373e0d3a1333352835, 0x443547023b773b3747004600425042103b75424d1f752e373b35420d2e351f35⟩⟩, ⟨⟨0x382b40032b7119313c0c380930512211306f2b4f0a550d31222f190f0d0fffff, 0x392b41031c761c313d4c39092576241125531c53ffff0f31242f1c0f0f0f0215, 0x3b2b42032e2b1f2b3f033a09310b260b32292d4f1155122b27291e0f110f040f, 0x3a2b42252d711e313f253b09320b270b31292e091177113126291f0912090431⟩, ⟨0x3934410c1c711c363d0c391224512536246f1c4f02550f4f25131c130f71ffff, 0x386b404319712b313c4c384922513011226f194fffff0d4f302f2b0f0d710a15, 0x3b6b42431f6b2e313f433a49264b311127691e4f044f114f32692d0f126b1115, 0x3a6b42651e712d313f653b49274b324b26691f4904711249312f2e0f11711137⟩, ⟨0x3b34420c2e341f343e0c3a123334283432532d531455153427131e131413ffff, 0x3b74424c1f742e363e4c3a522874333627531e53ffff145332132d1315741415, 0x47014601425142114407430d3a573a173b4d374d1e552d553b0d370d2d151e15, 0x443447033b763b36452844093e513e113f733b4f275532553f333b0f32152715⟩, ⟨0x3a34422e2d761e363e2e3b123276273633122e121477143628121f121512ffff, 0x3a74426e1e762d363e6e3b522776323628521f52ffff155233132e1314761437, 0x442b470c3b713b31450644123f563f163e6f3b53277732373e2f3b1332772737, 0x4330462437703730442a470d3b703b303a75426f1e772d373a35422f2d771e37⟩⟩⟩, ⟨⟨⟨0x182422240c28ffff192422080d28ffff172421080877ffff162420080b28ffff, 0x1b2424240e76ffff1c2425240f56ffff1a242324ffffffff172521090876ffff, 0x1e2527251425ffff1f2428241524ffff1c2525250f57ffff192522090d29ffff, 0x1d2426241324ffff1e2427241424ffff1b2524250e77ffff182522250c29ffff⟩, ⟨0x1b2825080e28012a1c2824080f2802101a28230800710030172e210e0871ffff, 0x2a2430240c76092a2b2430080d560a10176f214fffff083029242f0807710730, 0x2d653265146b150a2e243324145114101c69244902510f692b6530490a510d17, 0x2c243124136b132a2d243224154b142a1b692549016b0e692a653065096b0c37⟩, ⟨0x1e2e2708112e042e1f282608122804101c2e240e0f2e0216192e220e0d2effff, 0x2d6e32081174120a2e283108115611101c722572ffff0f102b6e304e0a560d10, 0x42223b0a2e0a1f0a42043a0a2d501e104104390a1c571c104004380a2b501910, 0x3a283f22312a262a3b283f04322a272a39283d4f2557243038283c0f30702230⟩, ⟨0x1d282808102803281e28270e112804281b2e250e0e2e0134182e22320c2effff, 0x2c2833081074102a2d28324e1254112a1b722472ffff0e302a6e307209740c30, 0x3a243e22330a280a3b243e083250271039243d082477251038243c0830772237, 0x36223a222c2a1d2a37223b222d2a1e2a352239221b771b30342238222a701830⟩⟩, ⟨⟨0x2a643064096a0c362b6430480a500d1629252f0907700731172f210f0870ffff, 0x1b682548016a0e681c68244802500f68176e214effff08311a29230900700031, 0x2d253225154a142b2e253325145014112b2530090d570a111c2924090f290211, 0x2c253125136a132b2d643264146a150b2a2530250c77092b1b2925090e29012b⟩, ⟨0x1b642464ffff0e361c642564ffff0f1617652149ffff08361a322332ffffffff, 0x18642264ffff0c6819642248ffff0d6816642048ffff0b6817642148ffff0837, 0x1e652765ffff14651f642864ffff156419652249ffff0d691c652565ffff0f17, 0x1d642664ffff13641e642764ffff146418652265ffff0c691b652465ffff0e37⟩, ⟨0x2d2e3248124a11342e2e310e115011162b2e300e0d500a161c3225320f50ffff, 0x1e6e2748046e116e1f68264804501268196e224effff0d6e1c6e244e02560f6e, 0x42623b4a1f4a2e1042443a4a1e502d104044384a19502b10410f39151c501c17, 0x3a683f62266a31303b683f44276a326a38683c4f2270303039333d0f24702517⟩, ⟨0x2c2e330e106a10342d68320e116a12142a2e30320c7009341b3224320e70ffff, 0x1d682848036810681e68274e04681168186e2272ffff0c6e1b6e254e01740e6e, 0x3a643e62284a33103b643e482750321038643c4822773037392f3d4825502437, 0x36623a621d6a2c3037623b621e6a2d6a3462386218702a30352d392d1b701b37⟩⟩, ⟨⟨0x38293c0e307122314005380b2b5119112b6f304f0a570d11192f220f0d2fffff, 0x39293d4e255624314105390b1c561c111c732573ffff0f111c2f240f0f2f0217, 0x3b293f05322b272b42053a0b2d511e112e293109115711111f29260912290411, 0x3a293f23312b262b42233b0b2e0b1f0b2d6f32091175120b1e2f2709112f042f⟩, ⟨0x39323d0e24712516410e39141c511c161c6f244f02570f6f1c3325330f51ffff, 0x38693c4e227130314045384b19512b11196f224fffff0d6f2b2f300f0d510a17, 0x3b693f45276b326b42453a4b1e512d111f692649045112692e2f310f11511117, 0x3a693f63266b313142633b4b1f4b2e111e6f2749046f116f2d2f3249124b1135⟩, ⟨0x3b323e0e32562716420e3a142d561e162e323332145714161f3228321532ffff, 0x3b723e4e27563216424e3a541e562d161f722872ffff15722e33333314561417, 0x4704440a3b503b104604431037503710424f3a551e572d17420f3a152d571e17, 0x443245263f763f364705440b3b513b113b733e4f275732173b333e0f32572717⟩, ⟨0x3a323e2c33142814422c3b142e141f142d733273147515141e3327331433ffff, 0x3a723e6c28543316426c3b541f542e161e732773ffff14732d33323315541435, 0x442945083e713e31470e44143b563b163b6f3f53277532753b2f3f1332352735, 0x432d44273a773a374621471042714231376d3b6d1e752d75372d3b2d2d351e35⟩⟩, ⟨⟨0x342338232a71183138253c09307622362a6f307309750c31182f22330c2fffff, 0x352339231b761b3139253d09247625111b732473ffff0e311b2f250f0e2f0135, 0x37233b232d2b1e2b3b253e09325127112d29324f1255112b1e29270f11290429, 0x36233a232c2b1d2b3a253e23330b280b2c2933091075102b1d29280910290329⟩, ⟨0x352c392c1b711b36392e3d49255124361b6f254f01750e6f1b3324330e71ffff, 0x3463386318712a3138653c4922763036186f2273ffff0c6f2a2f30330c710935, 0x37633b631e6b2d6b3b653e49275132111e69274f046911692d69320f116b1215, 0x36633a631d6b2c313a653e63284b33111d692849036910692c2f330f106b1035⟩, ⟨0x372c3b2c2d341e343b2e3f12323427342d323232155514341e3227321432ffff, 0x376c3b6c1e742d743b6e3f52277432741e722772ffff14722d72327214741515, 0x4620471142704230470f44153b573b17426d3b551f552e17422d3b152e151f15, 0x432c44263a763a36442845093e703e303a733e6d285533173a333e2d33152815⟩, ⟨0x362c3a2c2c341d343a2e3f2c313426342c323132137513341d3226321332ffff, 0x366c3a6c1d742c363a6e3f6c267431361d722672ffff13722c33313313741335, 0x432344213a713a31442445203f703f303a6f3f6d267531373a2f3f2d31352635, 0xffff432036703630432244203a703a30366d3a6d1d752c37362d3a2d2c351d35⟩⟩⟩⟩

private def fourColorThresholdCert : FourVertexCertData :=
  { sPos := fourColorThresholdSPos
    sNeg := fourColorThresholdSNeg
    caps := fourColorThresholdCaps
    sqs := fourColorThresholdSqs
    cols := fourColorThresholdCols
    reps := fourColorThresholdReps
    repsTree := fourColorThresholdRepsTree
    colsTree := fourColorThresholdColsTree
    witGrid := fourColorThresholdWitGrid }

private theorem fourColorThresholdMetaOk :
    checkCertMeta 429 fourColorThresholdTarget fourColorThresholdDegCap fourColorThresholdSubBounds fourColorThresholdCert = true := by
  decide

private theorem fourColorThresholdProfilesOk :
    checkProfilesQuad fourColorThresholdCert.sPos fourColorThresholdCert.sNeg 76 76 153 153
      (76 + 76 + 153 + 153 - (429 - 1)) = true := by
  change checkProfilesQuad fourColorThresholdSPos fourColorThresholdSNeg 76 76 153 153
    (76 + 76 + 153 + 153 - (429 - 1)) = true
  decide

private def fourColorThresholdRepsPartA : List RawPat := [⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 1, 2, 3⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 0, 2, 2, 3⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 2⟩]

private def fourColorThresholdRepsPartB : List RawPat := [⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 1, 2, 3⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 0, 3⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 1, 3⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 1, 2, 2, 3⟩]

private def fourColorThresholdRepsPartC : List RawPat := [⟨0, 0, 1, 2, 3, 3⟩, ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 1, 2, 3⟩, ⟨0, 0, 2, 1, 3, 3⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 0, 3⟩, ⟨0, 0, 2, 2, 1, 1⟩]

private def fourColorThresholdRepsPartD : List RawPat := [⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 1, 3⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 0, 2, 2, 2, 3⟩, ⟨0, 0, 2, 2, 3, 3⟩, ⟨0, 0, 2, 3, 0, 0⟩, ⟨0, 0, 2, 3, 0, 1⟩, ⟨0, 0, 2, 3, 0, 2⟩, ⟨0, 0, 2, 3, 1, 1⟩]

private def fourColorThresholdRepsPartE : List RawPat := [⟨0, 0, 2, 3, 1, 2⟩, ⟨0, 0, 2, 3, 1, 3⟩, ⟨0, 0, 2, 3, 2, 2⟩, ⟨0, 0, 2, 3, 2, 3⟩, ⟨0, 0, 2, 3, 3, 3⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 1, 3⟩, ⟨0, 1, 2, 2, 2, 2⟩]

private def fourColorThresholdRepsPartF : List RawPat := [⟨0, 1, 2, 2, 2, 3⟩, ⟨0, 1, 2, 2, 3, 3⟩, ⟨0, 1, 2, 3, 1, 0⟩, ⟨0, 1, 2, 3, 1, 2⟩, ⟨0, 1, 2, 3, 2, 2⟩, ⟨0, 1, 2, 3, 2, 3⟩, ⟨0, 1, 2, 3, 3, 3⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩]

private def fourColorThresholdRepsPartG : List RawPat := [⟨0, 2, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 3⟩, ⟨0, 2, 2, 2, 3, 0⟩, ⟨0, 2, 2, 2, 3, 1⟩, ⟨0, 2, 2, 2, 3, 2⟩, ⟨0, 2, 2, 2, 3, 3⟩, ⟨0, 2, 2, 3, 3, 0⟩, ⟨0, 2, 2, 3, 3, 1⟩, ⟨0, 2, 2, 3, 3, 2⟩]

private def fourColorThresholdRepsPartH : List RawPat := [⟨0, 2, 3, 2, 3, 2⟩, ⟨0, 2, 3, 3, 2, 0⟩, ⟨0, 2, 3, 3, 2, 1⟩, ⟨0, 2, 3, 3, 2, 2⟩, ⟨2, 2, 2, 2, 2, 3⟩, ⟨2, 2, 2, 2, 3, 3⟩, ⟨2, 2, 2, 3, 3, 3⟩, ⟨2, 2, 3, 3, 2, 2⟩, ⟨2, 2, 3, 3, 2, 3⟩]

set_option maxHeartbeats 400000 in
private theorem fourColorThresholdOrbitsPartAOk :
    checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
      fourColorThresholdCols allRawVps fourColorThresholdRepsPartA = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem fourColorThresholdOrbitsPartBOk :
    checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
      fourColorThresholdCols allRawVps fourColorThresholdRepsPartB = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem fourColorThresholdOrbitsPartCOk :
    checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
      fourColorThresholdCols allRawVps fourColorThresholdRepsPartC = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem fourColorThresholdOrbitsPartDOk :
    checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
      fourColorThresholdCols allRawVps fourColorThresholdRepsPartD = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem fourColorThresholdOrbitsPartEOk :
    checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
      fourColorThresholdCols allRawVps fourColorThresholdRepsPartE = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem fourColorThresholdOrbitsPartFOk :
    checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
      fourColorThresholdCols allRawVps fourColorThresholdRepsPartF = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem fourColorThresholdOrbitsPartGOk :
    checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
      fourColorThresholdCols allRawVps fourColorThresholdRepsPartG = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem fourColorThresholdOrbitsPartHOk :
    checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
      fourColorThresholdCols allRawVps fourColorThresholdRepsPartH = true := by
  decide

private theorem fourColorThresholdOrbitsOk :
    checkOrbitsFast (429 - 3) fourColorThresholdCert.sPos fourColorThresholdCert.sNeg fourColorThresholdCert.caps fourColorThresholdCert.sqs
      fourColorThresholdCert.cols allRawVps fourColorThresholdCert.reps = true := by
  change checkOrbitsFast (429 - 3) fourColorThresholdSPos fourColorThresholdSNeg fourColorThresholdCaps fourColorThresholdSqs
    fourColorThresholdCols allRawVps fourColorThresholdReps = true
  have hSplit : fourColorThresholdReps = (((((((fourColorThresholdRepsPartA ++ fourColorThresholdRepsPartB) ++ fourColorThresholdRepsPartC) ++ fourColorThresholdRepsPartD) ++ fourColorThresholdRepsPartE) ++ fourColorThresholdRepsPartF) ++ fourColorThresholdRepsPartG) ++ fourColorThresholdRepsPartH) := rfl
  rw [hSplit]
  exact (checkOrbitsFast_append (checkOrbitsFast_append (checkOrbitsFast_append (checkOrbitsFast_append (checkOrbitsFast_append (checkOrbitsFast_append (checkOrbitsFast_append fourColorThresholdOrbitsPartAOk fourColorThresholdOrbitsPartBOk) fourColorThresholdOrbitsPartCOk) fourColorThresholdOrbitsPartDOk) fourColorThresholdOrbitsPartEOk) fourColorThresholdOrbitsPartFOk) fourColorThresholdOrbitsPartGOk) fourColorThresholdOrbitsPartHOk)

set_option maxHeartbeats 1200000 in
private theorem fourColorThresholdWitnessOk :
    checkAllPatsQuad fourColorThresholdTarget fourColorThresholdCert.reps.length fourColorThresholdCert.cols.length
      fourColorThresholdCert.repsTree fourColorThresholdCert.colsTree allRawVpsTree fourColorThresholdCert.witGrid = true := by
  have hlenR : fourColorThresholdCert.reps.length = 72 := rfl
  have hlenC : fourColorThresholdCert.cols.length = 4 := rfl
  rw [hlenR, hlenC]
  change checkAllPatsQuad fourColorThresholdTarget 72 4
    fourColorThresholdRepsTree fourColorThresholdColsTree allRawVpsTree fourColorThresholdWitGrid = true
  decide

/-- `R(3, 3, 4, 4) ≤ 429` follows from `R(3, 3, 4) ≤ 30`. -/
theorem ramsey_two_triangles_two_four_cliques (hThirty : RamseyUpperBound ![3, 3, 4] 30) :
    RamseyUpperBound ![3, 3, 4, 4] 429 := by
  refine ramseyUpperBound_of_fourVertexCert (Or.inr rfl) (by decide : 4 ≤ 429)
    (t := fourColorThresholdTarget) (degCap := fourColorThresholdDegCap) ?_
    (subBounds := fourColorThresholdSubBounds) ?_ fourColorThresholdCert
    76 76 153 153 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fourColorThresholdMetaOk fourColorThresholdProfilesOk fourColorThresholdOrbitsOk fourColorThresholdWitnessOk
  · intro col; fin_cases col
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1), (some 2)] (by decide) (ramsey_three_four_four_from_thirty hThirty)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), none, (some 1), (some 2)] (by decide) (ramsey_three_four_four_from_thirty hThirty)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2), (some 3)] (by decide) (ramsey_triple_triangle_four_from_thirty hThirty)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 3), (some 2)] (by decide) (ramsey_triple_triangle_four_from_thirty hThirty)
  · intro j; fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1), (some 2)] (by decide) hThirty
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 2), (some 1)] (by decide) hThirty
    · exact ramseyUpperBound_of_colorCollapse ![none, none, (some 0), (some 1)] (by decide) ramsey_triangle_four_clique
    · exact ramseyUpperBound_of_colorCollapse ![none, none, (some 0), (some 1)] (by decide) ramsey_two_four_cliques
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), none, (some 1), (some 2)] (by decide) hThirty
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), none, (some 2)] (by decide) hThirty
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), none, none, (some 1)] (by decide) ramsey_triangle_four_clique
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1), (some 2)] (by decide) ramsey_three_triangles
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), none, (some 1), (some 2)] (by decide) ramsey_three_triangles
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), none, (some 2)] (by decide) ramsey_three_triangles
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2), none] (by decide) hThirty

/-! ## Track A (`SurveyRamseyHypotheses`) Four- and Five-Color Corollaries -/

/-- `R(3, 3, 4, 4) ≤ 429` under the survey hypotheses. -/
theorem ramsey_two_triangles_two_four_cliques_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![3, 3, 4, 4] 429 :=
  ramsey_two_triangles_two_four_cliques hSurvey.threeColorThreeThreeFour

/-- `R(3, 4, 4, 4) ≤ 1514` under the survey hypotheses. -/
theorem ramsey_triangle_three_four_cliques_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![3, 4, 4, 4] 1514 := by
  have hSub := ramsey_two_triangles_two_four_cliques_survey hSurvey
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 2 + (∑ i : Fin 4, ![229, 429, 429, 429] i) - 4 ≤ 1514) ?_
  refine ramseyUpperBound_recurrence (r := 4) (by decide) (t := ![3, 4, 4, 4])
    (B := ![229, 429, 429, 429]) ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2] (by decide)
      hSurvey.threeColorFourFourFour
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 3, some 1] (by decide) hSub

/-- `R(4, 4, 4, 4) ≤ 6053` under the survey hypotheses. -/
theorem ramsey_four_four_cliques_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![4, 4, 4, 4] 6053 := by
  have hSub := ramsey_triangle_three_four_cliques_survey hSurvey
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 1 + (∑ i : Fin 4, ![1514, 1514, 1514, 1514] i) - 4 ≤ 6053) ?_
  refine ramseyUpperBound_parity_recurrence (r := 4) (t := ![4, 4, 4, 4])
    (B := ![1514, 1514, 1514, 1514]) ?_ (fun i => by fin_cases i <;> decide) 0 (by decide) (by decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 0, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 3, some 0] (by decide) hSub

/-- `R(3, 3, 3, 4, 4) ≤ 3083` under the survey hypotheses. -/
theorem ramsey_three_triangles_two_four_cliques_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![3, 3, 3, 4, 4] 3083 := by
  have hSub := ramsey_two_triangles_two_four_cliques_survey hSurvey
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 1 + (∑ i : Fin 5, ![429, 429, 429, 900, 900] i) - 5 ≤ 3083) ?_
  refine ramseyUpperBound_parity_recurrence (r := 5) (t := ![3, 3, 3, 4, 4])
    (B := ![429, 429, 429, 900, 900]) ?_ (fun i => by fin_cases i <;> decide) 3 (by decide) (by decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, none, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3, some 4] (by decide)
      hSurvey.fiveColorFourTrianglesFour
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 4, some 3] (by decide)
      hSurvey.fiveColorFourTrianglesFour

/-! ## Track B (`FrontierRamseyHypotheses`) Four- and Five-Color Corollaries -/

/-- `R(3, 3, 4, 4) ≤ 429` under the frontier hypotheses. -/
theorem ramsey_two_triangles_two_four_cliques_frontier (hFront : FrontierRamseyHypotheses) :
    RamseyUpperBound ![3, 3, 4, 4] 429 :=
  ramsey_two_triangles_two_four_cliques hFront.threeColorThreeThreeFour

/-- `R(3, 4, 4, 4) ≤ 1483` under the frontier hypotheses. -/
theorem ramsey_triangle_three_four_cliques_frontier (hFront : FrontierRamseyHypotheses) :
    RamseyUpperBound ![3, 4, 4, 4] 1483 := by
  have hSub := ramsey_two_triangles_two_four_cliques_frontier hFront
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 2 + (∑ i : Fin 4, ![198, 429, 429, 429] i) - 4 ≤ 1483) ?_
  refine ramseyUpperBound_recurrence (r := 4) (by decide) (t := ![3, 4, 4, 4])
    (B := ![198, 429, 429, 429]) ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2] (by decide)
      hFront.threeColorFourFourFour
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 3, some 1] (by decide) hSub

/-- `R(4, 4, 4, 4) ≤ 5930` under the frontier hypotheses. -/
theorem ramsey_four_four_cliques_frontier (hFront : FrontierRamseyHypotheses) :
    RamseyUpperBound ![4, 4, 4, 4] 5930 := by
  have hSub := ramsey_triangle_three_four_cliques_frontier hFront
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 2 + (∑ i : Fin 4, ![1483, 1483, 1483, 1483] i) - 4 ≤ 5930) ?_
  refine ramseyUpperBound_recurrence (r := 4) (by decide) (t := ![4, 4, 4, 4])
    (B := ![1483, 1483, 1483, 1483]) ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 0, some 3] (by decide) hSub
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 3, some 0] (by decide) hSub

/-- The five-color bound uses only the published `R(3,3,4) ≤ 30` and Tatarević's
`R(3,3,3,3) ≤ 60`. Parity at orders 147 and 3047 saves one vertex at each step. -/
theorem ramsey_three_triangles_two_four_cliques_of_thirty_sixty
    (hThirty : RamseyUpperBound ![3, 3, 4] 30)
    (hSixty : RamseyUpperBound ![3, 3, 3, 3] 60) :
    RamseyUpperBound ![3, 3, 3, 4, 4] 3047 := by
  have hMixedFour : RamseyUpperBound ![3, 3, 3, 4] 147 := by
    refine ramseyUpperBound_congr (fun _ => rfl)
      (by decide : 1 + (∑ i : Fin 4, ![30, 30, 30, 60] i) - 4 ≤ 147) ?_
    refine ramseyUpperBound_parity_recurrence (t := ![3, 3, 3, 4])
      (B := ![30, 30, 30, 60]) ?_ (fun i => by fin_cases i <;> decide) 0 (by decide) (by decide)
    intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2] (by decide) hThirty
    · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1, some 2] (by decide) hThirty
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, none, some 2] (by decide) hThirty
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3] (by decide) hSixty
  have hFiveTriangles : RamseyUpperBound ![3, 3, 3, 3, 3] 297 := by
    refine ramseyUpperBound_congr (fun _ => rfl)
      (by decide : 2 + (∑ i : Fin 5, ![60, 60, 60, 60, 60] i) - 5 ≤ 297) ?_
    refine ramseyUpperBound_recurrence (t := ![3, 3, 3, 3, 3])
      (B := ![60, 60, 60, 60, 60]) (by decide) ?_ (fun i => by fin_cases i <;> decide)
    intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2, some 3] (by decide) hSixty
    · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1, some 2, some 3] (by decide) hSixty
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, none, some 2, some 3] (by decide) hSixty
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, none, some 3] (by decide) hSixty
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3, none] (by decide) hSixty
  have hMixedFive : RamseyUpperBound ![3, 3, 3, 3, 4] 882 := by
    refine ramseyUpperBound_congr (fun _ => rfl)
      (by decide : 2 + (∑ i : Fin 5, ![147, 147, 147, 147, 297] i) - 5 ≤ 882) ?_
    refine ramseyUpperBound_recurrence (t := ![3, 3, 3, 3, 4])
      (B := ![147, 147, 147, 147, 297]) (by decide) ?_ (fun i => by fin_cases i <;> decide)
    intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2, some 3] (by decide) hMixedFour
    · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1, some 2, some 3] (by decide) hMixedFour
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, none, some 2, some 3] (by decide) hMixedFour
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, none, some 3] (by decide) hMixedFour
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3, some 4] (by decide) hFiveTriangles
  have hTwoFours := ramsey_two_triangles_two_four_cliques hThirty
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 1 + (∑ i : Fin 5, ![429, 429, 429, 882, 882] i) - 5 ≤ 3047) ?_
  refine ramseyUpperBound_parity_recurrence (t := ![3, 3, 3, 4, 4])
    (B := ![429, 429, 429, 882, 882]) ?_ (fun i => by fin_cases i <;> decide) 3 (by decide) (by decide)
  intro i
  fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2, some 3] (by decide) hTwoFours
  · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1, some 2, some 3] (by decide) hTwoFours
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, none, some 2, some 3] (by decide) hTwoFours
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3, some 4] (by decide) hMixedFive
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 4, some 3] (by decide) hMixedFive

end TruthMines.MulticolorRamsey
