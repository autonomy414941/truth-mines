import TruthMines.MulticolorRamsey.SurveyThreeColorFiveClique

/-!
# Survey-input Three-Color Six-Clique Cascade

The certificate and recurrence theorems state their numerical inputs in `SurveyRamseyHypotheses`.
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

private def pubThreeFourSixTarget : Fin 3 → ℕ := ![3, 4, 6]

private def pubThreeFourSixDegCap : Fin 3 → ℕ := ![40, 90, 156]

private def pubThreeFourSixSubBounds : Fin 9 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 3, 6], 18)
  | ⟨1, _⟩ => (![3, 2, 6], 18)
  | ⟨2, _⟩ => (![2, 3, 5], 14)
  | ⟨3, _⟩ => (![2, 4, 6], 41)
  | ⟨4, _⟩ => (![2, 4, 5], 25)
  | ⟨5, _⟩ => (![3, 4, 4], 77)
  | ⟨6, _⟩ => (![3, 3, 4], 30)
  | ⟨7, _⟩ => (![2, 2, 6], 6)
  | ⟨8, _⟩ => (![3, 4, 3], 30)

private def pubThreeFourSixSPos : Quad (Quad (Quad ℕ)) := ⟨⟨⟨204693542904, 4087074737, 0, 0⟩, ⟨4087074737, 5553507778, 0, 0⟩, ⟨0, 0, 6736264797, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨4087074737, 5553507778, 0, 0⟩, ⟨5553507778, 0, 5099477797, 0⟩, ⟨0, 5099477797, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 6736264797, 0⟩, ⟨0, 5099477797, 0, 0⟩, ⟨6736264797, 0, 179006218, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubThreeFourSixSNeg : Quad (Quad (Quad ℕ)) := ⟨⟨⟨0, 0, 36765998101, 0⟩, ⟨0, 0, 2666290640, 0⟩, ⟨36765998101, 2666290640, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 2666290640, 0⟩, ⟨0, 14453332930, 0, 0⟩, ⟨2666290640, 0, 1963034552, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨36765998101, 2666290640, 0, 0⟩, ⟨2666290640, 0, 1963034552, 0⟩, ⟨0, 1963034552, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubThreeFourSixCaps : Quad (Quad (Quad (List CapNat))) := ⟨⟨⟨[], [⟨913830353, none, (some 0), (some 1), 17, 0, ⟨2, 4, 0, 0⟩⟩, ⟨1885598042, none, (some 1), (some 1), 17, 1, ⟨0, 6, 0, 0⟩⟩, ⟨102868792, (some 0), (some 1), (some 2), 13, 2, ⟨1, 2, 4, 0⟩⟩], [⟨582738543, none, none, (some 0), 39, 3, ⟨4, 0, 0, 0⟩⟩, ⟨579932387, none, (some 0), (some 2), 24, 4, ⟨2, 0, 4, 0⟩⟩, ⟨1478277358, none, (some 2), (some 2), 76, 5, ⟨0, 0, 6, 0⟩⟩, ⟨43715615, (some 0), none, none, 38, 3, ⟨1, 0, 0, 0⟩⟩, ⟨35662606, (some 2), (some 0), (some 2), 24, 4, ⟨2, 0, 1, 0⟩⟩], []⟩, ⟨[], [⟨138795449, none, (some 1), (some 0), 17, 0, ⟨4, 2, 0, 0⟩⟩], [⟨888874745, none, (some 0), (some 2), 24, 4, ⟨2, 0, 4, 0⟩⟩, ⟨722592656, (some 0), none, (some 1), 17, 0, ⟨1, 4, 0, 0⟩⟩, ⟨277107633, (some 1), none, (some 0), 17, 0, ⟨4, 1, 0, 0⟩⟩, ⟨13185061, (some 1), (some 2), (some 0), 13, 2, ⟨4, 1, 2, 0⟩⟩, ⟨361346621, (some 1), (some 2), (some 2), 29, 6, ⟨0, 1, 6, 0⟩⟩, ⟨399495603, (some 2), (some 0), none, 24, 4, ⟨2, 0, 1, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [⟨334976499, (some 0), (some 1), (some 1), 5, 7, ⟨1, 6, 0, 0⟩⟩], [⟨92599030, (some 1), none, (some 0), 17, 0, ⟨4, 1, 0, 0⟩⟩, ⟨273160194, (some 1), none, (some 1), 17, 1, ⟨0, 5, 0, 0⟩⟩, ⟨223317666, (some 1), (some 2), (some 2), 29, 6, ⟨0, 1, 6, 0⟩⟩], []⟩, ⟨[], [], [⟨58308470, none, (some 0), none, 40, 3, ⟨2, 0, 0, 0⟩⟩, ⟨113730639, (some 0), (some 1), none, 17, 0, ⟨1, 2, 0, 0⟩⟩, ⟨172921911, (some 1), (some 1), none, 17, 1, ⟨0, 3, 0, 0⟩⟩], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [⟨116053853, (some 2), (some 2), (some 2), 29, 8, ⟨0, 0, 7, 0⟩⟩], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩⟩

private def pubThreeFourSixSqs : Quad (List SqNat) := ⟨[⟨3360895, ⟨⟨⟨false, 0⟩, ⟨false, 7⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 7⟩, ⟨false, 0⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 12⟩, ⟨false, 6⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨56028, ⟨⟨⟨false, 0⟩, ⟨false, 51⟩, ⟨true, 64⟩, ⟨false, 0⟩⟩, ⟨⟨false, 51⟩, ⟨false, 64⟩, ⟨false, 20⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 20⟩, ⟨true, 31⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨123192, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨false, 37⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨true, 5⟩, ⟨false, 0⟩⟩, ⟨⟨true, 37⟩, ⟨false, 5⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨186151, ⟨⟨⟨false, 0⟩, ⟨false, 7⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 7⟩, ⟨false, 0⟩, ⟨false, 5⟩, ⟨false, 0⟩⟩, ⟨⟨false, 12⟩, ⟨true, 5⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨722021, ⟨⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 12⟩, ⟨false, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨true, 5⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨75516, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨true, 4⟩, ⟨false, 0⟩⟩, ⟨⟨false, 64⟩, ⟨false, 16⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 4⟩, ⟨true, 1⟩, ⟨true, 28⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [⟨56807, ⟨⟨⟨false, 2⟩, ⟨true, 2⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 2⟩, ⟨true, 24⟩, ⟨false, 4⟩, ⟨false, 0⟩⟩, ⟨⟨false, 1⟩, ⟨false, 4⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨718721, ⟨⟨⟨false, 4⟩, ⟨true, 12⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 4⟩, ⟨false, 5⟩, ⟨false, 0⟩⟩, ⟨⟨false, 1⟩, ⟨false, 5⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨159684100, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨13073, ⟨⟨⟨false, 0⟩, ⟨false, 5⟩, ⟨true, 52⟩, ⟨false, 0⟩⟩, ⟨⟨true, 5⟩, ⟨false, 0⟩, ⟨false, 64⟩, ⟨false, 0⟩⟩, ⟨⟨false, 52⟩, ⟨true, 64⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨13369, ⟨⟨⟨false, 8⟩, ⟨true, 12⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨true, 9⟩, ⟨false, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 1⟩, ⟨false, 6⟩, ⟨true, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨19459, ⟨⟨⟨false, 64⟩, ⟨false, 33⟩, ⟨false, 39⟩, ⟨false, 0⟩⟩, ⟨⟨false, 33⟩, ⟨false, 9⟩, ⟨true, 30⟩, ⟨false, 0⟩⟩, ⟨⟨false, 39⟩, ⟨true, 30⟩, ⟨false, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [⟨12444, ⟨⟨⟨false, 6⟩, ⟨false, 6⟩, ⟨false, 21⟩, ⟨false, 0⟩⟩, ⟨⟨false, 6⟩, ⟨false, 24⟩, ⟨false, 17⟩, ⟨false, 0⟩⟩, ⟨⟨false, 21⟩, ⟨false, 17⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨8134, ⟨⟨⟨false, 0⟩, ⟨false, 48⟩, ⟨true, 45⟩, ⟨false, 0⟩⟩, ⟨⟨true, 48⟩, ⟨false, 0⟩, ⟨false, 40⟩, ⟨false, 0⟩⟩, ⟨⟨false, 45⟩, ⟨true, 40⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨26703, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨60534, ⟨⟨⟨false, 12⟩, ⟨true, 5⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨true, 5⟩, ⟨true, 11⟩, ⟨false, 8⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨false, 8⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨312476, ⟨⟨⟨false, 5⟩, ⟨true, 6⟩, ⟨false, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨false, 4⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 12⟩, ⟨false, 3⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨4000, ⟨⟨⟨false, 0⟩, ⟨false, 27⟩, ⟨false, 46⟩, ⟨false, 0⟩⟩, ⟨⟨true, 27⟩, ⟨false, 0⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨true, 46⟩, ⟨false, 48⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨332440, ⟨⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨true, 11⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 0⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 11⟩, ⟨false, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨7291, ⟨⟨⟨false, 11⟩, ⟨true, 57⟩, ⟨true, 20⟩, ⟨false, 0⟩⟩, ⟨⟨true, 57⟩, ⟨false, 37⟩, ⟨false, 60⟩, ⟨false, 0⟩⟩, ⟨⟨true, 20⟩, ⟨false, 60⟩, ⟨true, 64⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨264911, ⟨⟨⟨false, 0⟩, ⟨false, 5⟩, ⟨false, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 5⟩, ⟨false, 0⟩, ⟨false, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨true, 12⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨156450, ⟨⟨⟨false, 32⟩, ⟨false, 8⟩, ⟨true, 11⟩, ⟨false, 0⟩⟩, ⟨⟨false, 8⟩, ⟨true, 9⟩, ⟨false, 4⟩, ⟨false, 0⟩⟩, ⟨⟨true, 11⟩, ⟨false, 4⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], []⟩

private def pubThreeFourSixCols : List (Quad ℕ) := [⟨0, 1, 2, 3⟩]

private def pubThreeFourSixReps : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 2, 1, 1, 1⟩, ⟨0, 0, 2, 1, 1, 2⟩, ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 1, 1⟩, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 1, 2, 2, 2⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 1, 2, 2⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 2, 0⟩, ⟨0, 1, 2, 2, 2, 1⟩, ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩, ⟨0, 2, 2, 2, 2, 2⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 1, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩, ⟨1, 1, 2, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2, 1⟩, ⟨1, 2, 2, 2, 2, 2⟩, ⟨2, 2, 2, 2, 2, 2⟩]

private def pubThreeFourSixRepsTree : BinLookup RawPat := (.node (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 1⟩) (.leaf ⟨0, 1, 1, 2, 2, 1⟩)) (.node (.leaf ⟨0, 0, 2, 1, 1, 1⟩) (.leaf ⟨1, 1, 2, 1, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 1, 2, 2, 2, 1⟩)) (.leaf ⟨0, 0, 2, 2, 2, 2⟩))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 0⟩) (.leaf ⟨0, 1, 2, 2, 1, 0⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 1⟩) (.leaf ⟨1, 2, 2, 2, 2, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 2⟩) (.leaf ⟨0, 2, 2, 2, 2, 2⟩)) (.leaf ⟨0, 1, 1, 1, 2, 0⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 1, 2, 1⟩)) (.node (.leaf ⟨0, 0, 2, 1, 2, 2⟩) (.leaf ⟨1, 1, 2, 2, 1, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 0⟩) (.leaf ⟨0, 2, 2, 2, 2, 0⟩)) (.leaf ⟨0, 1, 1, 1, 1, 1⟩))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 2⟩)) (.node (.leaf ⟨0, 0, 2, 2, 1, 1⟩) (.leaf ⟨2, 2, 2, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 1, 2⟩) (.leaf ⟨1, 1, 1, 1, 2, 2⟩)) (.leaf ⟨0, 1, 1, 1, 2, 2⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 2⟩) (.leaf ⟨0, 1, 1, 2, 2, 2⟩)) (.node (.leaf ⟨0, 0, 2, 1, 1, 2⟩) (.leaf ⟨1, 1, 2, 2, 1, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 2, 2, 2⟩)) (.leaf ⟨0, 1, 1, 1, 1, 0⟩))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨0, 1, 2, 2, 1, 1⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 2⟩) (.leaf ⟨1, 2, 2, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 1, 1⟩) (.leaf ⟨1, 1, 1, 1, 1, 2⟩)) (.leaf ⟨0, 1, 1, 1, 2, 1⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 2, 2, 2⟩) (.leaf ⟨0, 1, 2, 1, 2, 2⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 0⟩) (.leaf ⟨1, 1, 2, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 1⟩) (.leaf ⟨0, 2, 2, 2, 2, 1⟩)) (.leaf ⟨0, 1, 1, 1, 1, 2⟩))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 1⟩) (.leaf ⟨0, 1, 2, 2, 2, 0⟩)) (.leaf ⟨0, 0, 2, 2, 1, 2⟩)) (.node (.node (.leaf ⟨0, 0, 1, 2, 2, 2⟩) (.leaf ⟨1, 1, 1, 2, 2, 2⟩)) (.leaf ⟨0, 1, 1, 2, 2, 0⟩))))))

private def pubThreeFourSixColsTree : BinLookup (Quad ℕ) := (.leaf ⟨0, 1, 2, 3⟩)

private def pubThreeFourSixWitGrid : Quad (Quad (Quad (Quad ℕ))) := ⟨⟨⟨⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x2000102ffff000001000000ffff0000ffffffffffff, 0x3000204ffff000002010103ffff0000ffffffffffff, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x9000802060200000800070005020000060005000400, 0xf000e020c0200000e000d000b0200000c000b000a00, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x120011020c0a0000110010000b0a00000c070b070a07, 0x18001702150200001700160014020000150014001300, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0xc010b010a0100000601050104010000ffffffffffff, 0xe010d010b0300000801070105030000ffffffffffff, 0xf010e030c0300000901080306030000ffffffffffff, 0⟩, ⟨0x110610060b14000008060706050c000001060006ffff, 0x1e001d001c0000001b001a001900000008070707050d, 0x210020001f0000001e011d011c010000110710070b15, 0⟩, ⟨0x1206110c0c1400000906080c060c00000206010cffff, 0x230022001f1000001e061d061c0600000e070d070b0d, 0x2900280027000000260025002400000017071607140d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x15011401130100000c060b060a060000ffffffffffff, 0x1701160114030000110110010b0b0000ffffffffffff, 0x1801170315030000120111030c0b0000ffffffffffff, 0⟩, ⟨0x17061606140c00000e060d060b0c00000207010dffff, 0x26012501240100001e071d071c0700000907080d060d, 0x2901280127010000230122011f1100001207110d0c15, 0⟩, ⟨0x1806170c150c00000f060e0c0c0c000003060212ffff, 0x2906280627060000210620061f0600000f070e0d0c0d, 0x2c002b002a00000029072807270700001807170d150d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0xc040604ffff00000b040504ffff00000a040404ffff, 0xe040804ffff00000d040704ffff00000b050505ffff, 0xf040904ffff00000e050805ffff00000c050605ffff, 0⟩, ⟨0x110808080108000010080708000800000b12050effff, 0x1e021b02080a00001d021a02070a00001c0219020510, 0x21021e04110a000020021d04100a00001f021c040b17, 0⟩, ⟨0x1208090802080000110e080e010e00000c12060effff, 0x23021e080e0a000022021d080d0a00001f0d1c080b10, 0x29022602170a000028022502160a0000270224021410, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1f031c050b1600001c031903051100000b13050fffff, 0x20031d05100b00001d031a03070b0000100907090009, 0x21031e05110b00001e031b03080b0000110908090109, 0⟩, ⟨0x220c1d0e0d1400001d0c1a0c071400000d120712ffff, 0x2e002d021d1000002d00ffff1a1000001d0d1a0d0715, 0x2f002e04221000002e012d031d110000220d1d0f0d15, 0⟩, ⟨0x230c1e0e0e1400001e0c1b0c081400000e120812ffff, 0x30002e08201000002e062d0c1d160000200d1d131015, 0x33003202281000003200310025100000280d250d1615, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x27032403141100001f0c1c090b1100000c13060fffff, 0x28032503160b000022031d090d0b0000110f080f010f, 0x29032603170b000023031e090e0b0000120909090209, 0⟩, ⟨0x280c250c16140000200c1d12101400000e130813ffff, 0x32013101251100002e072d0d1d1700001e0d1b0d0815, 0x330132032811000030012e0920110000230d1e0f0e15, 0⟩, ⟨0x290c260c17140000210c1e12111400000f120912ffff, 0x3306320c281600002f062e1222160000210d1e131115, 0x350034002b1000003307320d28170000290d260d1715, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x15040c08ffff000014040b08ffff000013040a08ffff, 0x17041104ffff000016041004ffff000014050b09ffff, 0x18041204ffff000017051105ffff000015050c09ffff, 0⟩, ⟨0x17080e08020a000016080d0801100000140e0b0effff, 0x26041e0a090a000025041d0a0810000024041c0a0610, 0x29042304120a0000280422041110000027041f0f0c17, 0⟩, ⟨0x18080f0803080000170e0e0e02140000150e0c0effff, 0x290821080f0a0000280820080e10000027081f080c10, 0x2c02290a180a00002b02280a171000002a02270a1510, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x27051f0e0c16000024051c0b06110000140f0b0fffff, 0x280522051111000025051d0b0811000016090d090111, 0x29052305120b000026051e0b090b000017090e09020b, 0⟩, ⟨0x280e200e0e160000250e1d140816000016121012ffff, 0x32042e0a1e10000031042d101b100000250f1d150817, 0x330430042310000032052e0b1e110000280f200f0e17, 0⟩, ⟨0x290e210e0f140000260e1e140914000017121112ffff, 0x33082f0821100000320e2e141e160000281322131117, 0x3502330a2910000034023210261000002b0d28151717, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x2a03270b1511000027091f090c110000150f0c0fffff, 0x2b03280b17110000280920090e110000170f0e0f0215, 0x2c03290b180b0000290921090f0b000018090f090309, 0⟩, ⟨0x2b0c281417160000281222121116000017131113ffff, 0x3403321126110000320f2e151e170000260f1e150915, 0x3503330b2911000033092f0921110000290f210f0f15, 0⟩, ⟨0x2c0c291418140000291223121214000018121212ffff, 0x350c3314291600003312301223160000291323131215, 0x360035102c100000350d3315291700002c0d29151815, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩⟩

private def pubThreeFourSixCert : FourVertexCertData :=
  { sPos := pubThreeFourSixSPos
    sNeg := pubThreeFourSixSNeg
    caps := pubThreeFourSixCaps
    sqs := pubThreeFourSixSqs
    cols := pubThreeFourSixCols
    reps := pubThreeFourSixReps
    repsTree := pubThreeFourSixRepsTree
    colsTree := pubThreeFourSixColsTree
    witGrid := pubThreeFourSixWitGrid }

private theorem pubThreeFourSixMetaOk :
    checkCertMeta 271 pubThreeFourSixTarget pubThreeFourSixDegCap pubThreeFourSixSubBounds pubThreeFourSixCert = true := by
  decide

private theorem pubThreeFourSixProfilesOk :
    checkProfilesQuad pubThreeFourSixCert.sPos pubThreeFourSixCert.sNeg 40 90 156 0
      (40 + 90 + 156 + 0 - (271 - 1)) = true := by
  change checkProfilesQuad pubThreeFourSixSPos pubThreeFourSixSNeg 40 90 156 0
    (40 + 90 + 156 + 0 - (271 - 1)) = true
  decide

private def pubThreeFourSixRepsPartA : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 1, 1⟩]

private def pubThreeFourSixRepsPartB : List RawPat := [⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 2, 1, 1, 1⟩, ⟨0, 0, 2, 1, 1, 2⟩, ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 1, 1⟩, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩]

private def pubThreeFourSixRepsPartC : List RawPat := [⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 1, 2, 2, 2⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 1, 2, 2⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 2, 0⟩, ⟨0, 1, 2, 2, 2, 1⟩, ⟨0, 1, 2, 2, 2, 2⟩]

private def pubThreeFourSixRepsPartD : List RawPat := [⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩, ⟨0, 2, 2, 2, 2, 2⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 1, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩, ⟨1, 1, 2, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2, 1⟩, ⟨1, 2, 2, 2, 2, 2⟩, ⟨2, 2, 2, 2, 2, 2⟩]

set_option maxHeartbeats 400000 in
private theorem pubThreeFourSixOrbitsPartAOk :
    checkOrbitsFast (271 - 3) pubThreeFourSixSPos pubThreeFourSixSNeg pubThreeFourSixCaps pubThreeFourSixSqs
      pubThreeFourSixCols allRawVps pubThreeFourSixRepsPartA = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeFourSixOrbitsPartBOk :
    checkOrbitsFast (271 - 3) pubThreeFourSixSPos pubThreeFourSixSNeg pubThreeFourSixCaps pubThreeFourSixSqs
      pubThreeFourSixCols allRawVps pubThreeFourSixRepsPartB = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeFourSixOrbitsPartCOk :
    checkOrbitsFast (271 - 3) pubThreeFourSixSPos pubThreeFourSixSNeg pubThreeFourSixCaps pubThreeFourSixSqs
      pubThreeFourSixCols allRawVps pubThreeFourSixRepsPartC = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeFourSixOrbitsPartDOk :
    checkOrbitsFast (271 - 3) pubThreeFourSixSPos pubThreeFourSixSNeg pubThreeFourSixCaps pubThreeFourSixSqs
      pubThreeFourSixCols allRawVps pubThreeFourSixRepsPartD = true := by
  decide

private theorem pubThreeFourSixOrbitsOk :
    checkOrbitsFast (271 - 3) pubThreeFourSixCert.sPos pubThreeFourSixCert.sNeg pubThreeFourSixCert.caps pubThreeFourSixCert.sqs
      pubThreeFourSixCert.cols allRawVps pubThreeFourSixCert.reps = true := by
  change checkOrbitsFast (271 - 3) pubThreeFourSixSPos pubThreeFourSixSNeg pubThreeFourSixCaps pubThreeFourSixSqs
    pubThreeFourSixCols allRawVps pubThreeFourSixReps = true
  have hSplit : pubThreeFourSixReps = (((pubThreeFourSixRepsPartA ++ pubThreeFourSixRepsPartB) ++ pubThreeFourSixRepsPartC) ++ pubThreeFourSixRepsPartD) := rfl
  rw [hSplit]
  exact (checkOrbitsFast_append (checkOrbitsFast_append (checkOrbitsFast_append pubThreeFourSixOrbitsPartAOk pubThreeFourSixOrbitsPartBOk) pubThreeFourSixOrbitsPartCOk) pubThreeFourSixOrbitsPartDOk)

set_option maxHeartbeats 400000 in
private theorem pubThreeFourSixWitnessOk :
    checkAllPatsQuad pubThreeFourSixTarget pubThreeFourSixCert.reps.length pubThreeFourSixCert.cols.length
      pubThreeFourSixCert.repsTree pubThreeFourSixCert.colsTree allRawVpsTree pubThreeFourSixCert.witGrid = true := by
  have hlenR : pubThreeFourSixCert.reps.length = 55 := rfl
  have hlenC : pubThreeFourSixCert.cols.length = 1 := rfl
  rw [hlenR, hlenC]
  change checkAllPatsQuad pubThreeFourSixTarget 55 1
    pubThreeFourSixRepsTree pubThreeFourSixColsTree allRawVpsTree pubThreeFourSixWitGrid = true
  decide

/-- `R(3, 4, 6) ≤ 271` under the survey hypotheses. -/
theorem ramsey_triangle_four_clique_six_clique_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![3, 4, 6] 271 := by
  refine ramseyUpperBound_of_fourVertexCert (Or.inl rfl) (by decide : 4 ≤ 271)
    (t := pubThreeFourSixTarget) (degCap := pubThreeFourSixDegCap) ?_
    (subBounds := pubThreeFourSixSubBounds) ?_ pubThreeFourSixCert
    40 90 156 0 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    pubThreeFourSixMetaOk pubThreeFourSixProfilesOk pubThreeFourSixOrbitsOk pubThreeFourSixWitnessOk
  · intro col; fin_cases col
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFourSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeThreeSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeFourFive
  · intro j; fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorThreeSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), none, (some 1)] (by decide) hSurvey.twoColorThreeSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) ramsey_triangle_five_clique
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFourSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) (ramsey_three_four_four_from_thirty hSurvey.threeColorThreeThreeFour)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeThreeFour
    · exact ramseyUpperBound_of_colorCollapse ![none, none, (some 0)] (by decide) (ramseyUpperBound_mono_order (by decide : 6 ≤ 6) (ramseyUpperBound_single_color 6))
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hSurvey.threeColorThreeThreeFour

private def pubThreeFiveSixTarget : Fin 3 → ℕ := ![3, 5, 6]

private def pubThreeFiveSixDegCap : Fin 3 → ℕ := ![84, 270, 330]

private def pubThreeFiveSixSubBounds : Fin 10 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 4, 6], 41)
  | ⟨1, _⟩ => (![3, 3, 6], 91)
  | ⟨2, _⟩ => (![2, 5, 5], 46)
  | ⟨3, _⟩ => (![3, 5, 4], 157)
  | ⟨4, _⟩ => (![2, 5, 4], 25)
  | ⟨5, _⟩ => (![2, 4, 5], 25)
  | ⟨6, _⟩ => (![3, 2, 6], 18)
  | ⟨7, _⟩ => (![3, 3, 5], 57)
  | ⟨8, _⟩ => (![3, 4, 4], 77)
  | ⟨9, _⟩ => (![3, 5, 3], 57)

private def pubThreeFiveSixSPos : Quad (Quad (Quad ℕ)) := ⟨⟨⟨75579336109, 0, 0, 0⟩, ⟨0, 32310824636, 0, 0⟩, ⟨0, 0, 10896667129, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 32310824636, 0, 0⟩, ⟨32310824636, 15588292429, 0, 0⟩, ⟨0, 0, 9289311739, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 10896667129, 0⟩, ⟨0, 0, 9289311739, 0⟩, ⟨10896667129, 9289311739, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubThreeFiveSixSNeg : Quad (Quad (Quad ℕ)) := ⟨⟨⟨0, 10576326232, 6977196713, 0⟩, ⟨10576326232, 0, 17990441705, 0⟩, ⟨6977196713, 17990441705, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨10576326232, 0, 17990441705, 0⟩, ⟨0, 0, 14228694534, 0⟩, ⟨17990441705, 14228694534, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨6977196713, 17990441705, 0, 0⟩, ⟨17990441705, 14228694534, 0, 0⟩, ⟨0, 0, 3304615275, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubThreeFiveSixCaps : Quad (Quad (Quad (List CapNat))) := ⟨⟨⟨[], [⟨262925216, none, (some 0), (some 1), 40, 0, ⟨2, 4, 0, 0⟩⟩, ⟨1392246606, none, (some 1), (some 1), 90, 1, ⟨0, 6, 0, 0⟩⟩, ⟨228886902, (some 0), none, (some 2), 45, 2, ⟨1, 0, 4, 0⟩⟩, ⟨1017340767, (some 2), none, (some 0), 45, 2, ⟨4, 0, 1, 0⟩⟩], [⟨465215253, none, (some 0), (some 2), 45, 2, ⟨2, 0, 4, 0⟩⟩, ⟨1029360884, none, (some 2), (some 2), 156, 3, ⟨0, 0, 6, 0⟩⟩, ⟨95512891, (some 0), (some 2), (some 2), 24, 4, ⟨1, 0, 6, 0⟩⟩, ⟨120974574, (some 2), none, (some 0), 45, 2, ⟨4, 0, 1, 0⟩⟩], []⟩, ⟨[], [⟨55705990, (some 0), (some 2), none, 45, 2, ⟨1, 0, 2, 0⟩⟩, ⟨343971405, (some 0), (some 2), (some 1), 24, 5, ⟨1, 4, 2, 0⟩⟩], [⟨613570956, none, (some 0), (some 2), 45, 2, ⟨2, 0, 4, 0⟩⟩, ⟨17229224, none, (some 2), (some 0), 45, 2, ⟨4, 0, 2, 0⟩⟩, ⟨122454351, (some 0), none, (some 1), 40, 0, ⟨1, 4, 0, 0⟩⟩, ⟨91241471, (some 0), (some 2), (some 1), 24, 5, ⟨1, 4, 2, 0⟩⟩, ⟨2588625, (some 1), (some 2), (some 0), 24, 5, ⟨4, 1, 2, 0⟩⟩], []⟩, ⟨[], [], [⟨357488367, (some 0), (some 2), (some 2), 24, 4, ⟨1, 0, 6, 0⟩⟩], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [⟨191273645, (some 1), (some 1), (some 1), 17, 6, ⟨0, 7, 0, 0⟩⟩, ⟨288204780, (some 1), (some 1), (some 2), 56, 7, ⟨0, 3, 4, 0⟩⟩], [⟨31467977, (some 1), (some 2), (some 2), 76, 8, ⟨0, 1, 6, 0⟩⟩], []⟩, ⟨[], [], [⟨71936806, none, (some 2), (some 0), 45, 2, ⟨4, 0, 2, 0⟩⟩, ⟨163934948, (some 1), (some 1), none, 90, 1, ⟨0, 3, 0, 0⟩⟩], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [⟨387785962, (some 0), (some 2), (some 2), 24, 4, ⟨1, 0, 6, 0⟩⟩, ⟨128399112, (some 2), (some 2), (some 2), 56, 9, ⟨0, 0, 7, 0⟩⟩], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩⟩

private def pubThreeFiveSixSqs : Quad (List SqNat) := ⟨[⟨341044, ⟨⟨⟨false, 0⟩, ⟨false, 32⟩, ⟨true, 8⟩, ⟨false, 0⟩⟩, ⟨⟨true, 32⟩, ⟨false, 0⟩, ⟨true, 15⟩, ⟨false, 0⟩⟩, ⟨⟨false, 8⟩, ⟨false, 15⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨67411, ⟨⟨⟨false, 0⟩, ⟨false, 48⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨false, 48⟩, ⟨false, 64⟩, ⟨false, 9⟩, ⟨false, 0⟩⟩, ⟨⟨true, 48⟩, ⟨false, 9⟩, ⟨true, 51⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨73789, ⟨⟨⟨false, 0⟩, ⟨false, 7⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨true, 7⟩, ⟨false, 0⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 48⟩, ⟨false, 6⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨173556, ⟨⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨true, 4⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 0⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 4⟩, ⟨false, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨36134, ⟨⟨⟨false, 0⟩, ⟨false, 32⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 32⟩, ⟨true, 7⟩, ⟨true, 2⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨true, 2⟩, ⟨true, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨52000, ⟨⟨⟨false, 0⟩, ⟨false, 29⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨true, 29⟩, ⟨false, 0⟩, ⟨true, 23⟩, ⟨false, 0⟩⟩, ⟨⟨false, 48⟩, ⟨false, 23⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [⟨60513, ⟨⟨⟨false, 0⟩, ⟨false, 32⟩, ⟨true, 14⟩, ⟨false, 0⟩⟩, ⟨⟨true, 32⟩, ⟨false, 0⟩, ⟨false, 15⟩, ⟨false, 0⟩⟩, ⟨⟨false, 14⟩, ⟨true, 15⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨27034, ⟨⟨⟨false, 6⟩, ⟨true, 45⟩, ⟨true, 14⟩, ⟨false, 0⟩⟩, ⟨⟨true, 45⟩, ⟨false, 48⟩, ⟨false, 13⟩, ⟨false, 0⟩⟩, ⟨⟨true, 14⟩, ⟨false, 13⟩, ⟨true, 22⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨13644, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨true, 38⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨true, 15⟩, ⟨false, 0⟩⟩, ⟨⟨false, 38⟩, ⟨false, 15⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨313765, ⟨⟨⟨false, 4⟩, ⟨true, 12⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨true, 3⟩, ⟨false, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 3⟩, ⟨false, 2⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨4236, ⟨⟨⟨false, 0⟩, ⟨false, 48⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 48⟩, ⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 12⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨11475, ⟨⟨⟨false, 64⟩, ⟨true, 62⟩, ⟨false, 53⟩, ⟨false, 0⟩⟩, ⟨⟨true, 62⟩, ⟨false, 59⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨false, 53⟩, ⟨true, 12⟩, ⟨true, 7⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨669377, ⟨⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 0⟩, ⟨true, 8⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 8⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨19569, ⟨⟨⟨false, 2⟩, ⟨false, 1⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 1⟩, ⟨false, 64⟩, ⟨true, 10⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨true, 10⟩, ⟨true, 18⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨3645327, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 2⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨16621, ⟨⟨⟨false, 64⟩, ⟨true, 17⟩, ⟨false, 29⟩, ⟨false, 0⟩⟩, ⟨⟨true, 17⟩, ⟨false, 2⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 29⟩, ⟨false, 3⟩, ⟨true, 13⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [⟨4000, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨true, 19⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨false, 24⟩, ⟨false, 0⟩⟩, ⟨⟨false, 19⟩, ⟨true, 24⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨24149, ⟨⟨⟨false, 4⟩, ⟨true, 11⟩, ⟨true, 11⟩, ⟨false, 0⟩⟩, ⟨⟨true, 11⟩, ⟨true, 1⟩, ⟨false, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 11⟩, ⟨false, 12⟩, ⟨true, 10⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨22082, ⟨⟨⟨false, 0⟩, ⟨false, 16⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨true, 16⟩, ⟨false, 0⟩, ⟨true, 15⟩, ⟨false, 0⟩⟩, ⟨⟨false, 48⟩, ⟨false, 15⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨1074976, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 4⟩, ⟨false, 0⟩⟩, ⟨⟨true, 2⟩, ⟨true, 4⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨361772, ⟨⟨⟨false, 12⟩, ⟨false, 1⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 1⟩, ⟨true, 2⟩, ⟨false, 8⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨false, 8⟩, ⟨true, 10⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨409930, ⟨⟨⟨false, 12⟩, ⟨false, 5⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 5⟩, ⟨true, 9⟩, ⟨true, 4⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨true, 4⟩, ⟨false, 12⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨12736, ⟨⟨⟨false, 0⟩, ⟨false, 16⟩, ⟨true, 64⟩, ⟨false, 0⟩⟩, ⟨⟨true, 16⟩, ⟨false, 0⟩, ⟨false, 37⟩, ⟨false, 0⟩⟩, ⟨⟨false, 64⟩, ⟨true, 37⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨5465, ⟨⟨⟨false, 39⟩, ⟨false, 4⟩, ⟨true, 64⟩, ⟨false, 0⟩⟩, ⟨⟨false, 4⟩, ⟨true, 29⟩, ⟨false, 24⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 24⟩, ⟨false, 13⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], []⟩

private def pubThreeFiveSixCols : List (Quad ℕ) := [⟨0, 1, 2, 3⟩]

private def pubThreeFiveSixReps : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 2, 1, 1, 1⟩, ⟨0, 0, 2, 1, 1, 2⟩, ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 1, 1⟩, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 1, 2, 2, 2⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 1, 2, 2⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 2, 0⟩, ⟨0, 1, 2, 2, 2, 1⟩, ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩, ⟨0, 2, 2, 2, 2, 2⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 1, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩, ⟨1, 1, 2, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2, 1⟩, ⟨1, 2, 2, 2, 2, 2⟩, ⟨2, 2, 2, 2, 2, 2⟩]

private def pubThreeFiveSixRepsTree : BinLookup RawPat := (.node (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 1⟩) (.leaf ⟨0, 1, 1, 2, 2, 1⟩)) (.node (.leaf ⟨0, 0, 2, 1, 1, 1⟩) (.leaf ⟨1, 1, 1, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 1, 2, 2, 2, 1⟩)) (.leaf ⟨0, 0, 2, 2, 2, 2⟩))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 0⟩) (.leaf ⟨0, 1, 2, 2, 1, 0⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 1⟩) (.leaf ⟨1, 1, 2, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 2⟩) (.leaf ⟨0, 2, 2, 2, 2, 2⟩)) (.leaf ⟨0, 1, 1, 1, 2, 0⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 1, 2, 1⟩)) (.node (.leaf ⟨0, 0, 2, 1, 2, 2⟩) (.leaf ⟨1, 1, 2, 2, 1, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 0⟩) (.leaf ⟨0, 2, 2, 2, 2, 0⟩)) (.leaf ⟨0, 1, 1, 1, 1, 1⟩))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 2⟩)) (.node (.leaf ⟨0, 0, 2, 2, 1, 1⟩) (.leaf ⟨1, 2, 2, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 1, 2⟩) (.leaf ⟨1, 1, 1, 1, 1, 2⟩)) (.leaf ⟨0, 1, 1, 1, 2, 2⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 2⟩) (.leaf ⟨0, 1, 1, 2, 2, 2⟩)) (.node (.leaf ⟨0, 0, 2, 1, 1, 2⟩) (.leaf ⟨1, 1, 2, 1, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 2, 2, 2⟩)) (.leaf ⟨0, 1, 1, 1, 1, 0⟩))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨0, 1, 2, 2, 1, 1⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 2⟩) (.leaf ⟨1, 2, 2, 2, 2, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 1, 1⟩) (.leaf ⟨1, 1, 1, 1, 1, 1⟩)) (.leaf ⟨0, 1, 1, 1, 2, 1⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 2, 2, 2⟩) (.leaf ⟨0, 1, 2, 1, 2, 2⟩)) (.node (.leaf ⟨0, 0, 2, 2, 0, 0⟩) (.leaf ⟨1, 1, 2, 2, 1, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 0, 1⟩) (.leaf ⟨0, 2, 2, 2, 2, 1⟩)) (.leaf ⟨0, 1, 1, 1, 1, 2⟩))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 1⟩) (.leaf ⟨0, 1, 2, 2, 2, 0⟩)) (.node (.leaf ⟨0, 0, 2, 2, 1, 2⟩) (.leaf ⟨2, 2, 2, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 2, 2, 2⟩) (.leaf ⟨1, 1, 1, 1, 2, 2⟩)) (.leaf ⟨0, 1, 1, 2, 2, 0⟩))))))

private def pubThreeFiveSixColsTree : BinLookup (Quad ℕ) := (.leaf ⟨0, 1, 2, 3⟩)

private def pubThreeFiveSixWitGrid : Quad (Quad (Quad (Quad ℕ))) := ⟨⟨⟨⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x2000102ffff000001000000ffff0000ffffffffffff, 0x3000204ffff000002010103ffff0000ffffffffffff, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x9000802060200000800070005020000060005000400, 0xf000e020c0200000e000d000b0200000c000b000a00, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x120011020c0a0000110010000b0a00000c070b070a07, 0x18001702150200001700160014020000150014001300, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0xc010b010a0100000601050104010000ffffffffffff, 0xe010d010b0300000801070105030000ffffffffffff, 0xf010e030c0300000901080306030000ffffffffffff, 0⟩, ⟨0x110610060b14000008060706050c000001060006ffff, 0x1e001d001c0000001b001a001900000008070707050d, 0x210020001f0000001e011d011c010000110710070b15, 0⟩, ⟨0x1206110c0c1400000906080c060c00000206010cffff, 0x230022001f1000001e061d061c0600000e070d070b0d, 0x2900280027000000260025002400000017071607140d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x15011401130100000c060b060a060000ffffffffffff, 0x1701160114030000110110010b0b0000ffffffffffff, 0x1801170315030000120111030c0b0000ffffffffffff, 0⟩, ⟨0x17061606140c00000e060d060b0c00000207010dffff, 0x26012501240100001e071d071c0700000907080d060d, 0x2901280127010000230122011f1100001207110d0c15, 0⟩, ⟨0x1806170c150c00000f060e0c0c0c000003060212ffff, 0x2906280627060000210620061f0600000f070e0d0c0d, 0x2c002b002a00000029072807270700001807170d150d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0xc040604ffff00000b040504ffff00000a040404ffff, 0xe040804ffff00000d040704ffff00000b050505ffff, 0xf040904ffff00000e050805ffff00000c050605ffff, 0⟩, ⟨0x110808080108000010080708000800000b12050effff, 0x1e021b02080a00001d021a02070a00001c0219020510, 0x21021e04110a000020021d04100a00001f021c040b17, 0⟩, ⟨0x1208090802080000110e080e010e00000c12060effff, 0x23021e080e0a000022021d080d0a00001f0d1c080b10, 0x29022602170a000028022502160a0000270224021410, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1f031c050b1600001c031903051100000b13050fffff, 0x20031d05100b00001d031a03070b0000100907090009, 0x21031e05110b00001e031b03080b0000110908090109, 0⟩, ⟨0x220c1d0e0d1400001d0c1a0c071400000d120712ffff, 0x2f002e021d1000002e002d001a1000001d0d1a0d0715, 0x30002f04221000002f012e031d110000220d1d0f0d15, 0⟩, ⟨0x230c1e0e0e1400001e0c1b0c081400000e120812ffff, 0x31002f08201000002f062e0c1d160000200d1d131015, 0x34003302281000003300320025100000280d250d1615, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x27032403141100001f0c1c090b1100000c13060fffff, 0x28032503160b000022031d090d0b0000110f080f010f, 0x29032603170b000023031e090e0b0000120909090209, 0⟩, ⟨0x280c250c16140000200c1d12101400000e130813ffff, 0x33013201251100002f072e0d1d1700001e0d1b0d0815, 0x340133032811000031012f0920110000230d1e0f0e15, 0⟩, ⟨0x290c260c17140000210c1e12111400000f120912ffff, 0x3406330c2816000030062f1222160000210d1e131115, 0x360035002b1000003407330d28170000290d260d1715, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x15040c08ffff000014040b08ffff000013040a08ffff, 0x17041104ffff000016041004ffff000014050b09ffff, 0x18041204ffff000017051105ffff000015050c09ffff, 0⟩, ⟨0x17080e08020a000016080d0801100000140e0b0effff, 0x26041e0a090a000025041d0a0810000024041c0a0610, 0x29042304120a0000280422041110000027041f0f0c17, 0⟩, ⟨0x18080f0803080000170e0e0e02140000150e0c0effff, 0x290821080f0a0000280820080e10000027081f080c10, 0x2c02290a180a00002b02280a171000002a02270a1510, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x27051f0e0c16000024051c0b06110000140f0b0fffff, 0x280522051111000025051d0b0811000016090d090111, 0x29052305120b000026051e0b090b000017090e09020b, 0⟩, ⟨0x280e200e0e160000250e1d140816000016121012ffff, 0x33042f0a1e10000032042e101b100000250f1d150817, 0x340431042310000033052f0b1e110000280f200f0e17, 0⟩, ⟨0x290e210e0f140000260e1e140914000017121112ffff, 0x3408300821100000330e2f141e160000281322131117, 0x3602340a2910000035023310261000002b0d28151717, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x2a03270b1511000027091f090c110000150f0c0fffff, 0x2b03280b17110000280920090e110000170f0e0f0215, 0x2c03290b180b0000290921090f0b000018090f090309, 0⟩, ⟨0x2b0c281417160000281222121116000017131113ffff, 0x3503331126110000330f2f151e170000260f1e150915, 0x3603340b291100003409300921110000290f210f0f15, 0⟩, ⟨0x2c0c291418140000291223121214000018121212ffff, 0x360c3414291600003412311223160000291323131215, 0x370036102c100000360d3415291700002c0d29151815, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩⟩

private def pubThreeFiveSixCert : FourVertexCertData :=
  { sPos := pubThreeFiveSixSPos
    sNeg := pubThreeFiveSixSNeg
    caps := pubThreeFiveSixCaps
    sqs := pubThreeFiveSixSqs
    cols := pubThreeFiveSixCols
    reps := pubThreeFiveSixReps
    repsTree := pubThreeFiveSixRepsTree
    colsTree := pubThreeFiveSixColsTree
    witGrid := pubThreeFiveSixWitGrid }

private theorem pubThreeFiveSixMetaOk :
    checkCertMeta 670 pubThreeFiveSixTarget pubThreeFiveSixDegCap pubThreeFiveSixSubBounds pubThreeFiveSixCert = true := by
  decide

private theorem pubThreeFiveSixProfilesOk :
    checkProfilesQuad pubThreeFiveSixCert.sPos pubThreeFiveSixCert.sNeg 84 270 330 0
      (84 + 270 + 330 + 0 - (670 - 1)) = true := by
  change checkProfilesQuad pubThreeFiveSixSPos pubThreeFiveSixSNeg 84 270 330 0
    (84 + 270 + 330 + 0 - (670 - 1)) = true
  decide

private def pubThreeFiveSixRepsPartA : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 1, 1⟩]

private def pubThreeFiveSixRepsPartB : List RawPat := [⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 2, 1, 1, 1⟩, ⟨0, 0, 2, 1, 1, 2⟩, ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 1, 1⟩, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩]

private def pubThreeFiveSixRepsPartC : List RawPat := [⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 1, 2, 2, 2⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 1, 2, 2⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 2, 0⟩, ⟨0, 1, 2, 2, 2, 1⟩, ⟨0, 1, 2, 2, 2, 2⟩]

private def pubThreeFiveSixRepsPartD : List RawPat := [⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩, ⟨0, 2, 2, 2, 2, 2⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 1, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩, ⟨1, 1, 2, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2, 1⟩, ⟨1, 2, 2, 2, 2, 2⟩, ⟨2, 2, 2, 2, 2, 2⟩]

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveSixOrbitsPartAOk :
    checkOrbitsFast (670 - 3) pubThreeFiveSixSPos pubThreeFiveSixSNeg pubThreeFiveSixCaps pubThreeFiveSixSqs
      pubThreeFiveSixCols allRawVps pubThreeFiveSixRepsPartA = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveSixOrbitsPartBOk :
    checkOrbitsFast (670 - 3) pubThreeFiveSixSPos pubThreeFiveSixSNeg pubThreeFiveSixCaps pubThreeFiveSixSqs
      pubThreeFiveSixCols allRawVps pubThreeFiveSixRepsPartB = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveSixOrbitsPartCOk :
    checkOrbitsFast (670 - 3) pubThreeFiveSixSPos pubThreeFiveSixSNeg pubThreeFiveSixCaps pubThreeFiveSixSqs
      pubThreeFiveSixCols allRawVps pubThreeFiveSixRepsPartC = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveSixOrbitsPartDOk :
    checkOrbitsFast (670 - 3) pubThreeFiveSixSPos pubThreeFiveSixSNeg pubThreeFiveSixCaps pubThreeFiveSixSqs
      pubThreeFiveSixCols allRawVps pubThreeFiveSixRepsPartD = true := by
  decide

private theorem pubThreeFiveSixOrbitsOk :
    checkOrbitsFast (670 - 3) pubThreeFiveSixCert.sPos pubThreeFiveSixCert.sNeg pubThreeFiveSixCert.caps pubThreeFiveSixCert.sqs
      pubThreeFiveSixCert.cols allRawVps pubThreeFiveSixCert.reps = true := by
  change checkOrbitsFast (670 - 3) pubThreeFiveSixSPos pubThreeFiveSixSNeg pubThreeFiveSixCaps pubThreeFiveSixSqs
    pubThreeFiveSixCols allRawVps pubThreeFiveSixReps = true
  have hSplit : pubThreeFiveSixReps = (((pubThreeFiveSixRepsPartA ++ pubThreeFiveSixRepsPartB) ++ pubThreeFiveSixRepsPartC) ++ pubThreeFiveSixRepsPartD) := rfl
  rw [hSplit]
  exact (checkOrbitsFast_append (checkOrbitsFast_append (checkOrbitsFast_append pubThreeFiveSixOrbitsPartAOk pubThreeFiveSixOrbitsPartBOk) pubThreeFiveSixOrbitsPartCOk) pubThreeFiveSixOrbitsPartDOk)

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveSixWitnessOk :
    checkAllPatsQuad pubThreeFiveSixTarget pubThreeFiveSixCert.reps.length pubThreeFiveSixCert.cols.length
      pubThreeFiveSixCert.repsTree pubThreeFiveSixCert.colsTree allRawVpsTree pubThreeFiveSixCert.witGrid = true := by
  have hlenR : pubThreeFiveSixCert.reps.length = 56 := rfl
  have hlenC : pubThreeFiveSixCert.cols.length = 1 := rfl
  rw [hlenR, hlenC]
  change checkAllPatsQuad pubThreeFiveSixTarget 56 1
    pubThreeFiveSixRepsTree pubThreeFiveSixColsTree allRawVpsTree pubThreeFiveSixWitGrid = true
  decide

/-- `R(3, 5, 6) ≤ 670` under the survey hypotheses. -/
theorem ramsey_triangle_five_clique_six_clique_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![3, 5, 6] 670 := by
  refine ramseyUpperBound_of_fourVertexCert (Or.inl rfl) (by decide : 4 ≤ 670)
    (t := pubThreeFiveSixTarget) (degCap := pubThreeFiveSixDegCap) ?_
    (subBounds := pubThreeFiveSixSubBounds) ?_ pubThreeFiveSixCert
    84 270 330 0 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    pubThreeFiveSixMetaOk pubThreeFiveSixProfilesOk pubThreeFiveSixOrbitsOk pubThreeFiveSixWitnessOk
  · intro col; fin_cases col
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFiveSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) (ramsey_triangle_four_clique_six_clique_survey hSurvey)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) (ramsey_triangle_two_five_cliques_survey hSurvey)
  · intro j; fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFourSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeThreeSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFiveFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hSurvey.threeColorThreeFourFive
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 1), (some 0)] (by decide) hSurvey.twoColorFourFive
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), none, (some 1)] (by decide) hSurvey.twoColorThreeSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeThreeFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) (ramsey_three_four_four_from_thirty hSurvey.threeColorThreeThreeFour)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hSurvey.threeColorThreeThreeFive

private def pubThreeSixSixTarget : Fin 3 → ℕ := ![3, 6, 6]

private def pubThreeSixSixDegCap : Fin 3 → ℕ := ![159, 669, 669]

private def pubThreeSixSixSubBounds : Fin 7 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 5, 6], 85)
  | ⟨1, _⟩ => (![3, 4, 6], 271)
  | ⟨2, _⟩ => (![2, 4, 6], 41)
  | ⟨3, _⟩ => (![2, 6, 6], 160)
  | ⟨4, _⟩ => (![2, 6, 5], 85)
  | ⟨5, _⟩ => (![2, 5, 5], 46)
  | ⟨6, _⟩ => (![3, 6, 4], 271)

private def pubThreeSixSixSPos : Quad (Quad (Quad ℕ)) := ⟨⟨⟨35504287704, 0, 0, 0⟩, ⟨0, 3770866720, 0, 0⟩, ⟨0, 0, 3770866720, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 3770866720, 0, 0⟩, ⟨3770866720, 0, 182703484, 0⟩, ⟨0, 182703484, 182703484, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 3770866720, 0⟩, ⟨0, 182703484, 182703484, 0⟩, ⟨3770866720, 182703484, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubThreeSixSixSNeg : Quad (Quad (Quad ℕ)) := ⟨⟨⟨0, 6271124631, 6271124631, 0⟩, ⟨6271124631, 0, 1775493585, 0⟩, ⟨6271124631, 1775493585, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨6271124631, 0, 1775493585, 0⟩, ⟨0, 1161090603, 0, 0⟩, ⟨1775493585, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨6271124631, 1775493585, 0, 0⟩, ⟨1775493585, 0, 0, 0⟩, ⟨0, 0, 1161090603, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubThreeSixSixCaps : Quad (Quad (Quad (List CapNat))) := ⟨⟨⟨[], [⟨164622532, none, (some 0), (some 1), 84, 0, ⟨2, 4, 0, 0⟩⟩, ⟨253297202, none, (some 1), (some 1), 270, 1, ⟨0, 6, 0, 0⟩⟩, ⟨281779484, (some 0), (some 1), (some 1), 40, 2, ⟨1, 6, 0, 0⟩⟩], [], []⟩, ⟨[], [⟨39313809, none, (some 1), (some 1), 270, 1, ⟨0, 6, 0, 0⟩⟩], [⟨6964381, none, (some 0), none, 158, 3, ⟨2, 0, 0, 0⟩⟩, ⟨152148751, none, (some 0), (some 2), 84, 4, ⟨2, 0, 4, 0⟩⟩, ⟨1936000, (some 0), (some 2), (some 1), 45, 5, ⟨1, 4, 2, 0⟩⟩, ⟨484000, (some 1), (some 2), (some 0), 45, 5, ⟨4, 1, 2, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [⟨17859175, none, (some 1), (some 1), 269, 1, ⟨0, 6, 0, 0⟩⟩, ⟨968000, (some 0), (some 1), (some 1), 40, 2, ⟨1, 6, 0, 0⟩⟩], [⟨3820053, none, (some 2), (some 2), 270, 6, ⟨0, 0, 6, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩⟩

private def pubThreeSixSixSqs : Quad (List SqNat) := ⟨[⟨298536, ⟨⟨⟨false, 0⟩, ⟨false, 4⟩, ⟨true, 4⟩, ⟨false, 0⟩⟩, ⟨⟨false, 4⟩, ⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 4⟩, ⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨30968305, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨5187, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨true, 64⟩, ⟨false, 0⟩⟩, ⟨⟨false, 64⟩, ⟨false, 37⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨true, 37⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨10, ⟨⟨⟨false, 0⟩, ⟨false, 3⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 3⟩, ⟨true, 46⟩, ⟨false, 64⟩, ⟨false, 0⟩⟩, ⟨⟨false, 3⟩, ⟨false, 64⟩, ⟨true, 46⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨45021, ⟨⟨⟨false, 0⟩, ⟨false, 32⟩, ⟨true, 32⟩, ⟨false, 0⟩⟩, ⟨⟨true, 32⟩, ⟨false, 0⟩, ⟨true, 9⟩, ⟨false, 0⟩⟩, ⟨⟨false, 32⟩, ⟨false, 9⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨4902, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨true, 64⟩, ⟨false, 0⟩⟩, ⟨⟨false, 64⟩, ⟨false, 9⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨true, 9⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [⟨1870, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨862542, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨true, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 2⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨14154, ⟨⟨⟨false, 12⟩, ⟨false, 4⟩, ⟨false, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 4⟩, ⟨false, 8⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 2⟩, ⟨true, 3⟩, ⟨true, 5⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨4332, ⟨⟨⟨false, 64⟩, ⟨false, 20⟩, ⟨false, 11⟩, ⟨false, 0⟩⟩, ⟨⟨false, 20⟩, ⟨false, 43⟩, ⟨true, 15⟩, ⟨false, 0⟩⟩, ⟨⟨false, 11⟩, ⟨true, 15⟩, ⟨true, 29⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨3653, ⟨⟨⟨false, 48⟩, ⟨false, 15⟩, ⟨false, 8⟩, ⟨false, 0⟩⟩, ⟨⟨false, 15⟩, ⟨false, 33⟩, ⟨true, 11⟩, ⟨false, 0⟩⟩, ⟨⟨false, 8⟩, ⟨true, 11⟩, ⟨true, 22⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨43814, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨1103, ⟨⟨⟨false, 0⟩, ⟨false, 29⟩, ⟨true, 13⟩, ⟨false, 0⟩⟩, ⟨⟨true, 29⟩, ⟨false, 0⟩, ⟨false, 48⟩, ⟨false, 0⟩⟩, ⟨⟨false, 13⟩, ⟨true, 48⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨2195, ⟨⟨⟨false, 48⟩, ⟨true, 37⟩, ⟨false, 19⟩, ⟨false, 0⟩⟩, ⟨⟨true, 37⟩, ⟨false, 3⟩, ⟨false, 18⟩, ⟨false, 0⟩⟩, ⟨⟨false, 19⟩, ⟨false, 18⟩, ⟨true, 28⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [], []⟩

private def pubThreeSixSixCols : List (Quad ℕ) := [⟨0, 1, 2, 3⟩, ⟨0, 2, 1, 3⟩]

private def pubThreeSixSixReps : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩]

private def pubThreeSixSixRepsTree : BinLookup RawPat := (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 1⟩) (.leaf ⟨0, 1, 1, 1, 2, 0⟩)) (.node (.leaf ⟨0, 0, 1, 2, 0, 0⟩) (.leaf ⟨1, 1, 1, 1, 1, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 2⟩) (.leaf ⟨0, 1, 1, 2, 2, 1⟩)) (.node (.leaf ⟨0, 0, 1, 2, 2, 2⟩) (.leaf ⟨1, 1, 2, 2, 1, 1⟩)))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 0⟩) (.leaf ⟨0, 1, 1, 1, 2, 2⟩)) (.node (.leaf ⟨0, 0, 1, 2, 1, 1⟩) (.leaf ⟨1, 1, 1, 1, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 0⟩)) (.leaf ⟨0, 1, 1, 1, 1, 1⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 2⟩) (.leaf ⟨0, 1, 1, 1, 2, 1⟩)) (.node (.leaf ⟨0, 0, 1, 2, 0, 1⟩) (.leaf ⟨1, 1, 1, 1, 1, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 1⟩) (.leaf ⟨0, 1, 2, 1, 2, 1⟩)) (.node (.leaf ⟨0, 1, 1, 1, 1, 0⟩) (.leaf ⟨1, 1, 2, 2, 1, 2⟩)))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨0, 1, 1, 2, 2, 0⟩)) (.node (.leaf ⟨0, 0, 1, 2, 1, 2⟩) (.leaf ⟨1, 1, 1, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 1⟩)) (.leaf ⟨0, 1, 1, 1, 1, 2⟩)))))

private def pubThreeSixSixColsTree : BinLookup (Quad ℕ) := (.node (.leaf ⟨0, 1, 2, 3⟩) (.leaf ⟨0, 2, 1, 3⟩))

private def pubThreeSixSixWitGrid : Quad (Quad (Quad (Quad ℕ))) := ⟨⟨⟨⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x1230102ffff000001000000ffff0000ffffffffffff, 0x200120ffff000001220103ffff0000ffffffffffff, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x7000602040200000600050003020000040003000200, 0xc000b02092a00000b000a0009020000092709000800, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0xa200b20092200000b220c20090a0000092009070807, 0x5200620032200000622072004220000032004200220, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x9260901080100000401030102010000ffffffffffff, 0xb010a01090300000601050103030000ffffffffffff, 0xc010b03092b00000701060304030000ffffffffffff, 0⟩, ⟨0xb2c0c260914000006060506030c000001060006ffff, 0x12001100100000000f000e000d00000006070507030d, 0x142614001300000012011101100100000b2d0c270915, 0⟩, ⟨0xa260b26092c00000706060c040c0000012d010cffff, 0x152115001310000012061106100600000b070a07090d, 0x11271227102700001721170016000000062d0727042d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x3210421022100000921090608060000ffffffffffff, 0x6230721042300000b230c21090b0000ffffffffffff, 0x5210621032300000a210b2109230000ffffffffffff, 0⟩, ⟨0x62c0726042c00000b060a06090c0000012c010dffff, 0x172017011601000012071107100700000707060d040d, 0x112612261026000015201501131100000a270b27092d, 0⟩, ⟨0x5260626032c00000c060b0c0934000000260126ffff, 0x112112211021000014201406130600000c070b0d0935, 0xe200f200d200000112012201020000005270627032d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x9280404ffff000009040304ffff000008040204ffff, 0xb040604ffff00000a040504ffff000009050305ffff, 0xc040704ffff00000b050605ffff000009290405ffff, 0⟩, ⟨0xb2e0608010800000c280508000800000912030effff, 0x12020f02060a000011020e02050a000010020d020310, 0x142812040b300000140211040c2a0000130210040917, 0⟩, ⟨0xa280708013000000b28060e010e0000092e040effff, 0x152412080b0a0000150211080a0a0000130d10080910, 0x112a172406300000122a1702072a0000102a16020430, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x130310050916000010030d03031100000913030fffff, 0x140311050c2b000011030e03050b00000c2905090009, 0x142912050b31000012030f03060b00000b2f06090109, 0⟩, ⟨0x150c110e0a140000110c0e0c051400000a120512ffff, 0x1a00190211100000190018000e100000110d0e0d0515, 0x1b001a04151000001a01190311110000150d110f0a15, 0⟩, ⟨0x1532120e0b140000120c0f0c061400000b120612ffff, 0x1b291a08141000001a06190c11160000140d11130c35, 0x1a351d02123700001d001c00171000001235170d0735, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x102b160304310000130c100909110000092f040fffff, 0x122b1703072b0000150311090a0b00000b29060f010f, 0x112b172506310000152512090b0b00000a2907090131, 0⟩, ⟨0x1234170c07340000140c11120c3400000b130613ffff, 0x1d011c01171100001a07190d11170000120d0f0d0615, 0x1a341d03123600001b281a09141100001533120f0b15, 0⟩, ⟨0x1134172e06360000142e12120b3600000c120712ffff, 0x1a2b1d0c123100001b061a1215160000142f12130b37, 0x19301c240f3000001a2a1d0d123000001135172f0637, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x3240924ffff000004240908ffff000002240808ffff, 0x6250b25ffff000007240c24ffff000004250909ffff, 0x5240a24ffff000006240b24ffff000003250925ffff, 0⟩, ⟨0x62e0b08012e000007280a0801100000042e090effff, 0x1722120a070a00001704110a061000001604100a0410, 0x112815220a2a0000122815040b2a00001028130f0930, 0⟩, ⟨0x5280c080028000006280b0e01280000032e0932ffff, 0x112414220c0a0000122414080b100000102413080937, 0xe221122052a00000f221222062a00000d2210220330, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1029130e093100001605100b04110000042f090fffff, 0x122915050b2b00001705110b0611000007290a090111, 0x112915230a2b00001723120b070b0000062f0b09012f, 0⟩, ⟨0x1232140e0b160000170e11140616000007320c32ffff, 0x1d041a0a121000001c0419100f100000170f11150617, 0x1a321b26153600001d051a0b121100001233140f0b17, 0⟩, ⟨0x1132142c0c140000172c12140714000006330b33ffff, 0x1a291b08143100001d0e1a1412160000122f15130b35, 0x192d1a27113700001c211d10173100000f2d122d0635, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0xd231023033100001025130909360000032f0933ffff, 0xf231223062b0000122514090b11000006290b0f0129, 0xe231123052b0000112514230c0b000005290c090029, 0⟩, ⟨0xf2c122c06340000122e15120b34000006320b32ffff, 0x1c201d11173000001d0f1a1512170000172d12150715, 0x192c1a26113600001a281b09143000001133142d0c15, 0⟩, ⟨0xe2c112c05340000112e152c0a34000005320a32ffff, 0x19231a21113100001a241b2015300000112f152d0a35, 0x182019200e30000019221a20113000000e2d112d0535, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩⟩

private def pubThreeSixSixCert : FourVertexCertData :=
  { sPos := pubThreeSixSixSPos
    sNeg := pubThreeSixSixSNeg
    caps := pubThreeSixSixCaps
    sqs := pubThreeSixSixSqs
    cols := pubThreeSixSixCols
    reps := pubThreeSixSixReps
    repsTree := pubThreeSixSixRepsTree
    colsTree := pubThreeSixSixColsTree
    witGrid := pubThreeSixSixWitGrid }

private theorem pubThreeSixSixMetaOk :
    checkCertMeta 1456 pubThreeSixSixTarget pubThreeSixSixDegCap pubThreeSixSixSubBounds pubThreeSixSixCert = true := by
  decide

private theorem pubThreeSixSixProfilesOk :
    checkProfilesQuad pubThreeSixSixCert.sPos pubThreeSixSixCert.sNeg 159 669 669 0
      (159 + 669 + 669 + 0 - (1456 - 1)) = true := by
  change checkProfilesQuad pubThreeSixSixSPos pubThreeSixSixSNeg 159 669 669 0
    (159 + 669 + 669 + 0 - (1456 - 1)) = true
  decide

private def pubThreeSixSixRepsPartA : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩]

private def pubThreeSixSixRepsPartB : List RawPat := [⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩]

private def pubThreeSixSixRepsPartC : List RawPat := [⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩]

set_option maxHeartbeats 400000 in
private theorem pubThreeSixSixOrbitsPartAOk :
    checkOrbitsFast (1456 - 3) pubThreeSixSixSPos pubThreeSixSixSNeg pubThreeSixSixCaps pubThreeSixSixSqs
      pubThreeSixSixCols allRawVps pubThreeSixSixRepsPartA = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeSixSixOrbitsPartBOk :
    checkOrbitsFast (1456 - 3) pubThreeSixSixSPos pubThreeSixSixSNeg pubThreeSixSixCaps pubThreeSixSixSqs
      pubThreeSixSixCols allRawVps pubThreeSixSixRepsPartB = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeSixSixOrbitsPartCOk :
    checkOrbitsFast (1456 - 3) pubThreeSixSixSPos pubThreeSixSixSNeg pubThreeSixSixCaps pubThreeSixSixSqs
      pubThreeSixSixCols allRawVps pubThreeSixSixRepsPartC = true := by
  decide

private theorem pubThreeSixSixOrbitsOk :
    checkOrbitsFast (1456 - 3) pubThreeSixSixCert.sPos pubThreeSixSixCert.sNeg pubThreeSixSixCert.caps pubThreeSixSixCert.sqs
      pubThreeSixSixCert.cols allRawVps pubThreeSixSixCert.reps = true := by
  change checkOrbitsFast (1456 - 3) pubThreeSixSixSPos pubThreeSixSixSNeg pubThreeSixSixCaps pubThreeSixSixSqs
    pubThreeSixSixCols allRawVps pubThreeSixSixReps = true
  have hSplit : pubThreeSixSixReps = ((pubThreeSixSixRepsPartA ++ pubThreeSixSixRepsPartB) ++ pubThreeSixSixRepsPartC) := rfl
  rw [hSplit]
  exact (checkOrbitsFast_append (checkOrbitsFast_append pubThreeSixSixOrbitsPartAOk pubThreeSixSixOrbitsPartBOk) pubThreeSixSixOrbitsPartCOk)

set_option maxHeartbeats 400000 in
private theorem pubThreeSixSixWitnessOk :
    checkAllPatsQuad pubThreeSixSixTarget pubThreeSixSixCert.reps.length pubThreeSixSixCert.cols.length
      pubThreeSixSixCert.repsTree pubThreeSixSixCert.colsTree allRawVpsTree pubThreeSixSixCert.witGrid = true := by
  have hlenR : pubThreeSixSixCert.reps.length = 30 := rfl
  have hlenC : pubThreeSixSixCert.cols.length = 2 := rfl
  rw [hlenR, hlenC]
  change checkAllPatsQuad pubThreeSixSixTarget 30 2
    pubThreeSixSixRepsTree pubThreeSixSixColsTree allRawVpsTree pubThreeSixSixWitGrid = true
  decide

/-- `R(3, 6, 6) ≤ 1456` under the survey hypotheses. -/
theorem ramsey_triangle_two_six_cliques_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![3, 6, 6] 1456 := by
  refine ramseyUpperBound_of_fourVertexCert (Or.inl rfl) (by decide : 4 ≤ 1456)
    (t := pubThreeSixSixTarget) (degCap := pubThreeSixSixDegCap) ?_
    (subBounds := pubThreeSixSixSubBounds) ?_ pubThreeSixSixCert
    159 669 669 0 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    pubThreeSixSixMetaOk pubThreeSixSixProfilesOk pubThreeSixSixOrbitsOk pubThreeSixSixWitnessOk
  · intro col; fin_cases col
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorSixSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) (ramsey_triangle_five_clique_six_clique_survey hSurvey)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) (ramsey_triangle_five_clique_six_clique_survey hSurvey)
  · intro j; fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFiveSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) (ramsey_triangle_four_clique_six_clique_survey hSurvey)
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFourSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorSixSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 1), (some 0)] (by decide) hSurvey.twoColorFiveSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFiveFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) (ramsey_triangle_four_clique_six_clique_survey hSurvey)

end TruthMines.MulticolorRamsey
