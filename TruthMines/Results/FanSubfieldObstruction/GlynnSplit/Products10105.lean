module

public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Checks
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height0126
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height014
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Height101
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Data10105

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

theorem products10105x01266 : Products row10105 row01266 basis10105x01266
    combine10105x01266 inverse10105x01266 left10105x01266 right10105x01266 :=
  Products.of_check height10105.wide_eq height01266.wide_eq basisEncoding10105x01266
    rfl rfl rfl rfl

theorem products10105x01463 : Products row10105 row01463 basis10105x01463
    combine10105x01463 inverse10105x01463 left10105x01463 right10105x01463 :=
  Products.of_check height10105.wide_eq height01463.wide_eq basisEncoding10105x01463
    rfl rfl rfl rfl

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs
