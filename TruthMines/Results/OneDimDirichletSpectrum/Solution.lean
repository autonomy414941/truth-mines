module

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import TruthMines.Results.OneDimDirichletSpectrum.Statement
import TruthMines.Results.OneDimDirichletSpectrum.RayRealization

set_option autoImplicit false

namespace TruthMines.Results.OneDimDirichletSpectrum

public theorem oneDimDirichletSpectrumGapAndRayOrigin6011_proved :
    Claim.oneDimDirichletSpectrumGapAndRayOrigin6011_proved :=
  ⟨dirichletSpectrum_inter_Ioo_empty,
    dirichletRaySet_nonempty,
    dirichletRayOrigin_ge_6011⟩

end TruthMines.Results.OneDimDirichletSpectrum
