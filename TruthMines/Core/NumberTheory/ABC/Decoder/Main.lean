-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ABC.Decoder.Robust
import TruthMines.Core.NumberTheory.ABC.Decoder.OrbitProof
import TruthMines.Core.NumberTheory.ABC.Decoder.PacketRealize

/-!
# Decoder theorem

Here we combine orbit construction, packet/interpolation, and robust decoding
to obtain the specification used in Assembly.
-/

namespace TruthMines.Core.NumberTheory.ABC.Decoder

/-- Strong packet systems with robust decoding exist for all sufficiently large `q`. -/
public theorem decoder : Spec :=
  spec_of_orbit_frame orbitStatement frame_realize

end TruthMines.Core.NumberTheory.ABC.Decoder
