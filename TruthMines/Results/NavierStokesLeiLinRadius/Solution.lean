module

public import TruthMines.Results.NavierStokesLeiLinRadius.Statement
import TruthMines.Results.NavierStokesLeiLinRadius.LacunaryTwoArcLowerBound
import TruthMines.Results.NavierStokesLeiLinRadius.GlobalMildRegularity

/-!
# Solution for 3D Navier–Stokes Critical Lei–Lin Bilinear Constants and Global Regularity Radius
-/

set_option autoImplicit false

namespace TruthMines.Results.NavierStokesLeiLinRadius

public theorem navierStokesLeiLinBilinearBoundsResolution :
    Claim.navierStokesLeiLinBilinearBoundsResolution :=
  ⟨eleven_div_32_lt_zhang_liu_constant,
   ⟨lacunary_constant_gt_31969_div_100000, twoArcLacunaryConstant_lt_11_div_32⟩,
   fun _ hmz hdiv hreal hu1 =>
     torus_tsum_navierStokes_leiLin_bilinear_bound_11_32 hmz hdiv hreal hu1,
   fun _ hmeas hdiv hreal hum1 hu1 =>
     r3_navierStokes_leiLin_bilinear_bound_11_32 hmeas hdiv hreal hum1 hu1,
   two_arc_lacunary_lower_bound⟩

public theorem torusNavierStokesExpandedLeiLinGlobalRegularityRadius :
    Claim.torusNavierStokesExpandedLeiLinGlobalRegularityRadius :=
  ⟨fun _ hμ => zhangLiuRadius_lt_solenoidalDualityRadius hμ,
   fun _ hμ _ hmz₀ hdiv₀ hreal₀ hu₀_1 hsmall =>
     torus_navierStokes_global_mild_existence_32_11 hμ hmz₀ hdiv₀ hreal₀ hu₀_1 hsmall,
   fun _ hμ => torus_navierStokes_beyond_zhang_liu_witness hμ⟩

end TruthMines.Results.NavierStokesLeiLinRadius
