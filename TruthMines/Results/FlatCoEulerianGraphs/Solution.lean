module

public import TruthMines.Results.FlatCoEulerianGraphs.Statement
import TruthMines.Results.FlatCoEulerianGraphs.MainTheorems

/-!
# Solution for Flat Co-Eulerian Graphs over `𝔽₂`
-/

set_option autoImplicit false

namespace TruthMines.Results.FlatCoEulerianGraphs

public theorem noOddOrderFlatCoEulerianLtTwentyNine :
    Claim.noOddOrderFlatCoEulerianLtTwentyNine := by
  intro n G _ hodd hge hlt hconn hflat
  have hge29 : 29 ≤ Fintype.card (Fin n) :=
    no_odd_order_flat_coeulerian_lt_29_aux hconn hflat
      (by simpa [Fintype.card_fin] using hodd) (by simpa [Fintype.card_fin] using hge)
  rw [Fintype.card_fin] at hge29
  omega

public theorem oddOrderFlatCoEulerianRankBound :
    Claim.oddOrderFlatCoEulerianRankBound := by
  intro n r G _ hodd hge hconn hflat hreg
  have hbounds := odd_order_flat_coeulerian_rank_and_order_bound_aux hconn hflat
    (by simpa [Fintype.card_fin] using hodd) (by simpa [Fintype.card_fin] using hge)
    hreg hconn.nonempty.some
  simpa [Fintype.card_fin] using hbounds.2.2.2

public theorem twoBlockFlatCoEulerianEvenOrder :
    Claim.twoBlockFlatCoEulerianEvenOrder := by
  intro n G _ x hconn hflat heul htwo
  have heven := two_block_flat_coeulerian_even_order_aux hconn hflat heul htwo
  simpa [Fintype.card_fin] using heven

public theorem triangleFreeOddOrderFlatCoEulerianBound :
    Claim.triangleFreeOddOrderFlatCoEulerianBound := by
  intro n r G _ x hodd hge hconn hflat hreg htf
  have hbounds := odd_order_triangle_free_flat_coeulerian_bound_aux hconn hflat
    (by simpa [Fintype.card_fin] using hodd) (by simpa [Fintype.card_fin] using hge)
    hreg htf
  simpa [Fintype.card_fin] using hbounds

public theorem all_dist2_touch_block_even_order.{u} :
    Claim.all_dist2_touch_block_even_order.{u} := by
  intro V _ _ G _ hconn hflat heul x P hP htouch
  exact all_dist2_touch_block_even_order_aux hconn hflat heul hP htouch

public theorem two_block_flat_coeulerian_even_order.{u} :
    Claim.two_block_flat_coeulerian_even_order.{u} := by
  intro V _ _ G _ hconn hflat heul x htwo
  exact two_block_flat_coeulerian_even_order_aux hconn hflat heul htwo

public theorem odd_order_flat_coeulerian_rank_and_order_bound.{u} :
    Claim.odd_order_flat_coeulerian_rank_and_order_bound.{u} := by
  intro V _ _ G _ hconn hflat hodd hcard r hreg x
  exact odd_order_flat_coeulerian_rank_and_order_bound_aux hconn hflat hodd hcard hreg x

public theorem odd_order_triangle_free_flat_coeulerian_bound.{u} :
    Claim.odd_order_triangle_free_flat_coeulerian_bound.{u} := by
  intro V _ _ G _ hconn hflat hodd hcard r hreg x htf
  exact odd_order_triangle_free_flat_coeulerian_bound_aux hconn hflat hodd hcard hreg htf

public theorem no_odd_order_flat_coeulerian_lt_29.{u} :
    Claim.no_odd_order_flat_coeulerian_lt_29.{u} := by
  intro V _ _ G _ hconn hflat hodd hcard
  exact no_odd_order_flat_coeulerian_lt_29_aux hconn hflat hodd hcard

public theorem completeGraph_even_flat_coeulerian_witness :
    Claim.completeGraph_even_flat_coeulerian_witness :=
  completeGraph_even_flat_coeulerian_witness_aux

end TruthMines.Results.FlatCoEulerianGraphs
