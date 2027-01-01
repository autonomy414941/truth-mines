module

public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.FreeMaxwellPlaquetteCovariance
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PeriodicInfiniteVolumeLimit
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.TileTreeGaugeAndEntropy

/-!
# 4D Torus Mesoscopic Tiling, Forest Gauge Fixing, Multi-Tile Entropy Subadditivity, and Plaquette Covariance Lower Bound

Completes the finite-torus weak-coupling mesoscopic `(1, 2)`-plaquette axial connected covariance
lower bound (`wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound`) on arbitrary-parity 4D
periodic tori `∏_{ν=0}^3 (ℤ / L_ν ℤ)` (`L_ν ≥ 8 * ⌊β ^ (1 / 24)⌋₊ + 8`):

1. **Disjoint 4D Mesoscopic Box Decomposition** (`tileSiteEquiv`, `inTileLinkEquiv`,
   `inTilePlaquetteEquiv`, `card_crossTileLink_le`, `card_crossPlaquette_le`):
   Partitions `∏_ν (ℤ / L_ν ℤ)` into vertex-disjoint 4D boxes of side lengths `m_{α, ν} ∈ [n, 2n - 1]`,
   classifying all torus links into tile-interior tree links, tile-interior non-tree links, and
   `≤ 32 n³ K_tiles` cross-tile links, and all torus plaquettes into tile-interior plaquettes and
   `≤ 256 n³ K_tiles` cross-tile plaquettes whose links lie exclusively in tile spanning trees,
   tile surface non-tree sets `BoxSurfaceNonTreeLink`, or `CrossTileLink`.
2. **Coordinate-Ordered Spanning-Forest Gauge Fixing** (`tileSpanningForest`,
   `isRankedForest_tileSpanningForest`, `integral_configHaar_of_gaugeInvariant`):
   Instantiates `TruthMines.Core.MeasureTheory.GaugeTheory.IsRankedForest` on the disjoint union of
   all tiles' coordinate-ordered spanning trees and applies
   `TruthMines.Core.MeasureTheory.GaugeTheory.integral_configHaar_eq_chordHaar` to reduce
   `partitionFunction N L β` and `wilsonExpectation N L β` of every gauge-invariant observable to
   the forest-gauged integral over `(∀ α, BoxNonTreeLink m_α → SU(N)) × CrossCfg`.
3. **Cross-Tile Partition Ratio & Multi-Tile Relative-Entropy Subadditivity**
   (`torusPartRatio_le`, `exists_goodTile_marginal_kl_le`):
   Combines `boxTile_partition_gaussian_bounds` on each tile with small-ball integration on
   cross-tile links to bound `(∏_α Z_{m_α}) / Z_{N, L}(β) ≤ exp((288 D + 1030) n³ (log β) K_tiles)`,
   and applies product-measure relative-entropy subadditivity to select a tile `α_*` whose exact
   torus marginal density `r_{α_*}` satisfies
   `∫ r_{α_*} log r_{α_*} dμ_{m_{α_*}, 0} ≤ (288 D + 1030) n³ log β`.
4. **Torus Shift Invariance & Connected Plaquette Covariance Lower Bound**
   (`wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound`):
   Applies `exists_boxTile_l2Coupling_of_kl_le`, 4D torus translation invariance,
   `covariance_ge_wick_sub_of_l2Coupling`, `sum_wick_boxMaxwellProj_ge`, and
   `suNFreeMaxwellWickCovariance_ge_inv_r_pow_eight` across `boxAxialSites m_{α_*} r`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Filter Topology Set Finset Matrix
open scoped BigOperators Matrix ENNReal NNReal

/-! ## Section 1: 1D and 4D Periodic Torus Partition into Mesoscopic Boxes -/

/-- Side length of the `k`-th 1D tile (`k < M / n`) partitioning `ZMod M` into `M / n` contiguous
blocks of length `n` (for `k + 1 < M / n`) and `n + (M % n) ∈ [n, 2n - 1]` (for the last block). -/
def tile1DSide (M n : ℕ) (k : Fin (M / n)) : ℕ :=
  if (k : ℕ) + 1 < M / n then n else M - (k : ℕ) * n

theorem tile1DSide_ge {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) (k : Fin (M / n)) :
    n ≤ tile1DSide M n k := by
  unfold tile1DSide
  split_ifs with hk
  · exact le_refl n
  · have hq_pos : 2 ≤ M / n := (Nat.le_div_iff_mul_le hn).mpr hM
    have hk_eq : (k : ℕ) + 1 = M / n := by omega
    have hdiv := Nat.div_add_mod M n
    have hmul : (k : ℕ) * n + n = n * (M / n) := by
      calc
        (k : ℕ) * n + n = ((k : ℕ) + 1) * n := by ring
        _ = (M / n) * n := by rw [hk_eq]
        _ = n * (M / n) := Nat.mul_comm _ _
    omega

theorem tile1DSide_lt_two_mul {M n : ℕ} (hn : 1 ≤ n) (_hM : 2 * n ≤ M) (k : Fin (M / n)) :
    tile1DSide M n k < 2 * n := by
  unfold tile1DSide
  split_ifs with hk
  · omega
  · have hk_lt : (k : ℕ) < M / n := k.2
    have hk_eq : (k : ℕ) + 1 = M / n := by omega
    have hdiv := Nat.div_add_mod M n
    have hmod : M % n < n := Nat.mod_lt M hn
    have hmul : (k : ℕ) * n + n = n * (M / n) := by
      calc
        (k : ℕ) * n + n = ((k : ℕ) + 1) * n := by ring
        _ = (M / n) * n := by rw [hk_eq]
        _ = n * (M / n) := Nat.mul_comm _ _
    omega

theorem tile1DSide_le_two_mul {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) (k : Fin (M / n)) :
    tile1DSide M n k ≤ 2 * n :=
  le_of_lt (tile1DSide_lt_two_mul hn hM k)

theorem tile1DSide_pos {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) (k : Fin (M / n)) :
    1 ≤ tile1DSide M n k :=
  le_trans hn (tile1DSide_ge hn hM k)

theorem tile1D_index_lt {M n : ℕ} (_hn : 1 ≤ n) (_hM : 2 * n ≤ M)
    (p : Σ k : Fin (M / n), Fin (tile1DSide M n k)) :
    (p.1 : ℕ) * n + (p.2 : ℕ) < M := by
  rcases p with ⟨k, j⟩
  dsimp only
  have hj : (j : ℕ) < tile1DSide M n k := j.2
  unfold tile1DSide at hj
  have hqn : (M / n) * n ≤ M := Nat.div_mul_le_self M n
  split_ifs at hj with hk
  · have h1 : (k : ℕ) * n + (j : ℕ) < ((k : ℕ) + 1) * n := by
      calc
        (k : ℕ) * n + (j : ℕ) < (k : ℕ) * n + n := Nat.add_lt_add_left hj _
        _ = ((k : ℕ) + 1) * n := by ring
    have h2 : ((k : ℕ) + 1) * n ≤ (M / n) * n := Nat.mul_le_mul_right n (le_of_lt hk)
    exact lt_of_lt_of_le h1 (le_trans h2 hqn)
  · have hkn : (k : ℕ) * n ≤ (M / n) * n := Nat.mul_le_mul_right n (le_of_lt k.2)
    have hknM : (k : ℕ) * n ≤ M := le_trans hkn hqn
    omega

/-- Bijection `(Σ k : Fin (M / n), Fin (tile1DSide M n k)) ≃ Fin M` for `1 ≤ n` and `2 * n ≤ M`. -/
def tile1DFinEquiv {M n : ℕ} (hn : 1 ≤ n) (hM : 2 * n ≤ M) :
    (Σ k : Fin (M / n), Fin (tile1DSide M n k)) ≃ Fin M where
  toFun p := ⟨(p.1 : ℕ) * n + (p.2 : ℕ), tile1D_index_lt hn hM p⟩
  invFun x :=
    let q : ℕ := min ((x : ℕ) / n) (M / n - 1)
    have hq_pos : 2 ≤ M / n := (Nat.le_div_iff_mul_le hn).mpr hM
    have hq_lt : q < M / n := lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    let k : Fin (M / n) := ⟨q, hq_lt⟩
    have hqn_le : q * n ≤ (x : ℕ) :=
      le_trans (Nat.mul_le_mul_right n (Nat.min_le_left _ _)) (Nat.div_mul_le_self (x : ℕ) n)
    ⟨k, ⟨(x : ℕ) - q * n, by
      show (x : ℕ) - q * n < tile1DSide M n k
      unfold tile1DSide
      change (x : ℕ) - q * n < if q + 1 < M / n then n else M - q * n
      split_ifs with hlt
      · have hq_lt_sub : q < M / n - 1 := by omega
        have hq_eq : q = (x : ℕ) / n := by
          dsimp only [q]
          rcases le_total ((x : ℕ) / n) (M / n - 1) with hle | hge
          · exact Nat.min_eq_left hle
          · omega
        rw [hq_eq]
        have hdiv := Nat.div_add_mod (x : ℕ) n
        have hmod : (x : ℕ) % n < n := Nat.mod_lt (x : ℕ) hn
        have hcomm : ((x : ℕ) / n) * n = n * ((x : ℕ) / n) := Nat.mul_comm _ _
        omega
      · have hx_lt : (x : ℕ) < M := x.2
        omega⟩⟩
  left_inv := by
    rintro ⟨k, j⟩
    have hj : (j : ℕ) < tile1DSide M n k := j.2
    unfold tile1DSide at hj
    have hdiv_add : ((k : ℕ) * n + (j : ℕ)) / n = (k : ℕ) + (j : ℕ) / n := by
      have hcomm : (k : ℕ) * n + (j : ℕ) = (j : ℕ) + (k : ℕ) * n := Nat.add_comm _ _
      rw [hcomm, Nat.add_mul_div_right _ _ hn, Nat.add_comm]
    have hq_eq : min (((k : ℕ) * n + (j : ℕ)) / n) (M / n - 1) = (k : ℕ) := by
      split_ifs at hj with hk
      · have hj_div : (j : ℕ) / n = 0 := Nat.div_eq_of_lt hj
        rw [hdiv_add, hj_div, Nat.add_zero]
        exact Nat.min_eq_left (by omega)
      · have hk_lt : (k : ℕ) < M / n := k.2
        have hk_eq : (k : ℕ) = M / n - 1 := by omega
        rw [hdiv_add, ← hk_eq]
        exact Nat.min_eq_right (Nat.le_add_right _ _)
    have hk_fin : (⟨min (((k : ℕ) * n + (j : ℕ)) / n) (M / n - 1),
        lt_of_le_of_lt (Nat.min_le_right _ _) (by
          have : 2 ≤ M / n := (Nat.le_div_iff_mul_le hn).mpr hM; omega)⟩ : Fin (M / n)) = k := by
      ext; exact hq_eq
    refine Sigma.ext hk_fin ?_
    refine (Fin.heq_ext_iff (congrArg (tile1DSide M n) hk_fin)).mpr ?_
    dsimp only
    rw [hq_eq]
    omega
  right_inv x := by
    ext
    dsimp only
    have hqn_le : min ((x : ℕ) / n) (M / n - 1) * n ≤ (x : ℕ) :=
      le_trans (Nat.mul_le_mul_right n (Nat.min_le_left _ _)) (Nat.div_mul_le_self (x : ℕ) n)
    omega

/-- Bijection `Fin M ≃ ZMod M` for `[NeZero M]`. -/
def finZModEquiv (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun i := (i.1 : ZMod M)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := by
    ext
    exact ZMod.val_natCast_of_lt i.2
  right_inv z := ZMod.natCast_zmod_val z

/-- Bijection `(Σ k : Fin (M / n), Fin (tile1DSide M n k)) ≃ ZMod M` for `1 ≤ n` and `2 * n ≤ M`. -/
def tile1DEquiv {M n : ℕ} [NeZero M] (hn : 1 ≤ n) (hM : 2 * n ≤ M) :
    (Σ k : Fin (M / n), Fin (tile1DSide M n k)) ≃ ZMod M :=
  (tile1DFinEquiv hn hM).trans (finZModEquiv M)

theorem tile1DEquiv_apply {M n : ℕ} [NeZero M] (hn : 1 ≤ n) (hM : 2 * n ≤ M)
    (k : Fin (M / n)) (j : Fin (tile1DSide M n k)) :
    tile1DEquiv hn hM ⟨k, j⟩ = (((k : ℕ) * n + (j : ℕ) : ℕ) : ZMod M) :=
  rfl

theorem tile1DEquiv_add_one_inside {M n : ℕ} [NeZero M] (hn : 1 ≤ n) (hM : 2 * n ≤ M)
    (k : Fin (M / n)) (j : Fin (tile1DSide M n k)) (hj : (j : ℕ) + 1 < tile1DSide M n k) :
    tile1DEquiv hn hM ⟨k, j⟩ + 1 = tile1DEquiv hn hM ⟨k, ⟨(j : ℕ) + 1, hj⟩⟩ := by
  rw [tile1DEquiv_apply, tile1DEquiv_apply]
  have h1 : (k : ℕ) * n + ((j : ℕ) + 1) = ((k : ℕ) * n + (j : ℕ)) + 1 := by omega
  have hcast : ((((k : ℕ) * n + ((j : ℕ) + 1) : ℕ)) : ZMod M) =
      (((((k : ℕ) * n + (j : ℕ)) + 1 : ℕ)) : ZMod M) := congrArg Nat.cast h1
  rw [hcast]
  simp [Nat.cast_add, Nat.cast_one, add_assoc]

/-- Shifting `+ 1` from the top end `(j : ℕ) + 1 = tile1DSide M n k` of any 1D tile lands at
local coordinate `0` of the next (cyclically wrapped) 1D tile. -/
theorem tile1DEquiv_symm_add_one_at_end {M n : ℕ} [NeZero M] (hn : 1 ≤ n) (hM : 2 * n ≤ M)
    (k : Fin (M / n)) (j : Fin (tile1DSide M n k)) (hj : (j : ℕ) + 1 = tile1DSide M n k) :
    (((tile1DEquiv hn hM).symm (tile1DEquiv hn hM ⟨k, j⟩ + 1)).2 : ℕ) = 0 := by
  have hq_pos : 2 ≤ M / n := (Nat.le_div_iff_mul_le hn).mpr hM
  by_cases hk : (k : ℕ) + 1 < M / n
  · let k' : Fin (M / n) := ⟨(k : ℕ) + 1, hk⟩
    let j' : Fin (tile1DSide M n k') := ⟨0, tile1DSide_pos hn hM k'⟩
    have hside : tile1DSide M n k = n := by
      unfold tile1DSide; simp only [hk, ↓reduceIte]
    have heq : tile1DEquiv hn hM ⟨k, j⟩ + 1 = tile1DEquiv hn hM ⟨k', j'⟩ := by
      rw [tile1DEquiv_apply, tile1DEquiv_apply]
      have hnat : ((k : ℕ) * n + (j : ℕ)) + 1 = ((k : ℕ) + 1) * n + 0 := by
        calc
          ((k : ℕ) * n + (j : ℕ)) + 1 = (k : ℕ) * n + ((j : ℕ) + 1) := by omega
          _ = (k : ℕ) * n + n := by rw [hj, hside]
          _ = ((k : ℕ) + 1) * n + 0 := by ring
      have hcast : (((((k : ℕ) * n + (j : ℕ)) + 1 : ℕ)) : ZMod M) =
          ((((k : ℕ) + 1) * n + 0 : ℕ) : ZMod M) := congrArg Nat.cast hnat
      simpa [k', j', Nat.cast_add, Nat.cast_one, add_assoc] using hcast
    rw [heq, Equiv.symm_apply_apply]
  · let k' : Fin (M / n) := ⟨0, by omega⟩
    let j' : Fin (tile1DSide M n k') := ⟨0, tile1DSide_pos hn hM k'⟩
    have hside : tile1DSide M n k = M - (k : ℕ) * n := by
      unfold tile1DSide; simp only [hk, ↓reduceIte]
    have hkn_le : (k : ℕ) * n ≤ M :=
      le_trans (Nat.mul_le_mul_right n (le_of_lt k.2)) (Nat.div_mul_le_self M n)
    have heq : tile1DEquiv hn hM ⟨k, j⟩ + 1 = tile1DEquiv hn hM ⟨k', j'⟩ := by
      rw [tile1DEquiv_apply, tile1DEquiv_apply]
      have hnat : ((k : ℕ) * n + (j : ℕ)) + 1 = M := by omega
      have hcast : (((((k : ℕ) * n + (j : ℕ)) + 1 : ℕ)) : ZMod M) = (M : ZMod M) :=
        congrArg Nat.cast hnat
      rw [ZMod.natCast_self M] at hcast
      have hrhs : ((((k' : ℕ) * n + (j' : ℕ) : ℕ)) : ZMod M) = 0 := by simp [k', j']
      rw [hrhs]
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hcast
    rw [heq, Equiv.symm_apply_apply]

/-- 4D tile index grid `∏_{ν=0}^3 Fin (L ν / n)`. -/
abbrev TileIdx (L : Fin 4 → ℕ) (n : ℕ) := ∀ ν : Fin 4, Fin (L ν / n)

/-- Side-length vector `m_α : Fin 4 → ℕ` of tile `α : TileIdx L n`. -/
def tileSide (L : Fin 4 → ℕ) (n : ℕ) (α : TileIdx L n) (ν : Fin 4) : ℕ :=
  tile1DSide (L ν) n (α ν)

theorem tileSide_ge {L : Fin 4 → ℕ} {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (α : TileIdx L n) (ν : Fin 4) :
    n ≤ tileSide L n α ν :=
  tile1DSide_ge hn (hL ν) (α ν)

theorem tileSide_le_two_mul {L : Fin 4 → ℕ} {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (α : TileIdx L n) (ν : Fin 4) :
    tileSide L n α ν ≤ 2 * n :=
  tile1DSide_le_two_mul hn (hL ν) (α ν)

theorem tileSide_pos {L : Fin 4 → ℕ} {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (α : TileIdx L n) (ν : Fin 4) :
    1 ≤ tileSide L n α ν :=
  tile1DSide_pos hn (hL ν) (α ν)

/-- 4D torus site partition equivalence
`(Σ α : TileIdx L n, BoxSite (tileSide L n α)) ≃ Site4D L`. -/
def tileSiteEquiv {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    (Σ α : TileIdx L n, BoxSite (tileSide L n α)) ≃ Site4D L where
  toFun p ν := tile1DEquiv hn (hL ν) ⟨p.1 ν, p.2 ν⟩
  invFun x :=
    ⟨fun ν => ((tile1DEquiv hn (hL ν)).symm (x ν)).1,
     fun ν => ((tile1DEquiv hn (hL ν)).symm (x ν)).2⟩
  left_inv := by
    rintro ⟨α, y⟩
    dsimp only
    have hα : (fun ν => ((tile1DEquiv hn (hL ν)).symm (tile1DEquiv hn (hL ν) ⟨α ν, y ν⟩)).1) = α := by
      funext ν; rw [Equiv.symm_apply_apply]
    refine Sigma.ext hα ?_
    refine Function.hfunext rfl fun ν ν' hν' => ?_
    obtain rfl : ν = ν' := eq_of_heq hν'
    refine (Fin.heq_ext_iff (congrFun (congrArg (tileSide L n) hα) ν)).mpr ?_
    have hν := (tile1DEquiv hn (hL ν)).left_inv ⟨α ν, y ν⟩
    exact congrArg (fun q : Σ k : Fin (L ν / n), Fin (tile1DSide (L ν) n k) => (q.2 : ℕ)) hν
  right_inv x := by
    funext ν
    exact (tile1DEquiv hn (hL ν)).apply_symm_apply (x ν)

theorem embedTileSite_boxShift {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (α : TileIdx L n) (y : BoxSite (tileSide L n α)) (μ : Fin 4)
    (hy : (y μ : ℕ) + 1 < tileSide L n α μ) :
    shiftSite (tileSiteEquiv hn hL ⟨α, y⟩) μ =
      tileSiteEquiv hn hL ⟨α, boxShift y μ hy⟩ := by
  funext ν
  unfold shiftSite
  by_cases hν : ν = μ
  · subst hν
    rw [Function.update_self]
    change tile1DEquiv hn (hL ν) ⟨α ν, y ν⟩ + 1 =
      tile1DEquiv hn (hL ν) ⟨α ν, boxShift y ν hy ν⟩
    have hbs : boxShift y ν hy ν = ⟨(y ν : ℕ) + 1, hy⟩ := by
      ext; exact boxShift_apply_eq y ν hy
    rw [hbs]
    exact tile1DEquiv_add_one_inside hn (hL ν) (α ν) (y ν) hy
  · rw [Function.update_of_ne hν]
    change tile1DEquiv hn (hL ν) ⟨α ν, y ν⟩ =
      tile1DEquiv hn (hL ν) ⟨α ν, boxShift y μ hy ν⟩
    rw [boxShift_apply_ne y hy hν]

/-- Predicate characterizing 4D torus links `(x, μ)` that cross from the top `μ`-face of a tile
into the adjacent tile. -/
def isCrossTileLink {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) (e : Link4D L) : Prop :=
  let p := (tileSiteEquiv hn hL).symm e.1
  ¬ ((p.2 e.2 : ℕ) + 1 < tileSide L n p.1 e.2)

instance instDecidableIsCrossTileLink {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) (e : Link4D L) :
    Decidable (isCrossTileLink hn hL e) := by
  unfold isCrossTileLink; infer_instance

/-- Type of cross-tile links on `Link4D L`. -/
abbrev CrossTileLink {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :=
  { e : Link4D L // isCrossTileLink hn hL e }

/-- Equivalence between tile-interior links `Σ α, BoxLink (tileSide L n α)` and non-cross torus
links `{e : Link4D L // ¬ isCrossTileLink hn hL e}`. -/
def inTileLinkEquiv {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    (Σ α : TileIdx L n, BoxLink (tileSide L n α)) ≃
      { e : Link4D L // ¬ isCrossTileLink hn hL e } where
  toFun p :=
    ⟨(tileSiteEquiv hn hL ⟨p.1, p.2.1.1⟩, p.2.1.2), by
      unfold isCrossTileLink
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact not_not.mpr p.2.2⟩
  invFun e :=
    let p := (tileSiteEquiv hn hL).symm e.1.1
    have hp : (p.2 e.1.2 : ℕ) + 1 < tileSide L n p.1 e.1.2 := by
      have hnc := e.2
      unfold isCrossTileLink at hnc
      exact not_not.mp hnc
    ⟨p.1, ⟨(p.2, e.1.2), hp⟩⟩
  left_inv := by
    rintro ⟨α, ⟨⟨y, μ⟩, hy⟩⟩
    dsimp only
    generalize_proofs hp
    have hsym : (tileSiteEquiv hn hL).symm (tileSiteEquiv hn hL ⟨α, y⟩) = ⟨α, y⟩ :=
      Equiv.symm_apply_apply _ _
    revert hp
    rw [hsym]
    intro _
    rfl
  right_inv := by
    rintro ⟨⟨x, μ⟩, _he⟩
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]

@[simp]
theorem inTileLinkEquiv_coe {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (α : TileIdx L n) (e : BoxLink (tileSide L n α)) :
    (inTileLinkEquiv hn hL ⟨α, e⟩).1 = (tileSiteEquiv hn hL ⟨α, e.1.1⟩, e.1.2) :=
  rfl

/-- Counting bound on cross-tile links: at most `32 * n³ * card(TileIdx L n)`. -/
theorem card_crossTileLink_le {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    Fintype.card (CrossTileLink hn hL) ≤ 32 * n ^ 3 * Fintype.card (TileIdx L n) := by
  let f : CrossTileLink hn hL → TileIdx L n × Fin 4 × (Fin 3 → Fin (2 * n)) :=
    fun e =>
      let p := (tileSiteEquiv hn hL).symm e.1.1
      let μ := e.1.2
      (p.1, μ, fun i : Fin 3 =>
        ⟨(p.2 (μ.succAbove i) : ℕ),
          lt_of_lt_of_le (p.2 (μ.succAbove i)).2 (tileSide_le_two_mul hn hL p.1 _)⟩)
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ heq
    have hα : ((tileSiteEquiv hn hL).symm e₁.1.1).1 =
        ((tileSiteEquiv hn hL).symm e₂.1.1).1 := congrArg Prod.fst heq
    have hμ : e₁.1.2 = e₂.1.2 := congrArg (fun q => q.2.1) heq
    have hcoords : ∀ i : Fin 3,
        (((tileSiteEquiv hn hL).symm e₁.1.1).2 (e₁.1.2.succAbove i) : ℕ) =
          (((tileSiteEquiv hn hL).symm e₂.1.1).2 (e₂.1.2.succAbove i) : ℕ) := by
      intro i
      exact congrArg (fun q : TileIdx L n × Fin 4 × (Fin 3 → Fin (2 * n)) => (q.2.2 i : ℕ)) heq
    apply Subtype.ext
    rcases e₁ with ⟨⟨x₁, μ₁⟩, hc₁⟩
    rcases e₂ with ⟨⟨x₂, μ₂⟩, hc₂⟩
    dsimp only at hμ hα hcoords
    subst hμ
    have hp_eq : (tileSiteEquiv hn hL).symm x₁ = (tileSiteEquiv hn hL).symm x₂ := by
      rcases h1 : (tileSiteEquiv hn hL).symm x₁ with ⟨α₁, y₁⟩
      rcases h2 : (tileSiteEquiv hn hL).symm x₂ with ⟨α₂, y₂⟩
      rw [h1, h2] at hα hcoords
      dsimp only at hα hcoords
      subst hα
      congr 1
      ext ρ
      by_cases hρ : ρ = μ₁
      · subst hρ
        have hnc₁ : ¬ ((y₁ ρ : ℕ) + 1 < tileSide L n α₁ ρ) := by
          have hc := hc₁; unfold isCrossTileLink at hc; dsimp only at hc; rwa [h1] at hc
        have hnc₂ : ¬ ((y₂ ρ : ℕ) + 1 < tileSide L n α₁ ρ) := by
          have hc := hc₂; unfold isCrossTileLink at hc; dsimp only at hc; rwa [h2] at hc
        have hy₁_lt : (y₁ ρ : ℕ) < tileSide L n α₁ ρ := (y₁ ρ).2
        have hy₂_lt : (y₂ ρ : ℕ) < tileSide L n α₁ ρ := (y₂ ρ).2
        omega
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hρ
        exact hcoords i
    have hx_eq : x₁ = x₂ := (tileSiteEquiv hn hL).symm.injective hp_eq
    subst hx_eq
    rfl
  have hcard := Fintype.card_le_of_injective f hf_inj
  have hrhs : Fintype.card (TileIdx L n × Fin 4 × (Fin 3 → Fin (2 * n))) =
      32 * n ^ 3 * Fintype.card (TileIdx L n) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    ring
  omega

/-- Predicate characterizing 4D torus plaquettes `(x, μ, ν)` (`μ < ν`) that cross out of their base
tile in direction `μ` or direction `ν`. -/
def isCrossPlaquette {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) (p : Plaquette4D L) : Prop :=
  let q := (tileSiteEquiv hn hL).symm p.1.1
  ¬ ((q.2 p.1.2.1 : ℕ) + 1 < tileSide L n q.1 p.1.2.1 ∧
     (q.2 p.1.2.2 : ℕ) + 1 < tileSide L n q.1 p.1.2.2)

instance instDecidableIsCrossPlaquette {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) (p : Plaquette4D L) :
    Decidable (isCrossPlaquette hn hL p) := by
  unfold isCrossPlaquette; infer_instance

/-- Type of cross-tile plaquettes on `Plaquette4D L`. -/
abbrev CrossPlaquette {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :=
  { p : Plaquette4D L // isCrossPlaquette hn hL p }

/-- Counting bound on cross-tile plaquettes: at most `256 * n³ * card(TileIdx L n)`. -/
theorem card_crossPlaquette_le {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    Fintype.card (CrossPlaquette hn hL) ≤ 256 * n ^ 3 * Fintype.card (TileIdx L n) := by
  let g : CrossPlaquette hn hL → CrossTileLink hn hL × Bool × Fin 4 :=
    fun p =>
      if hμ : isCrossTileLink hn hL (p.1.1.1, p.1.1.2.1) then
        (⟨(p.1.1.1, p.1.1.2.1), hμ⟩, false, p.1.1.2.2)
      else
        have hν : isCrossTileLink hn hL (p.1.1.1, p.1.1.2.2) := by
          have hcp := p.2
          unfold isCrossPlaquette at hcp
          unfold isCrossTileLink at hμ ⊢
          dsimp only at hcp hμ ⊢
          tauto
        (⟨(p.1.1.1, p.1.1.2.2), hν⟩, true, p.1.1.2.1)
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ heq
    dsimp only [g] at heq
    by_cases h1 : isCrossTileLink hn hL (p₁.1.1.1, p₁.1.1.2.1) <;>
      by_cases h2 : isCrossTileLink hn hL (p₂.1.1.1, p₂.1.1.2.1)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have he : (p₁.1.1.1, p₁.1.1.2.1) = (p₂.1.1.1, p₂.1.1.2.1) :=
        congrArg (fun z => z.1.1) heq
      have hν : p₁.1.1.2.2 = p₂.1.1.2.2 := congrArg (fun z => z.2.2) heq
      apply Subtype.ext; apply Subtype.ext
      rcases p₁ with ⟨⟨⟨x₁, μ₁, ν₁⟩, _⟩, _⟩
      rcases p₂ with ⟨⟨⟨x₂, μ₂, ν₂⟩, _⟩, _⟩
      dsimp only at he hν ⊢
      cases he; subst hν; rfl
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hb : false = true := congrArg (fun z => z.2.1) heq
      cases hb
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hb : true = false := congrArg (fun z => z.2.1) heq
      cases hb
    · simp only [h1, h2, ↓reduceDIte] at heq
      have he : (p₁.1.1.1, p₁.1.1.2.2) = (p₂.1.1.1, p₂.1.1.2.2) :=
        congrArg (fun z => z.1.1) heq
      have hμ : p₁.1.1.2.1 = p₂.1.1.2.1 := congrArg (fun z => z.2.2) heq
      apply Subtype.ext; apply Subtype.ext
      rcases p₁ with ⟨⟨⟨x₁, μ₁, ν₁⟩, _⟩, _⟩
      rcases p₂ with ⟨⟨⟨x₂, μ₂, ν₂⟩, _⟩, _⟩
      dsimp only at he hμ ⊢
      cases he; subst hμ; rfl
  have hcard := Fintype.card_le_of_injective g hg_inj
  have hlink := card_crossTileLink_le hn hL
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  calc
    Fintype.card (CrossPlaquette hn hL)
        ≤ Fintype.card (CrossTileLink hn hL) * (2 * 4) := hcard
    _ ≤ (32 * n ^ 3 * Fintype.card (TileIdx L n)) * (2 * 4) :=
        Nat.mul_le_mul_right (2 * 4) hlink
    _ = 256 * n ^ 3 * Fintype.card (TileIdx L n) := by ring

/-- Equivalence between tile-interior plaquettes `Σ α, BoxPlaquette (tileSide L n α)` and non-cross
torus plaquettes `{p : Plaquette4D L // ¬ isCrossPlaquette hn hL p}`. -/
def inTilePlaquetteEquiv {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    (Σ α : TileIdx L n, BoxPlaquette (tileSide L n α)) ≃
      { p : Plaquette4D L // ¬ isCrossPlaquette hn hL p } where
  toFun p :=
    ⟨⟨(tileSiteEquiv hn hL ⟨p.1, p.2.1.1⟩, p.2.1.2), p.2.2.1⟩, by
      unfold isCrossPlaquette
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact not_not.mpr ⟨p.2.2.2.1, p.2.2.2.2⟩⟩
  invFun p :=
    let q := (tileSiteEquiv hn hL).symm p.1.1.1
    have hq : (q.2 p.1.1.2.1 : ℕ) + 1 < tileSide L n q.1 p.1.1.2.1 ∧
              (q.2 p.1.1.2.2 : ℕ) + 1 < tileSide L n q.1 p.1.1.2.2 := by
      have hnc := p.2
      unfold isCrossPlaquette at hnc
      exact not_not.mp hnc
    ⟨q.1, ⟨(q.2, p.1.1.2), ⟨p.1.2, hq.1, hq.2⟩⟩⟩
  left_inv := by
    rintro ⟨α, ⟨⟨y, μ, ν⟩, ⟨hμν, hyμ, hyν⟩⟩⟩
    dsimp only
    generalize_proofs hq
    have hsym : (tileSiteEquiv hn hL).symm (tileSiteEquiv hn hL ⟨α, y⟩) = ⟨α, y⟩ :=
      Equiv.symm_apply_apply _ _
    revert hq
    rw [hsym]
    intro _
    rfl
  right_inv := by
    rintro ⟨⟨⟨x, μ, ν⟩, hμν⟩, _hp⟩
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]

@[simp]
theorem inTilePlaquetteEquiv_coe {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (α : TileIdx L n) (p : BoxPlaquette (tileSide L n α)) :
    (inTilePlaquetteEquiv hn hL ⟨α, p⟩).1 =
      ⟨(tileSiteEquiv hn hL ⟨α, p.1.1⟩, p.1.2), p.2.1⟩ :=
  rfl

theorem plaquetteHolonomy_inTilePlaquetteEquiv {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (U : GaugeConfig N L) (α : TileIdx L n) (p : BoxPlaquette (tileSide L n α)) :
    plaquetteHolonomy U (inTilePlaquetteEquiv hn hL ⟨α, p⟩).1 =
      boxPlaquetteHolonomy (tileSide L n α)
        (fun e : BoxLink (tileSide L n α) => U (inTileLinkEquiv hn hL ⟨α, e⟩).1) p := by
  rcases p with ⟨⟨y, μ, ν⟩, ⟨hμν, hyμ, hyν⟩⟩
  rw [inTilePlaquetteEquiv_coe]
  unfold plaquetteHolonomy boxPlaquetteHolonomy boxPlaquetteLink1 boxPlaquetteLink2
    boxPlaquetteLink3 boxPlaquetteLink4
  simp only [inTileLinkEquiv_coe]
  rw [embedTileSite_boxShift hn hL α y μ hyμ,
    embedTileSite_boxShift hn hL α y ν hyν]

/-! ## Section 2: Coordinate-Ordered Spanning-Forest Gauge Fixing and Cross-Tile Action Bounds -/

/-- Sum of local natural-number coordinates `(y 0 : ℕ) + (y 1 : ℕ) + (y 2 : ℕ) + (y 3 : ℕ)` on
`BoxSite m`, strictly increasing along every local box link. -/
def boxCoordSum {m : Fin 4 → ℕ} (y : BoxSite m) : ℕ :=
  (y 0 : ℕ) + (y 1 : ℕ) + (y 2 : ℕ) + (y 3 : ℕ)

theorem boxCoordSum_boxShift {m : Fin 4 → ℕ} (x : BoxSite m) (μ : Fin 4)
    (hx : (x μ : ℕ) + 1 < m μ) :
    boxCoordSum (boxShift x μ hx) = boxCoordSum x + 1 := by
  unfold boxCoordSum
  fin_cases μ
  · simp [boxShift_apply_eq, boxShift_apply_ne]; omega
  · simp [boxShift_apply_eq, boxShift_apply_ne]; omega
  · simp [boxShift_apply_eq, boxShift_apply_ne]; omega
  · simp [boxShift_apply_eq, boxShift_apply_ne]; omega

/-- Predicate selecting torus links that belong to the coordinate-ordered spanning tree of their
enclosing mesoscopic tile. -/
def isTileForestLink {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) (e : Link4D L) : Prop :=
  ∃ hc : ¬ isCrossTileLink hn hL e, isBoxTreeLink ((inTileLinkEquiv hn hL).symm ⟨e, hc⟩).2

instance instDecidableIsTileForestLink {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) (e : Link4D L) :
    Decidable (isTileForestLink hn hL e) := by
  unfold isTileForestLink
  by_cases hc : isCrossTileLink hn hL e
  · exact isFalse fun ⟨hnc, _⟩ => hnc hc
  · by_cases ht : isBoxTreeLink ((inTileLinkEquiv hn hL).symm ⟨e, hc⟩).2
    · exact isTrue ⟨hc, ht⟩
    · exact isFalse fun ⟨_, ht'⟩ => ht ht'

/-- Disjoint union of all tiles' coordinate-ordered spanning trees on `Link4D L`. -/
def tileSpanningForest {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) : Finset (Link4D L) :=
  Finset.univ.filter (isTileForestLink hn hL)

/-- Local intra-tile coordinate rank on `Site4D L` certifying `IsRankedForest` for
`tileSpanningForest`. -/
def tileSiteRank {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) (x : Site4D L) : ℕ :=
  boxCoordSum ((tileSiteEquiv hn hL).symm x).2

private theorem tileSiteRank_tileSiteEquiv {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (α : TileIdx L n) (y : BoxSite (tileSide L n α)) :
    tileSiteRank hn hL (tileSiteEquiv hn hL ⟨α, y⟩) = boxCoordSum y := by
  unfold tileSiteRank
  rw [(tileSiteEquiv hn hL).symm_apply_apply ⟨α, y⟩]

private theorem eq_inTileLinkEquiv_of_mem_tileSpanningForest
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    {e : Link4D L} (he : e ∈ tileSpanningForest hn hL) :
    ∃ (α : TileIdx L n) (e_t : BoxTreeLink (tileSide L n α)),
      e = (inTileLinkEquiv hn hL ⟨α, e_t.1⟩).1 := by
  obtain ⟨hc, ht⟩ := (Finset.mem_filter.mp he).2
  let q := (inTileLinkEquiv hn hL).symm ⟨e, hc⟩
  refine ⟨q.1, ⟨q.2, ht⟩, ?_⟩
  have happ : inTileLinkEquiv hn hL ⟨q.1, q.2⟩ = ⟨e, hc⟩ :=
    (inTileLinkEquiv hn hL).apply_symm_apply ⟨e, hc⟩
  exact (congrArg Subtype.val happ).symm

/-- `tileSpanningForest` satisfies the Core `IsRankedForest` gauge-fixing axioms. -/
theorem isRankedForest_tileSpanningForest {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    IsRankedForest (tileSpanningForest hn hL) (tileSiteRank hn hL) where
  rank_lt e he := by
    obtain ⟨α, e_t, rfl⟩ := eq_inTileLinkEquiv_of_mem_tileSpanningForest hn hL he
    rw [inTileLinkEquiv_coe, embedTileSite_boxShift hn hL α e_t.1.1.1 e_t.1.1.2 e_t.1.2,
      tileSiteRank_tileSiteEquiv, tileSiteRank_tileSiteEquiv, boxCoordSum_boxShift]
    omega
  target_inj e₁ he₁ e₂ he₂ hsh := by
    obtain ⟨α₁, e₁_t, rfl⟩ := eq_inTileLinkEquiv_of_mem_tileSpanningForest hn hL he₁
    obtain ⟨α₂, e₂_t, rfl⟩ := eq_inTileLinkEquiv_of_mem_tileSpanningForest hn hL he₂
    rw [inTileLinkEquiv_coe, inTileLinkEquiv_coe,
      embedTileSite_boxShift hn hL α₁ e₁_t.1.1.1 e₁_t.1.1.2 e₁_t.1.2,
      embedTileSite_boxShift hn hL α₂ e₂_t.1.1.1 e₂_t.1.1.2 e₂_t.1.2] at hsh
    have hpair := (tileSiteEquiv hn hL).injective hsh
    have hα : α₁ = α₂ := congrArg Sigma.fst hpair
    subst hα
    have hbox : boxShift e₁_t.1.1.1 e₁_t.1.1.2 e₁_t.1.2 =
        boxShift e₂_t.1.1.1 e₂_t.1.1.2 e₂_t.1.2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
    have het : e₁_t = e₂_t :=
      (boxTreeEndpointEquiv (tileSide_pos hn hL α₁)).injective (Subtype.ext hbox)
    rw [het]

/-- Tree-link configuration tuple across all tiles `α : TileIdx L n`. -/
abbrev TileTreeCfg (N : ℕ) (L : Fin 4 → ℕ) (n : ℕ) :=
  ∀ α : TileIdx L n, BoxTreeLink (tileSide L n α) → SUN N

/-- Non-tree tile-interior link configuration tuple across all tiles `α : TileIdx L n`. -/
abbrev TileNonTreeCfg (N : ℕ) (L : Fin 4 → ℕ) (n : ℕ) :=
  ∀ α : TileIdx L n, BoxNonTreeLink (tileSide L n α) → SUN N

/-- Cross-tile link configuration space. -/
abbrev CrossCfg (N : ℕ) {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :=
  CrossTileLink hn hL → SUN N

/-- Product Haar probability measure on `TileNonTreeCfg N L n`. -/
noncomputable def tileNonTreeHaar (N : ℕ) (L : Fin 4 → ℕ) (n : ℕ) :
    Measure (TileNonTreeCfg N L n) :=
  Measure.pi fun α => boxTileHaar N (tileSide L n α)

/-- Product Haar probability measure on `CrossCfg N hn hL`. -/
noncomputable def crossTileHaar (N : ℕ) {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    Measure (CrossCfg N hn hL) :=
  Measure.pi fun _ : CrossTileLink hn hL => sunHaar N

instance instIsProbabilityMeasureTileNonTreeHaar (N : ℕ) (L : Fin 4 → ℕ) (n : ℕ) :
    IsProbabilityMeasure (tileNonTreeHaar N L n) := by
  unfold tileNonTreeHaar boxTileHaar; infer_instance

instance instIsProbabilityMeasureCrossTileHaar (N : ℕ) {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    IsProbabilityMeasure (crossTileHaar N hn hL) := by
  unfold crossTileHaar; infer_instance

/-- Reassembles a 4D torus gauge configuration `GaugeConfig N L` from tile tree links `W`,
tile non-tree links `V`, and cross-tile links `V_cross`. -/
def assembleConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (W : TileTreeCfg N L n) (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL)
    (e : Link4D L) : SUN N :=
  if hc : isCrossTileLink hn hL e then
    V_cross ⟨e, hc⟩
  else
    let q := (inTileLinkEquiv hn hL).symm ⟨e, hc⟩
    if ht : isBoxTreeLink q.2 then
      W q.1 ⟨q.2, ht⟩
    else
      V q.1 ⟨q.2, ht⟩

theorem continuous_assembleConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    Continuous (fun p : TileTreeCfg N L n × TileNonTreeCfg N L n × CrossCfg N hn hL =>
      assembleConfig hn hL p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun e => ?_
  unfold assembleConfig
  by_cases hc : isCrossTileLink hn hL e
  · simp only [hc, ↓reduceDIte]
    exact (continuous_apply (⟨e, hc⟩ : CrossTileLink hn hL)).comp
      (continuous_snd.comp continuous_snd)
  · simp only [hc, ↓reduceDIte]
    let q := (inTileLinkEquiv hn hL).symm ⟨e, hc⟩
    by_cases ht : isBoxTreeLink q.2
    · simp only [q, ht, ↓reduceDIte]
      exact (continuous_apply (⟨q.2, ht⟩ : BoxTreeLink (tileSide L n q.1))).comp
        ((continuous_apply q.1).comp continuous_fst)
    · simp only [q, ht, ↓reduceDIte]
      exact (continuous_apply (⟨q.2, ht⟩ : BoxNonTreeLink (tileSide L n q.1))).comp
        ((continuous_apply q.1).comp (continuous_fst.comp continuous_snd))

@[simp]
theorem assembleConfig_cross {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (W : TileTreeCfg N L n) (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL)
    (e_c : CrossTileLink hn hL) :
    assembleConfig hn hL W V V_cross e_c.1 = V_cross e_c := by
  unfold assembleConfig
  simp only [e_c.2, ↓reduceDIte]

@[simp]
theorem assembleConfig_inTile_tree {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (W : TileTreeCfg N L n) (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL)
    (α : TileIdx L n) (e_t : BoxTreeLink (tileSide L n α)) :
    assembleConfig hn hL W V V_cross (inTileLinkEquiv hn hL ⟨α, e_t.1⟩).1 = W α e_t := by
  unfold assembleConfig
  have hnc : ¬ isCrossTileLink hn hL (inTileLinkEquiv hn hL ⟨α, e_t.1⟩).1 :=
    (inTileLinkEquiv hn hL ⟨α, e_t.1⟩).2
  simp only [hnc, ↓reduceDIte]
  have hsym : (inTileLinkEquiv hn hL).symm ⟨(inTileLinkEquiv hn hL ⟨α, e_t.1⟩).1, hnc⟩ =
      ⟨α, e_t.1⟩ := (inTileLinkEquiv hn hL).left_inv ⟨α, e_t.1⟩
  generalize_proofs _
  rw [hsym]
  simp only [e_t.2, ↓reduceDIte]

@[simp]
theorem assembleConfig_inTile_nonTree {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (W : TileTreeCfg N L n) (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL)
    (α : TileIdx L n) (e_nt : BoxNonTreeLink (tileSide L n α)) :
    assembleConfig hn hL W V V_cross (inTileLinkEquiv hn hL ⟨α, e_nt.1⟩).1 = V α e_nt := by
  unfold assembleConfig
  have hnc : ¬ isCrossTileLink hn hL (inTileLinkEquiv hn hL ⟨α, e_nt.1⟩).1 :=
    (inTileLinkEquiv hn hL ⟨α, e_nt.1⟩).2
  simp only [hnc, ↓reduceDIte]
  have hsym : (inTileLinkEquiv hn hL).symm ⟨(inTileLinkEquiv hn hL ⟨α, e_nt.1⟩).1, hnc⟩ =
      ⟨α, e_nt.1⟩ := (inTileLinkEquiv hn hL).left_inv ⟨α, e_nt.1⟩
  generalize_proofs _
  rw [hsym]
  simp only [e_nt.2, ↓reduceDIte]

theorem assembleConfig_one_inTile {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL)
    (α : TileIdx L n) (e : BoxLink (tileSide L n α)) :
    assembleConfig hn hL 1 V V_cross (inTileLinkEquiv hn hL ⟨α, e⟩).1 =
      extendTreeOne (tileSide L n α) (V α) e := by
  by_cases ht : isBoxTreeLink e
  · have he : e = (⟨e, ht⟩ : BoxTreeLink (tileSide L n α)).1 := rfl
    rw [he, assembleConfig_inTile_tree, extendTreeOne_tree (tileSide L n α) (V α) ht]
    rfl
  · let e_nt : BoxNonTreeLink (tileSide L n α) := ⟨e, ht⟩
    have he : e = e_nt.1 := rfl
    rw [he, assembleConfig_inTile_nonTree, extendTreeOne_nonTree (tileSide L n α) (V α) e_nt]

private def assembleTileChordCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (q : TileNonTreeCfg N L n × CrossCfg N hn hL) :
    ChordLinkSub (tileSpanningForest hn hL) → SUN N :=
  fun ec => assembleConfig hn hL 1 q.1 q.2 ec.1

private theorem continuous_assembleTileChordCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    Continuous (assembleTileChordCfg (N := N) hn hL) :=
  continuous_pi fun ec =>
    ((continuous_apply ec.1).comp (continuous_assembleConfig hn hL)).comp
      (continuous_const.prodMk continuous_id)

private theorem forestChordEmbed_assembleTileChordCfg {N : ℕ} {L : Fin 4 → ℕ}
    [∀ ν, NeZero (L ν)] {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (q : TileNonTreeCfg N L n × CrossCfg N hn hL) :
    forestChordEmbed (tileSpanningForest hn hL) (assembleTileChordCfg hn hL q) =
      assembleConfig hn hL 1 q.1 q.2 := by
  funext e
  by_cases hmem : e ∈ tileSpanningForest hn hL
  · rw [forestChordEmbed_mem _ _ hmem]
    obtain ⟨α, e_t, rfl⟩ := eq_inTileLinkEquiv_of_mem_tileSpanningForest hn hL hmem
    rw [assembleConfig_inTile_tree]
    rfl
  · rw [forestChordEmbed_notMem _ _ hmem]
    rfl

private def tileNonTreeChordEquiv {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    (Σ α : TileIdx L n, BoxNonTreeLink (tileSide L n α)) ≃
      { ec : ChordLinkSub (tileSpanningForest hn hL) // ¬ isCrossTileLink hn hL ec.1 } where
  toFun p :=
    ⟨⟨(inTileLinkEquiv hn hL ⟨p.1, p.2.1⟩).1, by
      simp only [InForest, tileSpanningForest, Finset.mem_filter, Finset.mem_univ, true_and,
        isTileForestLink]
      rintro ⟨hc, ht⟩
      have hsym : (inTileLinkEquiv hn hL).symm ⟨(inTileLinkEquiv hn hL ⟨p.1, p.2.1⟩).1, hc⟩ =
          ⟨p.1, p.2.1⟩ := (inTileLinkEquiv hn hL).left_inv ⟨p.1, p.2.1⟩
      rw [hsym] at ht
      exact p.2.2 ht⟩, (inTileLinkEquiv hn hL ⟨p.1, p.2.1⟩).2⟩
  invFun ec :=
    let q := (inTileLinkEquiv hn hL).symm ⟨ec.1.1, ec.2⟩
    ⟨q.1, ⟨q.2, fun ht => ec.1.2 (by
      simp only [InForest, tileSpanningForest, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ec.2, ht⟩)⟩⟩
  left_inv := by
    rintro ⟨α, ⟨e_box, hnt⟩⟩
    dsimp only
    generalize_proofs hc hnt'
    have hsym : (inTileLinkEquiv hn hL).symm ⟨(inTileLinkEquiv hn hL ⟨α, e_box⟩).1, hc⟩ =
        ⟨α, e_box⟩ := (inTileLinkEquiv hn hL).left_inv ⟨α, e_box⟩
    revert hnt'
    rw [hsym]
    intro _
    rfl
  right_inv := by
    rintro ⟨⟨e, hnot⟩, hnc⟩
    ext1; ext1
    dsimp only
    exact congrArg Subtype.val ((inTileLinkEquiv hn hL).apply_symm_apply ⟨e, hnc⟩)

private def crossTileChordEquiv {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    CrossTileLink hn hL ≃
      { ec : ChordLinkSub (tileSpanningForest hn hL) // isCrossTileLink hn hL ec.1 } where
  toFun e_c :=
    ⟨⟨e_c.1, by
      simp only [InForest, tileSpanningForest, Finset.mem_filter, Finset.mem_univ, true_and,
        isTileForestLink]
      rintro ⟨hnc, _⟩
      exact hnc e_c.2⟩, e_c.2⟩
  invFun ec := ⟨ec.1.1, ec.2⟩
  left_inv e_c := by ext1; rfl
  right_inv ec := by ext1; ext1; rfl

private theorem measurePreserving_assembleTileChordCfg {N : ℕ} {L : Fin 4 → ℕ}
    [∀ ν, NeZero (L ν)] {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    MeasurePreserving (assembleTileChordCfg (N := N) hn hL)
      ((tileNonTreeHaar N L n).prod (crossTileHaar N hn hL))
      (chordHaar N (tileSpanningForest hn hL)) := by
  have hmeas := (continuous_assembleTileChordCfg (N := N) hn hL).measurable
  refine ⟨hmeas, ?_⟩
  unfold chordHaar
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let S_NT : Set (TileNonTreeCfg N L n) :=
    Set.univ.pi fun α => Set.univ.pi fun e_nt : BoxNonTreeLink (tileSide L n α) =>
      s ((tileNonTreeChordEquiv hn hL ⟨α, e_nt⟩).1)
  let S_C : Set (CrossCfg N hn hL) :=
    Set.univ.pi fun e_c : CrossTileLink hn hL =>
      s ((crossTileChordEquiv hn hL e_c).1)
  have hpre : assembleTileChordCfg (N := N) hn hL ⁻¹' (Set.univ.pi s) = S_NT ×ˢ S_C := by
    ext ⟨V, V_cross⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, S_NT, S_C]
    constructor
    · intro h
      refine ⟨fun α e_nt => ?_, fun e_c => ?_⟩
      · simpa only [assembleTileChordCfg, tileNonTreeChordEquiv, Equiv.coe_fn_mk,
          assembleConfig_inTile_nonTree] using h (tileNonTreeChordEquiv hn hL ⟨α, e_nt⟩).1
      · simpa only [assembleTileChordCfg, crossTileChordEquiv, Equiv.coe_fn_mk,
          assembleConfig_cross] using h (crossTileChordEquiv hn hL e_c).1
    · rintro ⟨hNT, hC⟩ ec
      by_cases hc : isCrossTileLink hn hL ec.1
      · let ec_c : { ec : ChordLinkSub (tileSpanningForest hn hL) //
            isCrossTileLink hn hL ec.1 } := ⟨ec, hc⟩
        have heq : ec = (crossTileChordEquiv hn hL ((crossTileChordEquiv hn hL).symm ec_c)).1 :=
          congrArg Subtype.val ((crossTileChordEquiv hn hL).apply_symm_apply ec_c).symm
        rw [heq]
        simpa only [assembleTileChordCfg, crossTileChordEquiv, Equiv.coe_fn_mk,
          assembleConfig_cross] using hC ((crossTileChordEquiv hn hL).symm ec_c)
      · let ec_nt : { ec : ChordLinkSub (tileSpanningForest hn hL) //
            ¬ isCrossTileLink hn hL ec.1 } := ⟨ec, hc⟩
        have heq : ec = (tileNonTreeChordEquiv hn hL
            ((tileNonTreeChordEquiv hn hL).symm ec_nt)).1 :=
          congrArg Subtype.val ((tileNonTreeChordEquiv hn hL).apply_symm_apply ec_nt).symm
        rw [heq]
        rcases hsym : (tileNonTreeChordEquiv hn hL).symm ec_nt with ⟨α, e_nt⟩
        simpa only [assembleTileChordCfg, tileNonTreeChordEquiv, Equiv.coe_fn_mk,
          assembleConfig_inTile_nonTree] using hNT α e_nt
  rw [hpre, Measure.prod_prod]
  unfold tileNonTreeHaar boxTileHaar crossTileHaar
  dsimp only [S_NT, S_C]
  rw [Measure.pi_pi, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  have hsigma : (∏ α : TileIdx L n, ∏ e_nt : BoxNonTreeLink (tileSide L n α),
      sunHaar N (s (tileNonTreeChordEquiv hn hL ⟨α, e_nt⟩).1)) =
      ∏ q : { ec : ChordLinkSub (tileSpanningForest hn hL) // ¬ isCrossTileLink hn hL ec.1 },
        sunHaar N (s q.1) := by
    rw [← Fintype.prod_sigma (f := fun p : Σ α : TileIdx L n, BoxNonTreeLink (tileSide L n α) =>
      sunHaar N (s (tileNonTreeChordEquiv hn hL p).1))]
    exact Fintype.prod_equiv (tileNonTreeChordEquiv hn hL) _ _ fun _ => rfl
  have hcross : (∏ e_c : CrossTileLink hn hL,
      sunHaar N (s (crossTileChordEquiv hn hL e_c).1)) =
      ∏ q : { ec : ChordLinkSub (tileSpanningForest hn hL) // isCrossTileLink hn hL ec.1 },
        sunHaar N (s q.1) :=
    Fintype.prod_equiv (crossTileChordEquiv hn hL) _ _ fun _ => rfl
  rw [hsigma, hcross, mul_comm]
  exact Fintype.prod_subtype_mul_prod_subtype
    (p := fun ec : ChordLinkSub (tileSpanningForest hn hL) => isCrossTileLink hn hL ec.1)
    (f := fun ec => sunHaar N (s ec))

/-- **Spanning-Forest Gauge-Fixing Integral Reduction**:
Derived directly from `TruthMines.Core.MeasureTheory.GaugeTheory.integral_configHaar_eq_chordHaar`
applied to `isRankedForest_tileSpanningForest hn hL`. -/
theorem integral_configHaar_of_gaugeInvariant {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    {Φ : GaugeConfig N L → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_inv : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), Φ (gaugeTransform g U) = Φ U) :
    (∫ U, Φ U ∂(configHaar N L)) =
      ∫ V, (∫ V_cross, Φ (assembleConfig hn hL 1 V V_cross) ∂(crossTileHaar N hn hL))
        ∂(tileNonTreeHaar N L n) := by
  have hΦ_int : Integrable Φ (configHaar N L) :=
    hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_configHaar_eq_chordHaar (isRankedForest_tileSpanningForest hn hL) hΦ_int hΦ_inv]
  have hmp := measurePreserving_assembleTileChordCfg (N := N) hn hL
  have hG_cont : Continuous (fun uC : ChordLinkSub (tileSpanningForest hn hL) → SUN N =>
      Φ (forestChordEmbed (tileSpanningForest hn hL) uC)) :=
    hΦ_cont.comp (continuous_forestChordEmbed _)
  rw [← hmp.map_eq,
    integral_map (continuous_assembleTileChordCfg hn hL).aemeasurable hG_cont.aestronglyMeasurable]
  simp_rw [forestChordEmbed_assembleTileChordCfg hn hL]
  have hprod_int : Integrable (fun q : TileNonTreeCfg N L n × CrossCfg N hn hL =>
      Φ (assembleConfig hn hL 1 q.1 q.2))
      ((tileNonTreeHaar N L n).prod (crossTileHaar N hn hL)) :=
    (hΦ_cont.comp ((continuous_assembleConfig hn hL).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact MeasureTheory.integral_prod _ hprod_int

/-- Cross-tile Wilson action sum over `CrossPlaquette hn hL` on the forest-gauged configuration
`assembleConfig hn hL 1 V V_cross`. -/
noncomputable def crossAction {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (β : ℝ) (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL) : ℝ :=
  β * ∑ p : CrossPlaquette hn hL,
    (1 - ((plaquetteHolonomy (assembleConfig hn hL 1 V V_cross) p.1).1.trace.re) / (N : ℝ))

theorem crossAction_nonneg {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL) :
    0 ≤ crossAction β hn hL V V_cross :=
  mul_nonneg hβ (Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN1 _ p.1)

theorem continuous_crossAction {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (β : ℝ) (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) :
    Continuous (fun q : TileNonTreeCfg N L n × CrossCfg N hn hL =>
      crossAction β hn hL q.1 q.2) := by
  unfold crossAction
  have hass : Continuous (fun q : TileNonTreeCfg N L n × CrossCfg N hn hL =>
      assembleConfig hn hL (1 : TileTreeCfg N L n) q.1 q.2) :=
    (continuous_assembleConfig hn hL).comp (continuous_const.prodMk continuous_id)
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun p _ => ?_)
  have htr : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p.1).1.trace.re) :=
    Complex.continuous_re.comp ((continuous_plaquetteHolonomy p.1).subtype_val.matrix_trace)
  exact continuous_const.sub ((htr.comp hass).div_const _)

/-- Exact decomposition of `wilsonAction` on `assembleConfig hn hL 1 V V_cross` into the sum of
single-tile actions `∑_α boxTileAction β (tileSide L n α) (V α)` plus `crossAction β hn hL V V_cross`. -/
theorem wilsonAction_assembleConfig_one {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} (β : ℝ) (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL) :
    wilsonAction β (assembleConfig hn hL 1 V V_cross) =
      (∑ α : TileIdx L n, boxTileAction β (tileSide L n α) (V α)) +
        crossAction β hn hL V V_cross := by
  let U := assembleConfig hn hL 1 V V_cross
  unfold wilsonAction crossAction
  have hsplit : (∑ p : Plaquette4D L,
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) =
      (∑ q : { p : Plaquette4D L // ¬ isCrossPlaquette hn hL p },
        (1 - ((plaquetteHolonomy U q.1).1.trace.re) / (N : ℝ))) +
      (∑ q : CrossPlaquette hn hL,
        (1 - ((plaquetteHolonomy U q.1).1.trace.re) / (N : ℝ))) := by
    rw [add_comm]
    exact (Fintype.sum_subtype_add_sum_subtype
      (p := fun p : Plaquette4D L => isCrossPlaquette hn hL p)
      (f := fun p => 1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))).symm
  rw [hsplit, mul_add, Finset.mul_sum]
  congr 1
  have heq_in : (∑ q : { p : Plaquette4D L // ¬ isCrossPlaquette hn hL p },
      β * (1 - ((plaquetteHolonomy U q.1).1.trace.re) / (N : ℝ))) =
      ∑ α : TileIdx L n, ∑ p : BoxPlaquette (tileSide L n α),
        β * (1 - ((plaquetteHolonomy U (inTilePlaquetteEquiv hn hL ⟨α, p⟩).1).1.trace.re) /
          (N : ℝ)) := by
    rw [← Fintype.sum_equiv (inTilePlaquetteEquiv hn hL)
      (fun r => β * (1 - ((plaquetteHolonomy U (inTilePlaquetteEquiv hn hL r).1).1.trace.re) /
        (N : ℝ)))
      (fun q => β * (1 - ((plaquetteHolonomy U q.1).1.trace.re) / (N : ℝ)))
      (fun _ => rfl)]
    exact Fintype.sum_sigma (f := fun r : Σ α, BoxPlaquette (tileSide L n α) =>
      β * (1 - ((plaquetteHolonomy U (inTilePlaquetteEquiv hn hL r).1).1.trace.re) / (N : ℝ)))
  rw [heq_in]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold boxTileAction boxPlaqDefect
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only [U]
  rw [plaquetteHolonomy_inTilePlaquetteEquiv hn hL _ α p]
  have hlink : (fun e : BoxLink (tileSide L n α) =>
      assembleConfig hn hL 1 V V_cross (inTileLinkEquiv hn hL ⟨α, e⟩).1) =
      extendTreeOne (tileSide L n α) (V α) := by
    funext e
    exact assembleConfig_one_inTile hn hL V V_cross α e
  rw [hlink]

private theorem isBoxSurfaceLink_of_coord_face {m : Fin 4 → ℕ} (e : BoxLink m) (σ : Fin 4)
    (hface : (e.1.1 σ : ℕ) = 0 ∨ (e.1.1 σ : ℕ) + 1 = m σ) :
    isBoxSurfaceLink e := by
  unfold isBoxSurfaceLink
  fin_cases σ <;> rcases hface with h0 | hm_end <;> tauto

private theorem link_hsNormSq_le_of_surfBall {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} {β : ℝ} (hβ_pos : 0 < β) (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    {V : TileNonTreeCfg N L n}
    (hV_surf : ∀ α, V α ∈ boxSurfSet N (tileSide L n α) β)
    {V_cross : CrossCfg N hn hL}
    (hVc_ball : ∀ e_c : CrossTileLink hn hL,
      TruthMines.Core.LinearAlgebra.hsNormSq (((V_cross e_c : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / β)
    (e : Link4D L)
    (hface_site : ∃ σ : Fin 4,
      (((tileSiteEquiv hn hL).symm e.1).2 σ : ℕ) = 0 ∨
      (((tileSiteEquiv hn hL).symm e.1).2 σ : ℕ) + 1 =
        tileSide L n ((tileSiteEquiv hn hL).symm e.1).1 σ) :
    TruthMines.Core.LinearAlgebra.hsNormSq
      (((assembleConfig hn hL 1 V V_cross e : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        1 / β := by
  by_cases hc : isCrossTileLink hn hL e
  · have he : e = (⟨e, hc⟩ : CrossTileLink hn hL).1 := rfl
    rw [he, assembleConfig_cross]
    exact hVc_ball ⟨e, hc⟩
  · obtain ⟨⟨α, e_box⟩, hαe⟩ := (inTileLinkEquiv hn hL).surjective ⟨e, hc⟩
    have he_eq : e = (inTileLinkEquiv hn hL ⟨α, e_box⟩).1 :=
      (congrArg Subtype.val hαe).symm
    rw [he_eq, assembleConfig_one_inTile]
    by_cases ht : isBoxTreeLink e_box
    · rw [extendTreeOne_tree (tileSide L n α) (V α) ht]
      have h1 : (((1 : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) = 0 := sub_self 1
      rw [h1]
      have h0 : TruthMines.Core.LinearAlgebra.hsNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
        simp [TruthMines.Core.LinearAlgebra.hsNormSq]
      rw [h0]
      positivity
    · let e_nt : BoxNonTreeLink (tileSide L n α) := ⟨e_box, ht⟩
      have heb : e_box = e_nt.1 := rfl
      rw [heb, extendTreeOne_nonTree (tileSide L n α) (V α) e_nt]
      have hsym_site : (tileSiteEquiv hn hL).symm e.1 = ⟨α, e_box.1.1⟩ := by
        rw [he_eq, inTileLinkEquiv_coe, Equiv.symm_apply_apply]
      rcases hface_site with ⟨σ, hσ⟩
      rw [hsym_site] at hσ
      dsimp only at hσ
      have hsurf : isBoxSurfaceLink e_box := isBoxSurfaceLink_of_coord_face e_box σ hσ
      exact hV_surf α ⟨e_nt, hsurf⟩

/-- On the surface-and-cross small-ball event `(∏_α boxSurfSet N m_α β) × {∀ e_c, ‖V_cross e_c - 1‖_HS² ≤ 1 / β}`,
every cross-tile plaquette contributes at most `4` to `crossAction` (for `N ≥ 2`), so
`crossAction β hn hL V V_cross ≤ 1024 * n³ * card(TileIdx L n)`. -/
theorem crossAction_le_on_surfBall {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} {β : ℝ} (hβ_pos : 0 < β) (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    {V : TileNonTreeCfg N L n}
    (hV_surf : ∀ α, V α ∈ boxSurfSet N (tileSide L n α) β)
    {V_cross : CrossCfg N hn hL}
    (hVc_ball : ∀ e_c : CrossTileLink hn hL,
      TruthMines.Core.LinearAlgebra.hsNormSq (((V_cross e_c : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / β) :
    crossAction β hn hL V V_cross ≤
      1024 * (n : ℝ) ^ 3 * (Fintype.card (TileIdx L n) : ℝ) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let U := assembleConfig hn hL 1 V V_cross
  have hpt : ∀ p : CrossPlaquette hn hL,
      β * (1 - ((plaquetteHolonomy U p.1).1.trace.re) / (N : ℝ)) ≤ 4 := by
    intro p
    rcases p with ⟨⟨⟨x, μ, ν⟩, hμν⟩, hcp⟩
    rcases hsym : (tileSiteEquiv hn hL).symm x with ⟨α, y⟩
    have hx : x = tileSiteEquiv hn hL ⟨α, y⟩ := by
      rw [← hsym, Equiv.apply_symm_apply]
    have hend : (y μ : ℕ) + 1 = tileSide L n α μ ∨ (y ν : ℕ) + 1 = tileSide L n α ν := by
      unfold isCrossPlaquette at hcp
      dsimp only at hcp
      rw [hsym] at hcp
      dsimp only at hcp
      have hyμ_lt : (y μ : ℕ) < tileSide L n α μ := (y μ).2
      have hyν_lt : (y ν : ℕ) < tileSide L n α ν := (y ν).2
      omega
    have hface_x : ∃ σ : Fin 4,
        (((tileSiteEquiv hn hL).symm x).2 σ : ℕ) = 0 ∨
        (((tileSiteEquiv hn hL).symm x).2 σ : ℕ) + 1 =
          tileSide L n ((tileSiteEquiv hn hL).symm x).1 σ := by
      rw [hsym]
      rcases hend with hμ_end | hν_end
      · exact ⟨μ, Or.inr hμ_end⟩
      · exact ⟨ν, Or.inr hν_end⟩
    have hface_shift : ∀ (ρ τ : Fin 4), ρ ≠ τ →
        ((y ρ : ℕ) + 1 = tileSide L n α ρ ∨ (y τ : ℕ) + 1 = tileSide L n α τ) →
        ∃ σ : Fin 4,
          (((tileSiteEquiv hn hL).symm (shiftSite x ρ)).2 σ : ℕ) = 0 ∨
          (((tileSiteEquiv hn hL).symm (shiftSite x ρ)).2 σ : ℕ) + 1 =
            tileSide L n ((tileSiteEquiv hn hL).symm (shiftSite x ρ)).1 σ := by
      intro ρ τ hρτ h_or
      by_cases hyρ : (y ρ : ℕ) + 1 < tileSide L n α ρ
      · have hyτ_end : (y τ : ℕ) + 1 = tileSide L n α τ := by
          rcases h_or with h1 | h2
          · omega
          · exact h2
        rw [hx, embedTileSite_boxShift hn hL α y ρ hyρ, Equiv.symm_apply_apply]
        refine ⟨τ, Or.inr ?_⟩
        dsimp only
        rw [boxShift_apply_ne y hyρ hρτ.symm]
        exact hyτ_end
      · have hyρ_lt : (y ρ : ℕ) < tileSide L n α ρ := (y ρ).2
        have hyρ_end : (y ρ : ℕ) + 1 = tileSide L n α ρ := by omega
        refine ⟨ρ, Or.inl ?_⟩
        have h1d : (((tileSiteEquiv hn hL).symm (shiftSite x ρ)).2 ρ : ℕ) =
            (((tile1DEquiv hn (hL ρ)).symm (tile1DEquiv hn (hL ρ) ⟨α ρ, y ρ⟩ + 1)).2 : ℕ) := by
          have hs_apply : shiftSite x ρ ρ = tile1DEquiv hn (hL ρ) ⟨α ρ, y ρ⟩ + 1 := by
            rw [hx]; unfold shiftSite; rw [Function.update_self]; rfl
          change (((tile1DEquiv hn (hL ρ)).symm (shiftSite x ρ ρ)).2 : ℕ) = _
          rw [hs_apply]
        rw [h1d]
        exact tile1DEquiv_symm_add_one_at_end hn (hL ρ) (α ρ) (y ρ) hyρ_end
    have he1 := link_hsNormSq_le_of_surfBall hβ_pos hn hL hV_surf hVc_ball (x, μ) hface_x
    have he4 := link_hsNormSq_le_of_surfBall hβ_pos hn hL hV_surf hVc_ball (x, ν) hface_x
    have he2 := link_hsNormSq_le_of_surfBall hβ_pos hn hL hV_surf hVc_ball (shiftSite x μ, ν)
      (hface_shift μ ν (ne_of_lt hμν) hend)
    have he3 := link_hsNormSq_le_of_surfBall hβ_pos hn hL hV_surf hVc_ball (shiftSite x ν, μ)
      (hface_shift ν μ (ne_of_gt hμν) hend.symm)
    have h4 := TruthMines.Core.LinearAlgebra.hsNormSq_fourLink_holonomy_sub_one_le he1 he2 he3 he4
    have hhol_le : TruthMines.Core.LinearAlgebra.hsNormSq
        (((plaquetteHolonomy U ⟨(x, μ, ν), hμν⟩ : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        16 / β := by
      unfold plaquetteHolonomy
      dsimp only [U]
      simpa only [mul_one_div] using h4
    have hunit := TruthMines.Core.LinearAlgebra.unitary_hsNormSq_sub_one_eq_two_mul_defect
      (Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U ⟨(x, μ, ν), hμν⟩).2).1
    rw [hunit] at hhol_le
    have hdef_eq : β * (1 - ((plaquetteHolonomy U ⟨(x, μ, ν), hμν⟩).1.trace.re) / (N : ℝ)) =
        (β / (2 * (N : ℝ))) *
          (2 * ((N : ℝ) - (plaquetteHolonomy U ⟨(x, μ, ν), hμν⟩).1.trace.re)) := by
      field_simp [ne_of_gt hNr_pos]
    rw [hdef_eq]
    calc
      (β / (2 * (N : ℝ))) *
          (2 * ((N : ℝ) - (plaquetteHolonomy U ⟨(x, μ, ν), hμν⟩).1.trace.re))
          ≤ (β / (2 * (N : ℝ))) * (16 / β) :=
            mul_le_mul_of_nonneg_left hhol_le (by positivity)
      _ = 8 / (N : ℝ) := by field_simp [ne_of_gt hβ_pos, ne_of_gt hNr_pos]; ring
      _ ≤ 8 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2N
      _ = 4 := by norm_num
  unfold crossAction
  rw [Finset.mul_sum]
  have hcard_r : (Fintype.card (CrossPlaquette hn hL) : ℝ) ≤
      256 * (n : ℝ) ^ 3 * (Fintype.card (TileIdx L n) : ℝ) := by
    exact_mod_cast card_crossPlaquette_le hn hL
  calc
    (∑ p : CrossPlaquette hn hL,
        β * (1 - ((plaquetteHolonomy U p.1).1.trace.re) / (N : ℝ)))
        ≤ ∑ _p : CrossPlaquette hn hL, (4 : ℝ) :=
          Finset.sum_le_sum fun p _ => hpt p
    _ = 4 * (Fintype.card (CrossPlaquette hn hL) : ℝ) := by simp [mul_comm]
    _ ≤ 4 * (256 * (n : ℝ) ^ 3 * (Fintype.card (TileIdx L n) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_r (by norm_num)
    _ = 1024 * (n : ℝ) ^ 3 * (Fintype.card (TileIdx L n) : ℝ) := by ring

/-! ## Section 3: Cross-Tile Partition Ratio and Multi-Tile Relative-Entropy Subadditivity -/

/-- Coordinate-replacement map `(v, V) ↦ Function.update V i₀ v` preserves `(μ i₀).prod (Measure.pi μ)`
onto `Measure.pi μ` for any finite family of probability measures. -/
theorem measurePreserving_update_prod_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι) :
    MeasurePreserving (fun p : X i₀ × (∀ i, X i) => Function.update p.2 i₀ p.1)
      ((μ i₀).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hmeas : Measurable (fun p : X i₀ × (∀ i, X i) => Function.update p.2 i₀ p.1) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = i₀
    · subst hi
      have hfn : (fun p : X i × (∀ j, X j) => Function.update p.2 i p.1 i) = Prod.fst := by
        funext p; exact Function.update_self i p.1 p.2
      rw [hfn]; exact measurable_fst
    · have hfn : (fun p : X i₀ × (∀ j, X j) => Function.update p.2 i₀ p.1 i) =
          fun p => p.2 i := by
        funext p; exact Function.update_of_ne hi p.1 p.2
      rw [hfn]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ∀ i, Set (X i) := fun i => if h : i = i₀ then Set.univ else s i
  have hpre : (fun p : X i₀ × (∀ i, X i) => Function.update p.2 i₀ p.1) ⁻¹' (Set.univ.pi s) =
      s i₀ ×ˢ (Set.univ.pi t) := by
    ext ⟨x₀, V⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, t]
    constructor
    · intro h
      refine ⟨by simpa only [Function.update_self] using h i₀, fun i => ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp
      · simp only [hi, ↓reduceDIte]
        simpa only [Function.update_of_ne hi] using h i
    · rintro ⟨hx₀, hV⟩ i
      by_cases hi : i = i₀
      · subst hi; simpa only [Function.update_self] using hx₀
      · have hVi := hV i
        simp only [hi, ↓reduceDIte] at hVi
        simpa only [Function.update_of_ne hi] using hVi
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hsplit_t := (Finset.mul_prod_erase Finset.univ (fun i => μ i (t i)) (Finset.mem_univ i₀)).symm
  have hsplit_s := (Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ i₀)).symm
  rw [hsplit_t, hsplit_s]
  have ht0 : μ i₀ (t i₀) = 1 := by simp [t, measure_univ]
  have herase : (∏ i ∈ Finset.univ.erase i₀, μ i (t i)) =
      ∏ i ∈ Finset.univ.erase i₀, μ i (s i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [t, hne]
  rw [ht0, one_mul, herase]

/-- Factorization of the Bochner integral of a product of measurable coordinate functions
against `Measure.pi μ` for any finite family of probability measures. -/
theorem integral_finset_prod_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → ℝ)
    (hf_meas : ∀ i, Measurable (f i))
    (s : Finset ι) :
    (∫ V : (∀ i, X i), (∏ i ∈ s, f i (V i)) ∂(Measure.pi μ)) =
      ∏ i ∈ s, ∫ x, f i x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp [Measure.real, measure_univ]
  | @insert i₀ s hi₀ ih =>
      have hmp := measurePreserving_update_prod_pi μ i₀
      let G : (∀ i, X i) → ℝ := fun V => ∏ i ∈ insert i₀ s, f i (V i)
      have hG_meas : Measurable G :=
        Finset.measurable_prod (insert i₀ s) fun i _ => (hf_meas i).comp (measurable_pi_apply i)
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hG_meas.aestronglyMeasurable]
      have hrew : (fun p : X i₀ × (∀ i, X i) => G (Function.update p.2 i₀ p.1)) =
          fun p => f i₀ p.1 * (∏ i ∈ s, f i (p.2 i)) := by
        funext ⟨x₀, V⟩
        dsimp only [G]
        rw [Finset.prod_insert hi₀, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
        rw [Function.update_of_ne hne]
      rw [hrew,
        MeasureTheory.integral_prod_mul (f := f i₀)
          (g := fun V : (∀ i, X i) => ∏ i ∈ s, f i (V i)),
        ih, Finset.prod_insert hi₀]

/-- Factorization of the `ℝ≥0∞` Lebesgue integral of a product of measurable coordinate functions
against `Measure.pi μ` for any finite family of probability measures. -/
theorem lintegral_finset_prod_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → ℝ≥0∞)
    (hf_meas : ∀ i, Measurable (f i))
    (s : Finset ι) :
    (∫⁻ V : (∀ i, X i), (∏ i ∈ s, f i (V i)) ∂(Measure.pi μ)) =
      ∏ i ∈ s, ∫⁻ x, f i x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp [measure_univ]
  | @insert i₀ s hi₀ ih =>
      have hmp := measurePreserving_update_prod_pi μ i₀
      let G : (∀ i, X i) → ℝ≥0∞ := fun V => ∏ i ∈ insert i₀ s, f i (V i)
      have hG_meas : Measurable G :=
        Finset.measurable_prod (insert i₀ s) fun i _ => (hf_meas i).comp (measurable_pi_apply i)
      rw [← hmp.map_eq, lintegral_map hG_meas hmp.measurable]
      have hrew : (fun p : X i₀ × (∀ i, X i) => G (Function.update p.2 i₀ p.1)) =
          fun p => f i₀ p.1 * (∏ i ∈ s, f i (p.2 i)) := by
        funext ⟨x₀, V⟩
        dsimp only [G]
        rw [Finset.prod_insert hi₀, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
        rw [Function.update_of_ne hne]
      have hs_meas : Measurable (fun V : (∀ i, X i) => ∏ i ∈ s, f i (V i)) :=
        Finset.measurable_prod s fun i _ => (hf_meas i).comp (measurable_pi_apply i)
      rw [hrew, lintegral_prod_mul (hf_meas i₀).aemeasurable hs_meas.aemeasurable,
        ih, Finset.prod_insert hi₀]

/-- Independent product of single-tile Boltzmann probability measures across all `α : TileIdx L n`. -/
noncomputable def tileProdProbMeasure (N : ℕ) (L : Fin 4 → ℕ) (n : ℕ) (β : ℝ) :
    Measure (TileNonTreeCfg N L n) :=
  Measure.pi fun α => boxTileProbMeasure N (tileSide L n α) β

instance instIsProbabilityMeasureTileProdProbMeasure (N : ℕ) (L : Fin 4 → ℕ) (n : ℕ) (β : ℝ) :
    IsProbabilityMeasure (tileProdProbMeasure N L n β) := by
  unfold tileProdProbMeasure; infer_instance

private theorem ennreal_ofReal_finset_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
      rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀,
        ENNReal.ofReal_mul (hf i₀ (Finset.mem_insert_self i₀ s)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Exact `withDensity` representation of `tileProdProbMeasure N L n β` with respect to
`tileNonTreeHaar N L n`. -/
theorem tileProdProbMeasure_eq_withDensity (N : ℕ) (L : Fin 4 → ℕ) (n : ℕ) (β : ℝ) :
    tileProdProbMeasure N L n β =
      (tileNonTreeHaar N L n).withDensity (fun V =>
        ENNReal.ofReal ((∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) /
          (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β))) := by
  unfold tileProdProbMeasure tileNonTreeHaar
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let d : ∀ α : TileIdx L n, (BoxNonTreeLink (tileSide L n α) → SUN N) → ℝ≥0∞ :=
    fun α => (s α).indicator
      (fun v => ENNReal.ofReal (boxTileBoltzmannDensity N (tileSide L n α) β v))
  have hd_meas : ∀ α, Measurable (d α) := fun α => by
    dsimp only [d]
    unfold boxTileBoltzmannDensity
    exact ((ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_boxTileAction β (tileSide L n α)).neg).div_const
        _)).measurable).indicator (hs α)
  have hind_eq : (Set.univ.pi s).indicator (fun V : TileNonTreeCfg N L n =>
        ENNReal.ofReal ((∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) /
          (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β))) =
      fun V => ∏ α : TileIdx L n, d α (V α) := by
    funext V
    by_cases hV : V ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hV]
      have hmem : ∀ α, V α ∈ s α := fun α => hV α (Set.mem_univ α)
      have hprod_div :
          (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) /
            (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β) =
          ∏ α : TileIdx L n,
            (Real.exp (-boxTileAction β (tileSide L n α) (V α)) /
              boxTilePartFn N (tileSide L n α) β) := by
        simp [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [hprod_div]
      have hprod_enn :
          ENNReal.ofReal (∏ α : TileIdx L n,
            (Real.exp (-boxTileAction β (tileSide L n α) (V α)) /
              boxTilePartFn N (tileSide L n α) β)) =
          ∏ α : TileIdx L n,
            ENNReal.ofReal (Real.exp (-boxTileAction β (tileSide L n α) (V α)) /
              boxTilePartFn N (tileSide L n α) β) :=
        ennreal_ofReal_finset_prod Finset.univ _ (fun α _ =>
          div_nonneg (le_of_lt (Real.exp_pos _))
            (le_of_lt (boxTilePartFn_pos N (tileSide L n α) β)))
      rw [hprod_enn]
      refine Finset.prod_congr rfl fun α _ => ?_
      dsimp only [d, boxTileBoltzmannDensity]
      rw [Set.indicator_of_mem (hmem α)]
    · rw [Set.indicator_of_notMem hV]
      have hex : ∃ α : TileIdx L n, V α ∉ s α := by
        by_contra hall
        exact hV fun α _ => Classical.not_not.mp fun hna => hall ⟨α, hna⟩
      rcases hex with ⟨α₀, hα₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ α₀) ?_
      dsimp only [d]
      exact Set.indicator_of_notMem hα₀ _
  rw [hind_eq, lintegral_finset_prod_pi _ d hd_meas Finset.univ]
  refine Finset.prod_congr rfl fun α _ => ?_
  dsimp only [d, boxTileProbMeasure]
  rw [withDensity_apply _ (hs α), lintegral_indicator (hs α)]

theorem integral_tileProdProbMeasure (N : ℕ) (L : Fin 4 → ℕ) (n : ℕ) (β : ℝ)
    (G : TileNonTreeCfg N L n → ℝ) :
    (∫ V, G V ∂(tileProdProbMeasure N L n β)) =
      (∫ V, G V * (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α)))
        ∂(tileNonTreeHaar N L n)) /
        (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β) := by
  let Z_prod : ℝ := ∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β
  have hZ_pos : 0 < Z_prod :=
    Finset.prod_pos fun α _ => boxTilePartFn_pos N (tileSide L n α) β
  let w : TileNonTreeCfg N L n → ℝ :=
    fun V => (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) / Z_prod
  have hw_cont : Continuous w :=
    (continuous_finsetProd Finset.univ fun α _ =>
      Real.continuous_exp.comp
        ((continuous_boxTileAction β (tileSide L n α)).comp (continuous_apply α)).neg).div_const _
  have hw_nn : ∀ V, 0 ≤ w V := fun V =>
    div_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
  rw [tileProdProbMeasure_eq_withDensity]
  change (∫ V, G V ∂((tileNonTreeHaar N L n).withDensity (fun V => ENNReal.ofReal (w V)))) = _
  have hfm : AEMeasurable (fun V => ENNReal.ofReal (w V)) (tileNonTreeHaar N L n) :=
    (ENNReal.continuous_ofReal.comp hw_cont).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hfm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul]
  calc
    (∫ V, w V * G V ∂(tileNonTreeHaar N L n))
        = ∫ V, (G V * ∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) /
            Z_prod ∂(tileNonTreeHaar N L n) := by
          refine integral_congr_ae (Eventually.of_forall fun V => ?_)
          dsimp only [w]; ring
    _ = (∫ V, G V * (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α)))
          ∂(tileNonTreeHaar N L n)) / Z_prod :=
          integral_div Z_prod _

private theorem partitionFunction_forest_eq {N : ℕ} {L : Fin 4 → ℕ}
    [∀ ν, NeZero (L ν)] {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν) (β : ℝ) :
    partitionFunction N L β =
      ∫ V, (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) *
        (∫ V_cross, Real.exp (-crossAction β hn hL V V_cross) ∂(crossTileHaar N hn hL))
        ∂(tileNonTreeHaar N L n) := by
  unfold partitionFunction
  rw [integral_configHaar_of_gaugeInvariant hn hL (continuous_boltzmannWeight β)
    (fun g U => by unfold boltzmannWeight; rw [wilsonAction_gaugeTransform])]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  have hpt : ∀ V_cross : CrossCfg N hn hL,
      boltzmannWeight β (assembleConfig hn hL 1 V V_cross) =
        (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) *
          Real.exp (-crossAction β hn hL V V_cross) := by
    intro V_cross
    unfold boltzmannWeight
    rw [wilsonAction_assembleConfig_one β hn hL V V_cross, neg_add, Real.exp_add,
      ← Real.exp_sum, ← Finset.sum_neg_distrib]
  simp_rw [hpt]
  exact integral_const_mul _ _

private theorem crossTileBoltzmann_integral_le_one {N : ℕ} {L : Fin 4 → ℕ}
    [∀ ν, NeZero (L ν)] {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (V : TileNonTreeCfg N L n) :
    (∫ W, Real.exp (-crossAction β hn hL V W) ∂(crossTileHaar N hn hL)) ≤ 1 := by
  have hcont : Continuous (fun W => Real.exp (-crossAction β hn hL V W)) :=
    Real.continuous_exp.comp
      (((continuous_crossAction β hn hL).comp (continuous_const.prodMk continuous_id)).neg)
  calc
    _ ≤ ∫ _W, (1 : ℝ) ∂(crossTileHaar N hn hL) :=
      integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const 1) fun W =>
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossAction_nonneg hN hβ hn hL V W))
    _ = 1 := by simp [Measure.real, measure_univ]

/-- Removing the nonnegative boundary interaction gives a volume-uniform
upper bound by the product of full, forest-gauge Wilson tile partitions. -/
theorem partitionFunction_le_tileProduct {N : ℕ} {L : Fin 4 → ℕ}
    [∀ ν, NeZero (L ν)] {n : ℕ} (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunction N L β ≤ ∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β := by
  let f (α : TileIdx L n) (v : BoxNonTreeLink (tileSide L n α) → SUN N) :=
    Real.exp (-boxTileAction β (tileSide L n α) v)
  let F (V : TileNonTreeCfg N L n) := ∏ α : TileIdx L n, f α (V α)
  let G (V : TileNonTreeCfg N L n) :=
    ∫ W, Real.exp (-crossAction β hn hL V W) ∂(crossTileHaar N hn hL)
  have hf (α : TileIdx L n) : Continuous (f α) :=
    Real.continuous_exp.comp (continuous_boxTileAction β (tileSide L n α)).neg
  have hP : (∫ V, F V ∂(tileNonTreeHaar N L n)) =
      ∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β := by
    unfold F tileNonTreeHaar
    exact integral_finset_prod_pi _ f (fun α => (hf α).measurable) Finset.univ
  have hFi : Integrable F (tileNonTreeHaar N L n) :=
    (continuous_finsetProd Finset.univ fun α _ =>
      (hf α).comp (continuous_apply α)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF₀ (V : TileNonTreeCfg N L n) : 0 ≤ F V :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  rw [partitionFunction_forest_eq hn hL, ← hP]
  change (∫ V, F V * G V ∂(tileNonTreeHaar N L n)) ≤ _
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun V => mul_nonneg (hF₀ V) (integral_nonneg fun _ => (Real.exp_pos _).le))
    hFi (Eventually.of_forall fun V =>
      (mul_le_mul_of_nonneg_left (crossTileBoltzmann_integral_le_one hn hL hN hβ V) (hF₀ V)).trans_eq
        (mul_one _))

/-- **Torus-to-Product-Tile Partition Function Ratio Upper Bound**:
`(∏_α boxTilePartFn N (tileSide L n α) β) / partitionFunction N L β ≤
  Real.exp ((288 * D + 1030) * n³ * (log β) * card(TileIdx L n))`. -/
theorem torusPartRatio_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn4 : 4 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    {β : ℝ} (hβ_e : Real.exp 1 < β)
    (h_surf_one : Real.exp (-(((N ^ 2 - 1 : ℕ) : ℝ) * Real.log β)) ≤
      (sunHaar N).real {U : SUN N |
        TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / β})
    (h_tile_part : ∀ α : TileIdx L n,
      0 < boxTileSurfPartFn N (tileSide L n α) β ∧
      boxTilePartFn N (tileSide L n α) β ≤
        Real.exp ((256 * ((N ^ 2 - 1 : ℕ) : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) *
          boxTileSurfPartFn N (tileSide L n α) β) :
    let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
    let K_tiles : ℝ := (Fintype.card (TileIdx L n) : ℝ)
    (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β) / partitionFunction N L β ≤
      Real.exp ((288 * D + 1030) * (n : ℝ) ^ 3 * Real.log β * K_tiles) := by
  intro D K_tiles
  have hn1 : 1 ≤ n := by omega
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hlog_nn : 0 ≤ Real.log β := le_of_lt (lt_trans zero_lt_one hlog_gt1)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  have hZ_eq := partitionFunction_forest_eq (N := N) hn1 hL β
  -- Step 2: Lower bound inner cross-tile integral for V ∈ S_surf
  let S_surf : Set (TileNonTreeCfg N L n) :=
    Set.univ.pi fun α => boxSurfSet N (tileSide L n α) β
  have hSsurf_meas : MeasurableSet S_surf :=
    MeasurableSet.univ_pi fun α => measurableSet_boxSurfSet N (tileSide L n α) β
  let B_c : Set (CrossCfg N hn1 hL) :=
    {V_cross | ∀ e_c : CrossTileLink hn1 hL,
      TruthMines.Core.LinearAlgebra.hsNormSq (((V_cross e_c : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / β}
  have hBc_meas : MeasurableSet B_c := by
    have h1 : B_c = Set.univ.pi fun _ : CrossTileLink hn1 hL =>
        {U : SUN N |
          TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / β} := by
      ext V_cross; simp [B_c]
    rw [h1]
    refine MeasurableSet.univ_pi fun _ => ?_
    have hcont : Continuous (fun U : SUN N =>
        TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)) := by
      unfold TruthMines.Core.LinearAlgebra.hsNormSq
      refine continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => ?_
      have hent : Continuous (fun U : SUN N =>
          (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) i j) := by
        simp only [Matrix.sub_apply]
        have hij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact (hij.comp continuous_subtype_val).sub continuous_const
      exact (continuous_norm.comp hent).pow 2
    exact (isClosed_le hcont continuous_const).measurableSet
  have hBc_prob : Real.exp (-32 * D * (n : ℝ) ^ 3 * Real.log β * K_tiles) ≤
      (crossTileHaar N hn1 hL).real B_c := by
    let ρ : ℝ := 1 / Real.sqrt β
    have hρ_sq : ρ ^ 2 = 1 / β := by
      dsimp only [ρ]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hβ_pos)]
    have hone_ρ : Real.exp (-(D * Real.log β)) ≤
        (sunHaar N).real {U : SUN N |
          TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ ^ 2} := by
      rwa [hρ_sq]
    have hpi := pi_sunHaar_ball_ge (E := CrossTileLink hn1 hL)
      (le_of_lt (Real.exp_pos _)) hone_ρ
    rw [hρ_sq] at hpi
    have hreal : Real.exp (-(D * Real.log β)) ^ (Fintype.card (CrossTileLink hn1 hL)) ≤
        (crossTileHaar N hn1 hL).real B_c := by
      have hfin : crossTileHaar N hn1 hL B_c ≠ ∞ := ne_top_of_lt (measure_lt_top _ _)
      have htr := ENNReal.toReal_mono hfin hpi
      rwa [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt (Real.exp_pos _)) _)] at htr
    refine le_trans ?_ hreal
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hcard_nat := card_crossTileLink_le hn1 hL
    have hcard_c : (Fintype.card (CrossTileLink hn1 hL) : ℝ) ≤ 32 * (n : ℝ) ^ 3 * K_tiles := by
      dsimp only [K_tiles]
      exact_mod_cast hcard_nat
    have hm := mul_le_mul_of_nonneg_right hcard_c (mul_nonneg hD_nn hlog_nn)
    linarith only [hm]
  have hcross_ge : ∀ V ∈ S_surf,
      Real.exp (-(32 * D + 1024) * (n : ℝ) ^ 3 * Real.log β * K_tiles) ≤
        ∫ V_cross, Real.exp (-crossAction β hn1 hL V V_cross) ∂(crossTileHaar N hn1 hL) := by
    intro V hV
    have hV_surf : ∀ α, V α ∈ boxSurfSet N (tileSide L n α) β := fun α => hV α (Set.mem_univ α)
    have hcont_c : Continuous (fun V_cross => Real.exp (-crossAction β hn1 hL V V_cross)) :=
      Real.continuous_exp.comp
        (((continuous_crossAction β hn1 hL).comp (continuous_const.prodMk continuous_id)).neg)
    have hint_c : Integrable (fun V_cross => Real.exp (-crossAction β hn1 hL V V_cross))
        (crossTileHaar N hn1 hL) :=
      hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ V_cross in B_c,
        Real.exp (-1024 * (n : ℝ) ^ 3 * K_tiles) ∂(crossTileHaar N hn1 hL)) ≤
        ∫ V_cross in B_c, Real.exp (-crossAction β hn1 hL V V_cross) ∂(crossTileHaar N hn1 hL) := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hint_c.integrableOn hBc_meas
        fun V_cross hVc => Real.exp_le_exp.mpr ?_
      have hact := crossAction_le_on_surfBall hN hβ_pos hn1 hL hV_surf hVc
      linarith only [hact]
    have h2 : (∫ V_cross in B_c, Real.exp (-crossAction β hn1 hL V V_cross)
        ∂(crossTileHaar N hn1 hL)) ≤
        ∫ V_cross, Real.exp (-crossAction β hn1 hL V V_cross) ∂(crossTileHaar N hn1 hL) :=
      setIntegral_le_integral hint_c (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
    rw [setIntegral_const, smul_eq_mul] at h1
    have h3 : Real.exp (-(32 * D + 1024) * (n : ℝ) ^ 3 * Real.log β * K_tiles) ≤
        (crossTileHaar N hn1 hL).real B_c * Real.exp (-1024 * (n : ℝ) ^ 3 * K_tiles) := by
      calc
        Real.exp (-(32 * D + 1024) * (n : ℝ) ^ 3 * Real.log β * K_tiles)
            = Real.exp (-32 * D * (n : ℝ) ^ 3 * Real.log β * K_tiles) *
                Real.exp (-1024 * (n : ℝ) ^ 3 * Real.log β * K_tiles) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ (crossTileHaar N hn1 hL).real B_c *
              Real.exp (-1024 * (n : ℝ) ^ 3 * K_tiles) := by
              refine mul_le_mul hBc_prob (Real.exp_le_exp.mpr ?_)
                (le_of_lt (Real.exp_pos _)) measureReal_nonneg
              have hnK_nn : 0 ≤ 1024 * (n : ℝ) ^ 3 * K_tiles := by positivity
              have hm := mul_le_mul_of_nonneg_left (le_of_lt hlog_gt1) hnK_nn
              linarith only [hm]
    exact le_trans h3 (le_trans h1 h2)
  -- Step 3: Factor the product of surface partition functions
  have hsurf_prod :
      (∫ V in S_surf,
        (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α)))
        ∂(tileNonTreeHaar N L n)) =
      ∏ α : TileIdx L n, boxTileSurfPartFn N (tileSide L n α) β := by
    rw [← integral_indicator hSsurf_meas]
    let g : ∀ α : TileIdx L n, (BoxNonTreeLink (tileSide L n α) → SUN N) → ℝ :=
      fun α => (boxSurfSet N (tileSide L n α) β).indicator
        (fun v => Real.exp (-boxTileAction β (tileSide L n α) v))
    have hg_meas : ∀ α, Measurable (g α) := fun α =>
      (Real.continuous_exp.comp (continuous_boxTileAction β _).neg).measurable.indicator
        (measurableSet_boxSurfSet N _ β)
    have hind_prod : S_surf.indicator
        (fun V : TileNonTreeCfg N L n =>
          ∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) =
        fun V => ∏ α : TileIdx L n, g α (V α) := by
      funext V
      by_cases hV : V ∈ S_surf
      · rw [Set.indicator_of_mem hV]
        refine Finset.prod_congr rfl fun α _ => ?_
        dsimp only [g]
        rw [Set.indicator_of_mem (hV α (Set.mem_univ α))]
      · rw [Set.indicator_of_notMem hV]
        have hex : ∃ α : TileIdx L n, V α ∉ boxSurfSet N (tileSide L n α) β := by
          by_contra hall
          exact hV fun α _ => Classical.not_not.mp fun hna => hall ⟨α, hna⟩
        rcases hex with ⟨α₀, hα₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ α₀) ?_
        dsimp only [g]
        exact Set.indicator_of_notMem hα₀ _
    rw [hind_prod]
    unfold tileNonTreeHaar
    rw [integral_finset_prod_pi _ g hg_meas Finset.univ]
    refine Finset.prod_congr rfl fun α _ => ?_
    dsimp only [g, boxTileSurfPartFn]
    exact integral_indicator (measurableSet_boxSurfSet N (tileSide L n α) β)
  -- Step 4: Combine lower bound on Z_torus with upper bound on ∏_α Z_{m_α}
  have hF_cont : Continuous (fun V : TileNonTreeCfg N L n =>
      (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) *
        (∫ V_cross, Real.exp (-crossAction β hn1 hL V V_cross) ∂(crossTileHaar N hn1 hL))) := by
    refine (continuous_finsetProd Finset.univ fun α _ =>
      Real.continuous_exp.comp
        ((continuous_boxTileAction β (tileSide L n α)).comp (continuous_apply α)).neg).mul ?_
    have hparam := continuous_parametric_integral_of_continuous
      (X := TileNonTreeCfg N L n) (Y := CrossCfg N hn1 hL) (E := ℝ)
      (μ := crossTileHaar N hn1 hL)
      (f := fun V V_cross => Real.exp (-crossAction β hn1 hL V V_cross))
      (Real.continuous_exp.comp (continuous_crossAction β hn1 hL).neg)
      isCompact_univ
    simpa only [Measure.restrict_univ] using hparam
  have hF_int : Integrable (fun V : TileNonTreeCfg N L n =>
      (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α))) *
        (∫ V_cross, Real.exp (-crossAction β hn1 hL V V_cross) ∂(crossTileHaar N hn1 hL)))
      (tileNonTreeHaar N L n) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP_int : Integrable (fun V : TileNonTreeCfg N L n =>
      ∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α)))
      (tileNonTreeHaar N L n) :=
    (continuous_finsetProd Finset.univ fun α _ =>
      Real.continuous_exp.comp
        ((continuous_boxTileAction β (tileSide L n α)).comp
          (continuous_apply α)).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let c_cross : ℝ := Real.exp (-(32 * D + 1024) * (n : ℝ) ^ 3 * Real.log β * K_tiles)
  have hZ_ge : c_cross * (∏ α : TileIdx L n, boxTileSurfPartFn N (tileSide L n α) β) ≤
      partitionFunction N L β := by
    rw [hZ_eq, ← hsurf_prod, ← integral_const_mul]
    refine le_trans
      (setIntegral_mono_on (hP_int.const_mul c_cross).integrableOn hF_int.integrableOn hSsurf_meas
        fun V hV => ?_)
      (setIntegral_le_integral hF_int (Eventually.of_forall fun V =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
          (integral_nonneg fun _ => le_of_lt (Real.exp_pos _))))
    rw [mul_comm c_cross]
    exact mul_le_mul_of_nonneg_left (hcross_ge V hV)
      (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  have hsurf_prod_pos : 0 < ∏ α : TileIdx L n, boxTileSurfPartFn N (tileSide L n α) β :=
    Finset.prod_pos fun α _ => (h_tile_part α).1
  have hpart_prod_le :
      (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β) ≤
        Real.exp ((256 * D + 6) * (n : ℝ) ^ 3 * Real.log β * K_tiles) *
          (∏ α : TileIdx L n, boxTileSurfPartFn N (tileSide L n α) β) := by
    calc
      (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β)
          ≤ ∏ α : TileIdx L n,
              (Real.exp ((256 * D + 6) * (n : ℝ) ^ 3 * Real.log β) *
                boxTileSurfPartFn N (tileSide L n α) β) := by
            have hfin : ∀ s : Finset (TileIdx L n),
                (∏ α ∈ s, boxTilePartFn N (tileSide L n α) β) ≤
                  ∏ α ∈ s, (Real.exp ((256 * D + 6) * (n : ℝ) ^ 3 * Real.log β) *
                    boxTileSurfPartFn N (tileSide L n α) β) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert α₀ s hα₀ ih =>
                  rw [Finset.prod_insert hα₀, Finset.prod_insert hα₀]
                  exact mul_le_mul (h_tile_part α₀).2 ih
                    (Finset.prod_nonneg fun α _ =>
                      le_of_lt (boxTilePartFn_pos N (tileSide L n α) β))
                    (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (h_tile_part α₀).1))
            exact hfin Finset.univ
      _ = (∏ _α : TileIdx L n, Real.exp ((256 * D + 6) * (n : ℝ) ^ 3 * Real.log β)) *
            (∏ α : TileIdx L n, boxTileSurfPartFn N (tileSide L n α) β) :=
            Finset.prod_mul_distrib
      _ = Real.exp ((256 * D + 6) * (n : ℝ) ^ 3 * Real.log β * K_tiles) *
            (∏ α : TileIdx L n, boxTileSurfPartFn N (tileSide L n α) β) := by
            congr 1
            rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
            dsimp only [K_tiles]
            congr 1; ring
  rw [div_le_iff₀ (partitionFunction_pos N L β)]
  calc
    (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β)
        ≤ Real.exp ((256 * D + 6) * (n : ℝ) ^ 3 * Real.log β * K_tiles) *
            (∏ α : TileIdx L n, boxTileSurfPartFn N (tileSide L n α) β) := hpart_prod_le
    _ = Real.exp ((288 * D + 1030) * (n : ℝ) ^ 3 * Real.log β * K_tiles) *
          (c_cross * (∏ α : TileIdx L n, boxTileSurfPartFn N (tileSide L n α) β)) := by
          dsimp only [c_cross]
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
    _ ≤ Real.exp ((288 * D + 1030) * (n : ℝ) ^ 3 * Real.log β * K_tiles) *
          partitionFunction N L β :=
          mul_le_mul_of_nonneg_left hZ_ge (le_of_lt (Real.exp_pos _))

/-- **Multi-Tile Relative-Entropy Subadditivity & Good-Tile Selection**:
Selects a tile `α_* : TileIdx L n` whose exact torus marginal density `r_m` with respect to
`boxTileProbMeasure N (tileSide L n α_*) β` is continuous, non-negative, integrates to `1`,
computes the exact `wilsonExpectation N L β` of every gauge-invariant observable depending only on
tile `α_*`, and satisfies
`∫ v, r_m v * Real.log (r_m v) ∂(boxTileProbMeasure N (tileSide L n α_*) β) ≤
  (288 * D + 1030) * n³ * log β`. -/
theorem exists_goodTile_marginal_kl_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {n : ℕ}
    (hn4 : 4 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    {β : ℝ} (hβ_e : Real.exp 1 < β)
    (h_ratio :
      (∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β) / partitionFunction N L β ≤
        Real.exp ((288 * ((N ^ 2 - 1 : ℕ) : ℝ) + 1030) * (n : ℝ) ^ 3 * Real.log β *
          (Fintype.card (TileIdx L n) : ℝ))) :
    let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
    let hn1 : 1 ≤ n := by omega
    ∃ (α_star : TileIdx L n)
      (r_m : (BoxNonTreeLink (tileSide L n α_star) → SUN N) → ℝ),
      Continuous r_m ∧
      (∀ v, 0 ≤ r_m v) ∧
      (∫ v, r_m v ∂(boxTileProbMeasure N (tileSide L n α_star) β)) = 1 ∧
      (∀ (Ψ : GaugeConfig N L → ℝ)
         (H : (BoxNonTreeLink (tileSide L n α_star) → SUN N) → ℝ),
        Continuous Ψ → Continuous H →
        (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), Ψ (gaugeTransform g U) = Ψ U) →
        (∀ (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn1 hL),
          Ψ (assembleConfig hn1 hL 1 V V_cross) = H (V α_star)) →
        wilsonExpectation N L β Ψ =
          ∫ v, H v * r_m v ∂(boxTileProbMeasure N (tileSide L n α_star) β)) ∧
      (∫ v, r_m v * Real.log (r_m v) ∂(boxTileProbMeasure N (tileSide L n α_star) β)) ≤
        (288 * D + 1030) * (n : ℝ) ^ 3 * Real.log β := by
  intro D hn1
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  let P₀ := tileProdProbMeasure N L n β
  let Z_prod : ℝ := ∏ α : TileIdx L n, boxTilePartFn N (tileSide L n α) β
  have hZ_prod_pos : 0 < Z_prod :=
    Finset.prod_pos fun α _ => boxTilePartFn_pos N (tileSide L n α) β
  let M_part : ℝ := Z_prod / partitionFunction N L β
  have hMpart_pos : 0 < M_part := div_pos hZ_prod_pos (partitionFunction_pos N L β)
  -- Joint density R(V) of the forest-gauged torus measure with respect to P₀
  let R : TileNonTreeCfg N L n → ℝ := fun V =>
    M_part * ∫ V_cross, Real.exp (-crossAction β hn1 hL V V_cross) ∂(crossTileHaar N hn1 hL)
  have hR_cont : Continuous R := by
    refine continuous_const.mul ?_
    have hparam := continuous_parametric_integral_of_continuous
      (X := TileNonTreeCfg N L n) (Y := CrossCfg N hn1 hL) (E := ℝ)
      (μ := crossTileHaar N hn1 hL)
      (f := fun V V_cross => Real.exp (-crossAction β hn1 hL V V_cross))
      (Real.continuous_exp.comp (continuous_crossAction β hn1 hL).neg)
      isCompact_univ
    simpa only [Measure.restrict_univ] using hparam
  -- Uniform strict positivity R(V) ≥ c_min > 0 on compact TileNonTreeCfg × CrossCfg
  obtain ⟨C_cross, hC_cross⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_crossAction (N := N) β hn1 hL).continuousOn
  let c_min : ℝ := M_part * Real.exp (-max 0 C_cross)
  have hcmin_pos : 0 < c_min := mul_pos hMpart_pos (Real.exp_pos _)
  have hR_ge_cmin : ∀ V : TileNonTreeCfg N L n, c_min ≤ R V := by
    intro V
    dsimp only [R, c_min]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hMpart_pos)
    have hcont_c : Continuous (fun V_cross => Real.exp (-crossAction β hn1 hL V V_cross)) :=
      Real.continuous_exp.comp
        (((continuous_crossAction β hn1 hL).comp (continuous_const.prodMk continuous_id)).neg)
    have hpt : ∀ V_cross : CrossCfg N hn1 hL,
        Real.exp (-max 0 C_cross) ≤ Real.exp (-crossAction β hn1 hL V V_cross) := by
      intro V_cross
      apply Real.exp_le_exp.mpr
      have hbd : crossAction β hn1 hL V V_cross ≤ max 0 C_cross :=
        le_trans ((Real.le_norm_self _).trans (hC_cross (V, V_cross) (Set.mem_univ _)))
          (le_max_right 0 C_cross)
      linarith only [hbd]
    calc
      Real.exp (-max 0 C_cross)
          = ∫ _V_cross, Real.exp (-max 0 C_cross) ∂(crossTileHaar N hn1 hL) := by
            simp [Measure.real, measure_univ]
      _ ≤ ∫ V_cross, Real.exp (-crossAction β hn1 hL V V_cross) ∂(crossTileHaar N hn1 hL) :=
            integral_mono (integrable_const _)
              (hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hpt
  have hR_pos : ∀ V, 0 < R V := fun V => lt_of_lt_of_le hcmin_pos (hR_ge_cmin V)
  have hR_nn : ∀ V, 0 ≤ R V := fun V => le_of_lt (hR_pos V)
  have hR_le_M : ∀ V, R V ≤ M_part := by
    intro V
    simpa only [R, mul_one] using mul_le_mul_of_nonneg_left
      (crossTileBoltzmann_integral_le_one hn1 hL hN1 hβ_pos.le V) hMpart_pos.le
  -- Master expectation bridge for gauge-invariant observables independent of V_cross
  have hexp_R : ∀ (Ψ : GaugeConfig N L → ℝ) (F : TileNonTreeCfg N L n → ℝ),
      Continuous Ψ → Continuous F →
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), Ψ (gaugeTransform g U) = Ψ U) →
      (∀ (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn1 hL),
        Ψ (assembleConfig hn1 hL 1 V V_cross) = F V) →
      wilsonExpectation N L β Ψ = ∫ V, F V * R V ∂P₀ := by
    intro Ψ F hΨ_cont _hF_cont hΨ_inv hΨ_ass
    unfold wilsonExpectation
    rw [integral_configHaar_of_gaugeInvariant hn1 hL
      (Φ := fun U => Ψ U * boltzmannWeight β U)
      (hΨ_cont.mul (continuous_boltzmannWeight β))
      (fun g U => by unfold boltzmannWeight; rw [hΨ_inv, wilsonAction_gaugeTransform])]
    dsimp only [P₀]
    rw [integral_tileProdProbMeasure]
    have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
    have hZp_ne : Z_prod ≠ 0 := ne_of_gt hZ_prod_pos
    have hpt_V : ∀ V : TileNonTreeCfg N L n,
        (∫ V_cross, Ψ (assembleConfig hn1 hL 1 V V_cross) *
          boltzmannWeight β (assembleConfig hn1 hL 1 V V_cross) ∂(crossTileHaar N hn1 hL)) =
        ((F V * R V) * (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α)))) *
          (partitionFunction N L β / Z_prod) := by
      intro V
      have hpt_c : ∀ V_cross : CrossCfg N hn1 hL,
          Ψ (assembleConfig hn1 hL 1 V V_cross) *
            boltzmannWeight β (assembleConfig hn1 hL 1 V V_cross) =
          (F V * (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α)))) *
            Real.exp (-crossAction β hn1 hL V V_cross) := by
        intro V_cross
        rw [hΨ_ass V V_cross]
        unfold boltzmannWeight
        rw [wilsonAction_assembleConfig_one β hn1 hL V V_cross, neg_add, Real.exp_add,
          ← Real.exp_sum, ← Finset.sum_neg_distrib]
        ring
      simp_rw [hpt_c]
      rw [integral_const_mul]
      dsimp only [R, M_part]
      field_simp [hZ_ne, hZp_ne]
    simp_rw [hpt_V]
    rw [integral_mul_const]
    change (((∫ V, (F V * R V) *
        (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α)))
        ∂(tileNonTreeHaar N L n)) * (partitionFunction N L β / Z_prod)) /
      partitionFunction N L β) =
      (∫ V, (F V * R V) *
        (∏ α : TileIdx L n, Real.exp (-boxTileAction β (tileSide L n α) (V α)))
        ∂(tileNonTreeHaar N L n)) / Z_prod
    field_simp [hZ_ne, hZp_ne]
  have hR_int1 : (∫ V, R V ∂P₀) = 1 := by
    have h1 := hexp_R (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      continuous_const continuous_const (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [one_mul] at h1
    unfold wilsonExpectation at h1
    simp only [one_mul] at h1
    have hZ_self : (∫ U, boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β = 1 :=
      div_self (ne_of_gt (partitionFunction_pos N L β))
    linarith only [h1, hZ_self]
  have hMpart_ge1 : 1 ≤ M_part := by
    have hmono : (∫ V, R V ∂P₀) ≤ ∫ _V, M_part ∂P₀ :=
      integral_mono (hR_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const M_part) hR_le_M
    rw [hR_int1] at hmono
    simpa [Measure.real, measure_univ] using hmono
  -- Single-tile marginal densities r_marg α v := ∫ V, R (Function.update V α v) ∂P₀
  let r_marg : ∀ α : TileIdx L n, (BoxNonTreeLink (tileSide L n α) → SUN N) → ℝ :=
    fun α v => ∫ V, R (Function.update V α v) ∂P₀
  have hr_cont : ∀ α : TileIdx L n, Continuous (r_marg α) := by
    intro α
    have hupd_cont : Continuous
        (fun p : (BoxNonTreeLink (tileSide L n α) → SUN N) × TileNonTreeCfg N L n =>
          R (Function.update p.2 α p.1)) := by
      refine hR_cont.comp (continuous_pi fun α' => ?_)
      by_cases hα' : α' = α
      · subst hα'
        have hfn : (fun p : (BoxNonTreeLink (tileSide L n α') → SUN N) × TileNonTreeCfg N L n =>
            Function.update p.2 α' p.1 α') = Prod.fst := by
          funext p; exact Function.update_self α' p.1 p.2
        rw [hfn]; exact continuous_fst
      · have hfn : (fun p : (BoxNonTreeLink (tileSide L n α) → SUN N) × TileNonTreeCfg N L n =>
            Function.update p.2 α p.1 α') = fun p => p.2 α' := by
          funext p; exact Function.update_of_ne hα' p.1 p.2
        rw [hfn]; exact (continuous_apply α').comp continuous_snd
    have hparam := continuous_parametric_integral_of_continuous
      (X := BoxNonTreeLink (tileSide L n α) → SUN N)
      (Y := TileNonTreeCfg N L n) (E := ℝ) (μ := P₀)
      (f := fun v V => R (Function.update V α v))
      hupd_cont isCompact_univ
    simpa only [Measure.restrict_univ] using hparam
  have hr_pos : ∀ α v, 0 < r_marg α v := by
    intro α v
    have hupd_c : Continuous (fun V : TileNonTreeCfg N L n => R (Function.update V α v)) :=
      hR_cont.comp (continuous_pi fun α' => by
        by_cases hα' : α' = α
        · subst hα'; simpa [Function.update_self] using continuous_const
        · simpa [Function.update_of_ne hα'] using continuous_apply α')
    have hge : c_min ≤ r_marg α v := by
      calc
        c_min = ∫ _V, c_min ∂P₀ := by simp [Measure.real, measure_univ]
        _ ≤ ∫ V, R (Function.update V α v) ∂P₀ :=
              integral_mono (integrable_const c_min)
                (hupd_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (fun V => hR_ge_cmin _)
    exact lt_of_lt_of_le hcmin_pos hge
  have hr_marg_eq : ∀ (α : TileIdx L n)
      {H : (BoxNonTreeLink (tileSide L n α) → SUN N) → ℝ}, Continuous H →
      (∫ v, H v * r_marg α v ∂(boxTileProbMeasure N (tileSide L n α) β)) =
        ∫ V, H (V α) * R V ∂P₀ := by
    intro α H hH_cont
    have hmp := measurePreserving_update_prod_pi
      (fun α' => boxTileProbMeasure N (tileSide L n α') β) α
    let G : TileNonTreeCfg N L n → ℝ := fun V => H (V α) * R V
    have hG_cont : Continuous G := (hH_cont.comp (continuous_apply α)).mul hR_cont
    change (∫ v, H v * (∫ V, R (Function.update V α v) ∂P₀)
        ∂(boxTileProbMeasure N (tileSide L n α) β)) =
      ∫ V, G V ∂(Measure.pi fun α' => boxTileProbMeasure N (tileSide L n α') β)
    rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hG_cont.aestronglyMeasurable]
    have hprod_cont : Continuous
        (fun p : (BoxNonTreeLink (tileSide L n α) → SUN N) × TileNonTreeCfg N L n =>
          G (Function.update p.2 α p.1)) :=
      hG_cont.comp (continuous_pi fun α' => by
        by_cases hα' : α' = α
        · subst hα'
          have hfn : (fun p : (BoxNonTreeLink (tileSide L n α') → SUN N) × TileNonTreeCfg N L n =>
              Function.update p.2 α' p.1 α') = Prod.fst := by
            funext p; exact Function.update_self α' p.1 p.2
          rw [hfn]; exact continuous_fst
        · have hfn : (fun p : (BoxNonTreeLink (tileSide L n α) → SUN N) × TileNonTreeCfg N L n =>
              Function.update p.2 α p.1 α') = fun p => p.2 α' := by
            funext p; exact Function.update_of_ne hα' p.1 p.2
          rw [hfn]; exact (continuous_apply α').comp continuous_snd)
    rw [MeasureTheory.integral_prod _
      (hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hrew : ∀ V : TileNonTreeCfg N L n,
        G (Function.update V α v) = H v * R (Function.update V α v) := by
      intro V; dsimp only [G]; rw [Function.update_self]
    simp_rw [hrew]
    exact (integral_const_mul (H v) _).symm
  have hr_int1 : ∀ α : TileIdx L n,
      (∫ v, r_marg α v ∂(boxTileProbMeasure N (tileSide L n α) β)) = 1 := by
    intro α
    have h1 := hr_marg_eq α (H := fun _ => (1 : ℝ)) continuous_const
    simp only [one_mul] at h1
    rw [h1, hR_int1]
  -- Multi-tile relative-entropy subadditivity: ∑_α KL(r_α) ≤ KL(R) ≤ log M_part
  have hsubadd :
      (∑ α : TileIdx L n,
        ∫ v, r_marg α v * Real.log (r_marg α v) ∂(boxTileProbMeasure N (tileSide L n α) β)) ≤
      ∫ V, R V * Real.log (R V) ∂P₀ := by
    have hterm_eq : ∀ α : TileIdx L n,
        (∫ v, r_marg α v * Real.log (r_marg α v) ∂(boxTileProbMeasure N (tileSide L n α) β)) =
        ∫ V, R V * Real.log (r_marg α (V α)) ∂P₀ := by
      intro α
      have hlog_c : Continuous (fun v => Real.log (r_marg α v)) :=
        (hr_cont α).log fun v => ne_of_gt (hr_pos α v)
      have hm := hr_marg_eq α hlog_c
      calc
        (∫ v, r_marg α v * Real.log (r_marg α v) ∂(boxTileProbMeasure N (tileSide L n α) β))
            = ∫ v, Real.log (r_marg α v) * r_marg α v
                ∂(boxTileProbMeasure N (tileSide L n α) β) := by
              refine integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
        _ = ∫ V, Real.log (r_marg α (V α)) * R V ∂P₀ := hm
        _ = ∫ V, R V * Real.log (r_marg α (V α)) ∂P₀ := by
              refine integral_congr_ae (Eventually.of_forall fun V => mul_comm _ _)
    simp_rw [hterm_eq]
    have hint_α : ∀ α : TileIdx L n,
        Integrable (fun V : TileNonTreeCfg N L n => R V * Real.log (r_marg α (V α))) P₀ := by
      intro α
      exact (hR_cont.mul (((hr_cont α).comp (continuous_apply α)).log
        fun V => ne_of_gt (hr_pos α (V α)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum Finset.univ fun α _ => hint_α α]
    have hRlogR_cont : Continuous (fun V => R V * Real.log (R V)) :=
      hR_cont.mul (hR_cont.log fun V => ne_of_gt (hR_pos V))
    have hRlogR_int : Integrable (fun V => R V * Real.log (R V)) P₀ :=
      hRlogR_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_int : Integrable
        (fun V : TileNonTreeCfg N L n => ∑ α : TileIdx L n, R V * Real.log (r_marg α (V α))) P₀ :=
      integrable_finsetSum Finset.univ fun α _ => hint_α α
    have hprod_cont : Continuous (fun V : TileNonTreeCfg N L n => ∏ α : TileIdx L n, r_marg α (V α)) :=
      continuous_finsetProd Finset.univ fun α _ => (hr_cont α).comp (continuous_apply α)
    have hprod_int : Integrable (fun V : TileNonTreeCfg N L n => ∏ α : TileIdx L n, r_marg α (V α)) P₀ :=
      hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hR_int : Integrable R P₀ :=
      hR_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt_sub : ∀ V : TileNonTreeCfg N L n,
        (∑ α : TileIdx L n, R V * Real.log (r_marg α (V α))) - R V * Real.log (R V) ≤
          (∏ α : TileIdx L n, r_marg α (V α)) - R V := by
      intro V
      rw [← Finset.mul_sum]
      have hlog_prod : (∑ α : TileIdx L n, Real.log (r_marg α (V α))) =
          Real.log (∏ α : TileIdx L n, r_marg α (V α)) :=
        (Real.log_prod fun α _ => ne_of_gt (hr_pos α (V α))).symm
      rw [hlog_prod]
      have hP_pos : 0 < ∏ α : TileIdx L n, r_marg α (V α) :=
        Finset.prod_pos fun α _ => hr_pos α (V α)
      have hquot_pos : 0 < (∏ α : TileIdx L n, r_marg α (V α)) / R V :=
        div_pos hP_pos (hR_pos V)
      have hlog_le := Real.log_le_sub_one_of_pos hquot_pos
      rw [Real.log_div (ne_of_gt hP_pos) (ne_of_gt (hR_pos V))] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le (hR_nn V)
      have hcancel : R V * ((∏ α : TileIdx L n, r_marg α (V α)) / R V - 1) =
          (∏ α : TileIdx L n, r_marg α (V α)) - R V := by
        field_simp [ne_of_gt (hR_pos V)]
      linarith only [hmul, hcancel]
    have hmono :
        (∫ V, ((∑ α : TileIdx L n, R V * Real.log (r_marg α (V α))) - R V * Real.log (R V)) ∂P₀) ≤
        ∫ V, ((∏ α : TileIdx L n, r_marg α (V α)) - R V) ∂P₀ :=
      integral_mono (hsum_int.sub hRlogR_int) (hprod_int.sub hR_int) hpt_sub
    rw [integral_sub hsum_int hRlogR_int, integral_sub hprod_int hR_int] at hmono
    have hprod_int1 : (∫ V, (∏ α : TileIdx L n, r_marg α (V α)) ∂P₀) = 1 := by
      dsimp only [P₀, tileProdProbMeasure]
      rw [integral_finset_prod_pi _ r_marg (fun α => (hr_cont α).measurable) Finset.univ]
      simp_rw [hr_int1]
      exact Finset.prod_const_one
    rw [hprod_int1, hR_int1, sub_self] at hmono
    linarith only [hmono]
  -- Bound ∫ R log R ∂P₀ ≤ log M_part ≤ (288 D + 1030) n³ (log β) K_tiles
  have hKL_R_le : (∫ V, R V * Real.log (R V) ∂P₀) ≤
      (288 * D + 1030) * (n : ℝ) ^ 3 * Real.log β * (Fintype.card (TileIdx L n) : ℝ) := by
    have hRlogR_cont : Continuous (fun V => R V * Real.log (R V)) :=
      hR_cont.mul (hR_cont.log fun V => ne_of_gt (hR_pos V))
    have hpt_M : ∀ V : TileNonTreeCfg N L n, R V * Real.log (R V) ≤ R V * Real.log M_part :=
      fun V => mul_le_mul_of_nonneg_left (Real.log_le_log (hR_pos V) (hR_le_M V)) (hR_nn V)
    have h1 : (∫ V, R V * Real.log (R V) ∂P₀) ≤ Real.log M_part := by
      calc
        (∫ V, R V * Real.log (R V) ∂P₀)
            ≤ ∫ V, R V * Real.log M_part ∂P₀ :=
              integral_mono
                (hRlogR_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                ((hR_cont.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).mul_const _)
                hpt_M
        _ = (∫ V, R V ∂P₀) * Real.log M_part := integral_mul_const _ _
        _ = Real.log M_part := by rw [hR_int1, one_mul]
    have h2 : Real.log M_part ≤
        (288 * D + 1030) * (n : ℝ) ^ 3 * Real.log β * (Fintype.card (TileIdx L n) : ℝ) := by
      have hlog := Real.log_le_log hMpart_pos h_ratio
      rwa [Real.log_exp] at hlog
    exact le_trans h1 h2
  -- Pigeonhole / minimum over Finset.univ (Nonempty (TileIdx L n))
  have hsum_le :
      (∑ α : TileIdx L n,
        ∫ v, r_marg α v * Real.log (r_marg α v) ∂(boxTileProbMeasure N (tileSide L n α) β)) ≤
      ∑ _α : TileIdx L n, ((288 * D + 1030) * (n : ℝ) ^ 3 * Real.log β) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact le_trans hsubadd hKL_R_le
  have hne_univ : (Finset.univ : Finset (TileIdx L n)).Nonempty := by
    have _ : Nonempty (TileIdx L n) :=
      ⟨fun ν => ⟨0, lt_of_lt_of_le (by norm_num : 0 < 2)
        ((Nat.le_div_iff_mul_le hn1).mpr (hL ν))⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨α_star, _, hα_le⟩ := Finset.exists_le_of_sum_le hne_univ hsum_le
  refine ⟨α_star, r_marg α_star, hr_cont α_star, fun v => le_of_lt (hr_pos α_star v),
    hr_int1 α_star, ?_, hα_le⟩
  intro Ψ H hΨ_cont hH_cont hΨ_inv hΨ_ass
  rw [hexp_R Ψ (fun V => H (V α_star)) hΨ_cont (hH_cont.comp (continuous_apply α_star))
    hΨ_inv hΨ_ass]
  exact (hr_marg_eq α_star hH_cont).symm

/-! ## Section 4: 4D Torus Translation Invariance and Mesoscopic Plaquette Covariance Lower Bound -/

/-- `(1, 2)`-plane oriented plaquette anchored at site `z : Site4D L`. -/
def torusPlaq12 {L : Fin 4 → ℕ} (z : Site4D L) : Plaquette4D L :=
  ⟨(z, (1, 2)), (by decide : (1 : Fin 4) < 2)⟩

/-- Elementary plaquette defect observable `β * (1 - Re Tr U_p / N)` on `GaugeConfig N L`. -/
noncomputable def torusPlaqDefect {N : ℕ} {L : Fin 4 → ℕ}
    (β : ℝ) (p : Plaquette4D L) (U : GaugeConfig N L) : ℝ :=
  β * (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem continuous_torusPlaqDefect {N : ℕ} {L : Fin 4 → ℕ} (β : ℝ) (p : Plaquette4D L) :
    Continuous (torusPlaqDefect (N := N) β p) := by
  unfold torusPlaqDefect
  have htr : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace.re) :=
    Complex.continuous_re.comp ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)
  exact continuous_const.mul (continuous_const.sub (htr.div_const _))

theorem torusPlaqDefect_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (β : ℝ) (p : Plaquette4D L) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    torusPlaqDefect β p (gaugeTransform g U) = torusPlaqDefect β p U := by
  unfold torusPlaqDefect
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem torusPlaqDefect_nonneg {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D L) (U : GaugeConfig N L) :
    0 ≤ torusPlaqDefect β p U :=
  mul_nonneg hβ (plaquetteDefect_nonneg hN1 U p)

theorem torusPlaqDefect_translateConfig_plaq12 {N : ℕ} {L : Fin 4 → ℕ}
    (β : ℝ) (z a : Site4D L) (U : GaugeConfig N L) :
    torusPlaqDefect β (torusPlaq12 z) (translateConfig a U) =
      torusPlaqDefect β (torusPlaq12 (z + a)) U := by
  unfold torusPlaqDefect
  rw [plaquetteHolonomy_translateConfig]
  have h : translatePlaquetteEquiv a (torusPlaq12 z) = torusPlaq12 (z + a) := rfl
  rw [h]

/-- Single-tile forest-gauged plaquette defect observable `boxPlaqDefect β (U_p^{tree})` on
`BoxNonTreeLink m → SUN N`. -/
noncomputable def boxTilePlaqObs {N : ℕ} (β : ℝ) (m : Fin 4 → ℕ)
    (p : BoxPlaquette m) (v : BoxNonTreeLink m → SUN N) : ℝ :=
  boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m v) p)

theorem continuous_boxTilePlaqObs {N : ℕ} (β : ℝ) (m : Fin 4 → ℕ) (p : BoxPlaquette m) :
    Continuous (boxTilePlaqObs (N := N) β m p) := by
  unfold boxTilePlaqObs boxPlaqDefect
  have hhol : Continuous (fun v : BoxNonTreeLink m → SUN N =>
      (boxPlaquetteHolonomy m (extendTreeOne m v) p).1.trace.re) :=
    Complex.continuous_re.comp
      (((continuous_boxPlaquetteHolonomy m p).comp
        (continuous_extendTreeOne m)).subtype_val.matrix_trace)
  exact continuous_const.mul (continuous_const.sub (hhol.div_const _))

theorem torusPlaqDefect_inTile_assembleConfig_one {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} (β : ℝ) (hn : 1 ≤ n) (hL : ∀ ν, 2 * n ≤ L ν)
    (α : TileIdx L n) (p : BoxPlaquette (tileSide L n α))
    (V : TileNonTreeCfg N L n) (V_cross : CrossCfg N hn hL) :
    torusPlaqDefect β (inTilePlaquetteEquiv hn hL ⟨α, p⟩).1 (assembleConfig hn hL 1 V V_cross) =
      boxTilePlaqObs β (tileSide L n α) p (V α) := by
  unfold torusPlaqDefect boxTilePlaqObs boxPlaqDefect
  rw [plaquetteHolonomy_inTilePlaquetteEquiv hn hL _ α p]
  have hlink : (fun e : BoxLink (tileSide L n α) =>
      assembleConfig hn hL 1 V V_cross (inTileLinkEquiv hn hL ⟨α, e⟩).1) =
      extendTreeOne (tileSide L n α) (V α) := by
    funext e; exact assembleConfig_one_inTile hn hL V V_cross α e
  rw [hlink]

/-- Expresses `plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r` directly in terms of
`wilsonExpectation N L β` of `torusPlaqDefect` at ANY translated anchor `a : Site4D L`, together
with `0 ≤ μ_B` and `-μ_B² ≤ C(r)` for arbitrary torus parities `L`. -/
theorem plaquetteAxialCorrelator_eq_translated_torusPlaq12 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 ≤ β) (r : ℕ) (a : Site4D L) :
    let z_r : Site4D L := periodicLiftSite L (timeAxisSiteZ4 r)
    let μ_B : ℝ := wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 0))
    0 ≤ μ_B ∧
    -(μ_B ^ 2) ≤ plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r ∧
    wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 a)) = μ_B ∧
    wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 (z_r + a))) = μ_B ∧
    plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r =
      wilsonExpectation N L β (fun U =>
        torusPlaqDefect β (torusPlaq12 a) U * torusPlaqDefect β (torusPlaq12 (z_r + a)) U) -
      wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 a)) *
        wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 (z_r + a))) := by
  intro z_r μ_B
  have h0_lift : periodicLiftSite L (timeAxisSiteZ4 0) = (0 : Site4D L) := by
    funext ν
    unfold periodicLiftSite timeAxisSiteZ4
    by_cases hν : ν = 0 <;> simp [hν]
  have hlift_defect : ∀ (k : ℕ) (U : GaugeConfig N L),
      infinitePlaquetteDefect β (timeAxisSiteZ4 k) (periodicLiftConfig U) =
        torusPlaqDefect β (torusPlaq12 (periodicLiftSite L (timeAxisSiteZ4 k))) U := by
    intro k U
    unfold infinitePlaquetteDefect torusPlaqDefect infinitePlaquetteHolonomy
      periodicLiftConfig plaquetteHolonomy torusPlaq12
    dsimp only
    rw [periodicLiftSite_shiftSiteZ4, periodicLiftSite_shiftSiteZ4]
  have hcorr0 : plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r =
      wilsonExpectation N L β (fun U =>
        torusPlaqDefect β (torusPlaq12 0) U * torusPlaqDefect β (torusPlaq12 z_r) U) -
      wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 0)) *
        wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 z_r)) := by
    unfold plaquetteAxialCorrelator
    rw [integral_wilsonPeriodicProbMeasure β
          (F := fun ω => infinitePlaquetteDefect β (timeAxisSiteZ4 0) ω *
            infinitePlaquetteDefect β (timeAxisSiteZ4 r) ω)
          ((continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 0)).mul
            (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 r))),
        integral_wilsonPeriodicProbMeasure β
          (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 0)),
        integral_wilsonPeriodicProbMeasure β
          (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 r))]
    simp_rw [hlift_defect, h0_lift]
    rfl
  have hmean_trans : ∀ b : Site4D L,
      wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 b)) = μ_B := by
    intro b
    have h1 := wilsonExpectation_translateConfig (N := N) β b
      (F := torusPlaqDefect β (torusPlaq12 0))
      (continuous_torusPlaqDefect β (torusPlaq12 0))
    have hfn : (fun U : GaugeConfig N L => torusPlaqDefect β (torusPlaq12 0) (translateConfig b U)) =
        torusPlaqDefect β (torusPlaq12 b) := by
      funext U
      rw [torusPlaqDefect_translateConfig_plaq12, zero_add]
    rwa [hfn] at h1
  have hprod_trans :
      wilsonExpectation N L β (fun U =>
        torusPlaqDefect β (torusPlaq12 a) U * torusPlaqDefect β (torusPlaq12 (z_r + a)) U) =
      wilsonExpectation N L β (fun U =>
        torusPlaqDefect β (torusPlaq12 0) U * torusPlaqDefect β (torusPlaq12 z_r) U) := by
    have h1 := wilsonExpectation_translateConfig (N := N) β a
      (F := fun U => torusPlaqDefect β (torusPlaq12 0) U * torusPlaqDefect β (torusPlaq12 z_r) U)
      ((continuous_torusPlaqDefect β (torusPlaq12 0)).mul
        (continuous_torusPlaqDefect β (torusPlaq12 z_r)))
    have hfn : (fun U : GaugeConfig N L =>
        torusPlaqDefect β (torusPlaq12 0) (translateConfig a U) *
          torusPlaqDefect β (torusPlaq12 z_r) (translateConfig a U)) =
        (fun U : GaugeConfig N L =>
          torusPlaqDefect β (torusPlaq12 a) U * torusPlaqDefect β (torusPlaq12 (z_r + a)) U) := by
      funext U
      rw [torusPlaqDefect_translateConfig_plaq12, torusPlaqDefect_translateConfig_plaq12, zero_add]
    rwa [hfn] at h1
  have hμ_nn : 0 ≤ μ_B := by
    dsimp only [μ_B]
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (torusPlaqDefect_nonneg hN1 hβ _ U) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hprod_nn : 0 ≤ wilsonExpectation N L β (fun U =>
      torusPlaqDefect β (torusPlaq12 0) U * torusPlaqDefect β (torusPlaq12 z_r) U) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (mul_nonneg (torusPlaqDefect_nonneg hN1 hβ _ U)
          (torusPlaqDefect_nonneg hN1 hβ _ U)) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hcorr_ge : -(μ_B ^ 2) ≤ plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r := by
    rw [hcorr0, show wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 0)) = μ_B from rfl,
      hmean_trans z_r]
    nlinarith only [hprod_nn]
  refine ⟨hμ_nn, hcorr_ge, hmean_trans a, hmean_trans (z_r + a), ?_⟩
  rw [hcorr0, hprod_trans, hmean_trans z_r, hmean_trans a, hmean_trans (z_r + a)]

private theorem sqrt_le_linear_amgm {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    Real.sqrt u ≤ (t / 2) * u + 1 / (2 * t) := by
  have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu
  have h0 : 0 ≤ (t * Real.sqrt u - 1) ^ 2 := sq_nonneg _
  have hmul : 2 * t * ((t / 2) * u + 1 / (2 * t) - Real.sqrt u) =
      (t * Real.sqrt u - 1) ^ 2 := by
    field_simp [ne_of_gt ht]
    nlinarith only [hsq]
  have hpos2t : 0 < 2 * t := by positivity
  nlinarith only [h0, hmul, hpos2t]

private theorem hsNormSq_le_two_mul_sub_add {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.LinearAlgebra.hsNormSq A ≤
      2 * TruthMines.Core.LinearAlgebra.hsNormSq (A - B) + 2 * TruthMines.Core.LinearAlgebra.hsNormSq B := by
  unfold TruthMines.Core.LinearAlgebra.hsNormSq
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.sub_apply]
  have htri : ‖A i j‖ ≤ ‖A i j - B i j‖ + ‖B i j‖ := by
    have h1 := norm_add_le (A i j - B i j) (B i j)
    rwa [sub_add_cancel] at h1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff := sq_nonneg (‖A i j - B i j‖ - ‖B i j‖)
  nlinarith only [hsq, hdiff]

/-- The scaled curvature is measurable entry by entry, is bounded by unitarity,
and its squared norm recovers the Wilson energy exactly. -/
theorem boxPlaqScaledMat_control {N : ℕ} (hN1 : 1 ≤ N) {β : ℝ} (hβ_pos : 0 < β)
    {m : Fin 4 → ℕ} {Ω : Type} [MeasurableSpace Ω]
    {π_V : Ω → (BoxNonTreeLink m → SUN N)} (hπV_meas : Measurable π_V) :
    (∀ (p : BoxPlaquette m) (j k : Fin N),
      Measurable (fun ω => boxPlaqScaledMat β m (π_V ω) p j k)) ∧
    (∀ (p : BoxPlaquette m) (ω : Ω),
      TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p) ≤ 4 * (N : ℝ) * β) ∧
    (∀ (p : BoxPlaquette m) (ω : Ω),
      boxTilePlaqObs β m p (π_V ω) =
        (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p)) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hu_meas : ∀ (p : BoxPlaquette m) (j k : Fin N),
      Measurable (fun ω => boxPlaqScaledMat β m (π_V ω) p j k) := by
    intro p j k
    unfold boxPlaqScaledMat
    have hij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M j k) :=
      (continuous_apply k).comp (continuous_apply j)
    have hhol_c : Continuous (fun V : BoxNonTreeLink m → SUN N =>
        ((boxPlaquetteHolonomy m (extendTreeOne m V) p : SUN N) : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val.comp
        ((continuous_boxPlaquetteHolonomy m p).comp (continuous_extendTreeOne m))
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    exact (continuous_const.mul ((hij.comp hhol_c).sub continuous_const)).measurable.comp hπV_meas
  have hu_bd : ∀ (p : BoxPlaquette m) (ω : Ω),
      TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p) ≤ 4 * (N : ℝ) * β := by
    intro p ω
    let W := boxPlaquetteHolonomy m (extendTreeOne m (π_V ω)) p
    have hdef := boxPlaqDefect_eq_hsNormSq hN1 (le_of_lt hβ_pos) m (π_V ω) p
    have htr : |W.1.trace.re| ≤ (N : ℝ) :=
      abs_re_trace_le_dim_of_mem_unitaryGroup
        (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
    have hdiv : -(1 : ℝ) ≤ W.1.trace.re / (N : ℝ) := by
      rw [le_div_iff₀ hNr_pos]
      have hl := neg_abs_le W.1.trace.re
      linarith only [htr, hl]
    have hdef_le : boxPlaqDefect β W ≤ 2 * β := by
      unfold boxPlaqDefect
      have h2 : 1 - W.1.trace.re / (N : ℝ) ≤ 2 := by linarith only [hdiv]
      nlinarith only [h2, hβ_pos]
    have hhs_eq : TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p) =
        2 * (N : ℝ) * boxPlaqDefect β W := by
      rw [hdef]
      field_simp [ne_of_gt hNr_pos]
    rw [hhs_eq]
    nlinarith only [hdef_le, hNr_pos]
  have hobs_eq_hs : ∀ (p : BoxPlaquette m) (ω : Ω),
      boxTilePlaqObs β m p (π_V ω) =
        (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p) :=
    fun p ω => boxPlaqDefect_eq_hsNormSq hN1 (le_of_lt hβ_pos) m (π_V ω) p
  exact ⟨hu_meas, hu_bd, hobs_eq_hs⟩

/-- Single-tile interior axial averaging lower bound deriving
`c_cov / r⁸ - C_err * β ^ (-1 / 48) * (log β) ^ (3 / 4) ≤ C_torus` from a single-tile Gaussian
`L²` plaquette coupling `(Ω, P, π_V, π_Z)`. -/
private theorem singleTile_axialCorrelator_lowerBound
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n r : ℕ}
    (hm_pos : ∀ ν, 1 ≤ m ν) (hm_ge : ∀ ν, n ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (hn4 : 4 ≤ n) (hr1 : 1 ≤ r) (hr4 : 4 * r ≤ n)
    {β : ℝ} (hβ_e : Real.exp 1 < β)
    (hn_low : (1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24) ≤ (n : ℝ))
    {C_B : ℝ} (hCB_pos : 0 < C_B)
    (hn_CB : 16 * C_B * Real.log β ≤ (n : ℝ))
    (ht_ge1 : (Real.log β) ^ ((3 : ℝ) / 4) ≤ β ^ ((1 : ℝ) / 48))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π_V : Ω → (BoxNonTreeLink m → SUN N)}
    {π_Z : Ω → (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ)}
    (hπV_meas : Measurable π_V) (hπZ_meas : Measurable π_Z)
    (hπZ_mp : MeasurePreserving π_Z P
      (stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1))))
    (hL2_sum : (∑ p : BoxPlaquette m,
      (1 / (N : ℝ)) * ∫ ω,
        TruthMines.Core.LinearAlgebra.hsNormSq
          (boxPlaqScaledMat β m (π_V ω) p - boxLinearPlaqMat hm_pos p (π_Z ω)) ∂P) ≤
      C_B * (n : ℝ) ^ 3 * Real.log β)
    {μ_B C_torus : ℝ} (hμB_nn : 0 ≤ μ_B) (hC_ge_neg : -(μ_B ^ 2) ≤ C_torus)
    (h_site_moments : ∀ x : { y : BoxSite m // y ∈ boxAxialSites m r },
      let p0 := boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
      let pr := boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
        (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
      (∫ ω, boxTilePlaqObs β m p0 (π_V ω) ∂P) = μ_B ∧
      (∫ ω, boxTilePlaqObs β m pr (π_V ω) ∂P) = μ_B ∧
      C_torus =
        (∫ ω, boxTilePlaqObs β m p0 (π_V ω) * boxTilePlaqObs β m pr (π_V ω) ∂P) -
        (∫ ω, boxTilePlaqObs β m p0 (π_V ω) ∂P) *
          (∫ ω, boxTilePlaqObs β m pr (π_V ω) ∂P)) :
    let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
    suNFreeMaxwellWickConst N / ((r : ℝ) ^ (8 : ℕ)) -
      (272 * D + (D + 1) ^ 2 * (192 * C_B + 4) + 1) *
        β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4) ≤
      C_torus := by
  intro D
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hβ_gt1 : 1 < β := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hβ_e
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hlog_pos : 0 < Real.log β := lt_trans zero_lt_one hlog_gt1
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  let S := (boxAxialSites m r).attach
  have hS_card_ge : ((n : ℝ) ^ 4) / 8 ≤ (S.card : ℝ) := by
    dsimp only [S]
    rw [Finset.card_attach]
    exact card_boxAxialSites_ge hn4 hr4 hm_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le (by positivity) hS_card_ge
  let B_tot : ℝ := C_B * (n : ℝ) ^ 3 * Real.log β
  have hBtot_nn : 0 ≤ B_tot := by dsimp only [B_tot]; positivity
  -- Per-plaquette L² error e_p p ≥ 0
  let e_p : BoxPlaquette m → ℝ := fun p =>
    (1 / (N : ℝ)) * ∫ ω,
      TruthMines.Core.LinearAlgebra.hsNormSq
        (boxPlaqScaledMat β m (π_V ω) p - boxLinearPlaqMat hm_pos p (π_Z ω)) ∂P
  have hep_nn : ∀ p, 0 ≤ e_p p := fun p =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)
  let p0_fn : { y : BoxSite m // y ∈ boxAxialSites m r } → BoxPlaquette m :=
    fun x => boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
  let pr_fn : { y : BoxSite m // y ∈ boxAxialSites m r } → BoxPlaquette m :=
    fun x => boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
      (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
  have hp0_inj : Function.Injective p0_fn := by
    intro x₁ x₂ heq
    apply Subtype.ext
    exact congrArg (fun q : BoxPlaquette m => q.1.1) heq
  have hpr_inj : Function.Injective pr_fn := by
    intro x₁ x₂ heq
    apply Subtype.ext
    have hsite := congrArg (fun q : BoxPlaquette m => q.1.1) heq
    dsimp only [pr_fn, boxAxialPlaqR] at hsite
    ext ν
    by_cases hν : ν = 0
    · subst hν
      have h0 := congrArg (fun z : BoxSite m => (z 0 : ℕ)) hsite
      simp only [Function.update_self] at h0
      omega
    · have h1 := congrArg (fun z : BoxSite m => (z ν : ℕ)) hsite
      simpa only [Function.update_of_ne hν] using h1
  let E : { y : BoxSite m // y ∈ boxAxialSites m r } → ℝ :=
    fun x => e_p (p0_fn x) + e_p (pr_fn x)
  have hE_nn : ∀ x, 0 ≤ E x := fun x => add_nonneg (hep_nn _) (hep_nn _)
  have hsum_inj : ∀ (f : { y : BoxSite m // y ∈ boxAxialSites m r } → BoxPlaquette m),
      Function.Injective f → (∑ x ∈ S, e_p (f x)) ≤ B_tot := by
    intro f hf_inj
    have himg : (∑ x ∈ S, e_p (f x)) = ∑ p ∈ S.image f, e_p p :=
      (Finset.sum_image fun a _ b _ h => hf_inj h).symm
    rw [himg]
    have hsub : (∑ p ∈ S.image f, e_p p) ≤ ∑ p : BoxPlaquette m, e_p p :=
      Finset.sum_le_univ_sum_of_nonneg hep_nn
    exact le_trans hsub hL2_sum
  have hsum_E_le : (∑ x ∈ S, E x) ≤ 2 * B_tot := by
    dsimp only [E]
    rw [Finset.sum_add_distrib]
    have h0 := hsum_inj p0_fn hp0_inj
    have hr := hsum_inj pr_fn hpr_inj
    linarith only [h0, hr]
  obtain ⟨hu_meas, hu_bd, hobs_eq_hs⟩ := boxPlaqScaledMat_control hN1 hβ_pos hπV_meas
  -- Step 1: Bound μ_B ≤ D + 1 and hence C_torus ≥ -(D + 1)²
  have hμB_site_le : ∀ x ∈ S, μ_B ≤ E x + D := by
    intro x _
    let p0 := p0_fn x
    let v0 : Fin (Fintype.card (BoxNonTreeLink m)) → ℝ := fun k => boxImBasisVec hm_pos k p0
    have hmean_eq : μ_B = ∫ ω, boxTilePlaqObs β m p0 (π_V ω) ∂P :=
      (h_site_moments x).1.symm
    have hpt_le : ∀ ω : Ω,
        boxTilePlaqObs β m p0 (π_V ω) ≤
          (1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq
            (boxPlaqScaledMat β m (π_V ω) p0 - boxLinearPlaqMat hm_pos p0 (π_Z ω)) +
          2 * gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 (π_Z ω)) := by
      intro ω
      rw [hobs_eq_hs p0 ω]
      have h2 := hsNormSq_le_two_mul_sub_add
        (boxPlaqScaledMat β m (π_V ω) p0) (boxLinearPlaqMat hm_pos p0 (π_Z ω))
      have hlin_norm : (1 / (N : ℝ)) *
          TruthMines.Core.LinearAlgebra.hsNormSq (boxLinearPlaqMat hm_pos p0 (π_Z ω)) =
          2 * gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 (π_Z ω)) := by
        unfold boxLinearPlaqMat gaussianHalfNormSq
        rw [hsNormSq_suLinearPlaquetteMap hN1]
        dsimp only [v0]
        field_simp [ne_of_gt hNr_pos]
      have hdiv := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)))
      have hsimp : (1 / (2 * (N : ℝ))) *
          (2 * TruthMines.Core.LinearAlgebra.hsNormSq
              (boxPlaqScaledMat β m (π_V ω) p0 - boxLinearPlaqMat hm_pos p0 (π_Z ω)) +
            2 * TruthMines.Core.LinearAlgebra.hsNormSq (boxLinearPlaqMat hm_pos p0 (π_Z ω))) =
          (1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq
              (boxPlaqScaledMat β m (π_V ω) p0 - boxLinearPlaqMat hm_pos p0 (π_Z ω)) +
            (1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (boxLinearPlaqMat hm_pos p0 (π_Z ω)) := by
        field_simp [ne_of_gt hNr_pos]
      rw [hsimp, hlin_norm] at hdiv
      exact hdiv
    have hobs_int : Integrable (fun ω => boxTilePlaqObs β m p0 (π_V ω)) P := by
      refine Integrable.of_bound
        ((continuous_boxTilePlaqObs β m p0).measurable.comp hπV_meas).aestronglyMeasurable
        (2 * β) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        rw [hobs_eq_hs p0 ω]
        exact mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _))]
      rw [hobs_eq_hs p0 ω]
      have hbd := hu_bd p0 ω
      have hm_bd := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)))
      have h4 : (1 / (2 * (N : ℝ))) * (4 * (N : ℝ) * β) = 2 * β := by
        field_simp [ne_of_gt hNr_pos]; ring
      rwa [h4] at hm_bd
    have hg_meas : Measurable (fun z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ =>
        gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 z)) := by
      unfold gaussianHalfNormSq colorGaussianVec
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ => ?_)
      exact (Finset.measurable_sum Finset.univ fun k _ =>
        measurable_const.mul (measurable_pi_apply (k, a))).pow_const 2
    have hg_int_std : Integrable
        (fun z => gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 z))
        (stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1))) :=
      integrable_gaussianHalfNormSq (N ^ 2 - 1) v0
    have hg_int_P : Integrable
        (fun ω => gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 (π_Z ω))) P := by
      rw [← hπZ_mp.map_eq] at hg_int_std
      exact (integrable_map_measure hg_meas.aestronglyMeasurable hπZ_meas.aemeasurable).mp hg_int_std
    have hdiff_int : Integrable (fun ω => (1 / (N : ℝ)) *
        TruthMines.Core.LinearAlgebra.hsNormSq
          (boxPlaqScaledMat β m (π_V ω) p0 - boxLinearPlaqMat hm_pos p0 (π_Z ω))) P := by
      have hdom : Integrable (fun ω =>
          (1 / (N : ℝ)) * (2 * (4 * (N : ℝ) * β)) +
            4 * gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 (π_Z ω))) P :=
        (integrable_const _).add (hg_int_P.const_mul 4)
      refine hdom.mono'
        (measurable_const.mul (measurable_boxPlaqDiff_hsNormSq hm_pos β hπV_meas hπZ_meas p0)).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _))]
      have h2 := hsNormSq_le_two_mul_sub_add
        (boxPlaqScaledMat β m (π_V ω) p0 - boxLinearPlaqMat hm_pos p0 (π_Z ω))
        (-(boxLinearPlaqMat hm_pos p0 (π_Z ω)))
      rw [sub_neg_eq_add, sub_add_cancel] at h2
      have hneg_norm : TruthMines.Core.LinearAlgebra.hsNormSq (-(boxLinearPlaqMat hm_pos p0 (π_Z ω))) =
          TruthMines.Core.LinearAlgebra.hsNormSq (boxLinearPlaqMat hm_pos p0 (π_Z ω)) := by
        unfold TruthMines.Core.LinearAlgebra.hsNormSq
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [hneg_norm] at h2
      have hlin_norm : (1 / (N : ℝ)) *
          TruthMines.Core.LinearAlgebra.hsNormSq (boxLinearPlaqMat hm_pos p0 (π_Z ω)) =
          2 * gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 (π_Z ω)) := by
        unfold boxLinearPlaqMat gaussianHalfNormSq
        rw [hsNormSq_suLinearPlaquetteMap hN1]
        dsimp only [v0]
        field_simp [ne_of_gt hNr_pos]
      have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      have hbd := mul_le_mul_of_nonneg_left (hu_bd p0 ω) (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))
      have hexp1 : (1 / (N : ℝ)) *
          (2 * TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p0) +
            2 * TruthMines.Core.LinearAlgebra.hsNormSq (boxLinearPlaqMat hm_pos p0 (π_Z ω))) =
          (2 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p0) +
            2 * ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (boxLinearPlaqMat hm_pos p0 (π_Z ω))) := by
        ring
      have hexp2 : (1 / (N : ℝ)) * (2 * (4 * (N : ℝ) * β)) = (2 / (N : ℝ)) * (4 * (N : ℝ) * β) := by
        ring
      rw [hexp1, hlin_norm] at hm2
      rw [hexp2]
      linarith only [hm2, hbd]
    have hmono : (∫ ω, boxTilePlaqObs β m p0 (π_V ω) ∂P) ≤
        ∫ ω, ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq
            (boxPlaqScaledMat β m (π_V ω) p0 - boxLinearPlaqMat hm_pos p0 (π_Z ω)) +
          2 * gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 (π_Z ω))) ∂P :=
      integral_mono hobs_int (hdiff_int.add (hg_int_P.const_mul 2)) hpt_le
    rw [← hmean_eq, integral_add hdiff_int (hg_int_P.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have hg_mean : (∫ ω, gaussianHalfNormSq (N ^ 2 - 1)
        (colorGaussianVec (N ^ 2 - 1) v0 (π_Z ω)) ∂P) =
        (D / 2) * ∑ k, (v0 k) ^ 2 := by
      have hmap : (∫ ω, gaussianHalfNormSq (N ^ 2 - 1)
          (colorGaussianVec (N ^ 2 - 1) v0 (π_Z ω)) ∂P) =
          ∫ z, gaussianHalfNormSq (N ^ 2 - 1) (colorGaussianVec (N ^ 2 - 1) v0 z)
            ∂(P.map π_Z) :=
        (integral_map hπZ_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
      rw [hmap, hπZ_mp.map_eq, integral_gaussianHalfNormSq]
    rw [hg_mean] at hmono
    have hv0_le1 : (∑ k, (v0 k) ^ 2) ≤ 1 := boxMaxwellProj_diag_le_one hm_pos p0
    have h2g_le : 2 * ((D / 2) * ∑ k, (v0 k) ^ 2) ≤ D := by
      have hm := mul_le_mul_of_nonneg_left hv0_le1 hD_nn
      linarith only [hm]
    have hep_le_E : e_p p0 ≤ E x := by
      have hpr_nn := hep_nn (pr_fn x)
      dsimp only [E, p0]
      linarith only [hpr_nn]
    dsimp only [e_p] at hep_le_E
    linarith only [hmono, h2g_le, hep_le_E]
  have hμB_le : μ_B ≤ D + 1 := by
    have hsum_μ := Finset.sum_le_sum hμB_site_le
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul] at hsum_μ
    have h2B_le_S : 2 * B_tot ≤ (S.card : ℝ) := by
      have h16B : 16 * B_tot ≤ (n : ℝ) ^ 4 := by
        dsimp only [B_tot]
        have hn3_pos : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        have hm := mul_le_mul_of_nonneg_right hn_CB hn3_pos
        linarith only [hm, show (16 * C_B * Real.log β) * (n : ℝ) ^ 3 =
          16 * (C_B * (n : ℝ) ^ 3 * Real.log β) by ring,
          show (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 by ring]
      linarith only [h16B, hS_card_ge]
    have h1 : (S.card : ℝ) * μ_B ≤ (S.card : ℝ) * (D + 1) := by
      linarith only [hsum_μ, hsum_E_le, h2B_le_S]
    exact le_of_mul_le_mul_left h1 hS_pos
  have hC_ge_D1 : -((D + 1) ^ 2) ≤ C_torus := by
    have hsq : μ_B ^ 2 ≤ (D + 1) ^ 2 := sq_le_sq' (by linarith only [hμB_nn, hD_nn]) hμB_le
    linarith only [hC_ge_neg, hsq]
  -- Step 2: Universal per-site lower bound across all x ∈ S (both E x ≤ 1 and E x > 1)
  let Wick : { y : BoxSite m // y ∈ boxAxialSites m r } → ℝ := fun x =>
    (D / 2) * (∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
      boxImBasisVec hm_pos k (p0_fn x) * boxImBasisVec hm_pos k (pr_fn x)) ^ 2
  have hpt_univ : ∀ x ∈ S,
      Wick x - 8 * (D + 1) ^ 2 * Real.sqrt (E x) - 2 * (D + 1) ^ 2 * E x ≤ C_torus := by
    intro x _
    let p0 := p0_fn x
    let pr := pr_fn x
    rcases le_or_gt (E x) 1 with hE_le1 | hE_gt1
    · let ε : ℝ := Real.sqrt (E x)
      have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
      have hε_le1 : ε ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hE_le1
      have hε_sq : ε ^ 2 = E x := Real.sq_sqrt (hE_nn x)
      have herr0 : e_p p0 ≤ ε ^ 2 := by
        rw [hε_sq]; dsimp only [E, p0]; linarith only [hep_nn pr]
      have herr_r : e_p pr ≤ ε ^ 2 := by
        rw [hε_sq]; dsimp only [E, pr]; linarith only [hep_nn p0]
      have hcov := covariance_ge_wick_sub_of_l2Coupling
        (D := N ^ 2 - 1) hN1 hπZ_mp
        (continuous_suLinearPlaquetteMap N)
        (hsNormSq_suLinearPlaquetteMap hN1)
        (hu_meas p0) (hu_meas pr)
        (hu_bd p0) (hu_bd pr)
        (boxMaxwellProj_diag_le_one hm_pos p0)
        (boxMaxwellProj_diag_le_one hm_pos pr)
        hε_nn hε_le1 herr0 herr_r
      have hcov_eq :
          ((∫ ω, ((1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p0)) *
              ((1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) pr)) ∂P) -
            (∫ ω, (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) p0) ∂P) *
              (∫ ω, (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (boxPlaqScaledMat β m (π_V ω) pr) ∂P)) =
          C_torus := by
        simp_rw [← hobs_eq_hs]
        exact (h_site_moments x).2.2.symm
      dsimp only at hcov
      rw [hcov_eq] at hcov
      have h2E_nn : 0 ≤ 2 * (D + 1) ^ 2 * E x :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hE_nn x)
      dsimp only [Wick, D, ε, p0, pr] at hcov ⊢
      linarith only [hcov, h2E_nn]
    · -- Case E x > 1: Wick x ≤ D / 2 ≤ (D + 1)² and C_torus ≥ -(D + 1)²
      have hcs : |∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
          boxImBasisVec hm_pos k p0 * boxImBasisVec hm_pos k pr| ≤ 1 := by
        have h1 : |∑ k, boxImBasisVec hm_pos k p0 * boxImBasisVec hm_pos k pr| ≤
            ∑ k, ((boxImBasisVec hm_pos k p0) ^ 2 + (boxImBasisVec hm_pos k pr) ^ 2) / 2 := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
          have hsq := sq_nonneg (|boxImBasisVec hm_pos k p0| - |boxImBasisVec hm_pos k pr|)
          rw [abs_mul]
          nlinarith [sq_abs (boxImBasisVec hm_pos k p0), sq_abs (boxImBasisVec hm_pos k pr)]
        have hp0_1 := boxMaxwellProj_diag_le_one hm_pos p0
        have hpr_1 := boxMaxwellProj_diag_le_one hm_pos pr
        simp_rw [add_div] at h1
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at h1
        linarith only [h1, hp0_1, hpr_1]
      have hsq_le1 : (∑ k, boxImBasisVec hm_pos k p0 * boxImBasisVec hm_pos k pr) ^ 2 ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rwa [sq_abs, one_pow] at h
      have hW_le : Wick x ≤ (D + 1) ^ 2 := by
        dsimp only [Wick]
        have hm := mul_le_mul_of_nonneg_left hsq_le1 (by positivity : 0 ≤ D / 2)
        nlinarith only [hm, hD_nn]
      have h8_nn : 0 ≤ 8 * (D + 1) ^ 2 * Real.sqrt (E x) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.sqrt_nonneg _)
      have h2E_ge : 2 * (D + 1) ^ 2 ≤ 2 * (D + 1) ^ 2 * E x := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (le_of_lt hE_gt1) (mul_nonneg (by norm_num) (sq_nonneg _))
      linarith only [hW_le, h8_nn, h2E_ge, hC_ge_D1]
  -- Step 3: Average over S using AM-GM with t = β ^ (1 / 48) * (log β) ^ (-3 / 4)
  let t : ℝ := β ^ ((1 : ℝ) / 48) * (Real.log β) ^ (-(3 : ℝ) / 4)
  have ht_pos : 0 < t :=
    mul_pos (Real.rpow_pos_of_pos hβ_pos _) (Real.rpow_pos_of_pos hlog_pos _)
  let E_β : ℝ := β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4)
  have hEβ_pos : 0 < E_β :=
    mul_pos (Real.rpow_pos_of_pos hβ_pos _) (Real.rpow_pos_of_pos hlog_pos _)
  have htEβ : t * E_β = 1 := by
    dsimp only [t, E_β]
    have hb : β ^ ((1 : ℝ) / 48) * β ^ (-(1 : ℝ) / 48) = 1 := by
      rw [← Real.rpow_add hβ_pos]; norm_num
    have hl : (Real.log β) ^ (-(3 : ℝ) / 4) * (Real.log β) ^ ((3 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    calc
      (β ^ ((1 : ℝ) / 48) * (Real.log β) ^ (-(3 : ℝ) / 4)) *
          (β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4))
          = (β ^ ((1 : ℝ) / 48) * β ^ (-(1 : ℝ) / 48)) *
              ((Real.log β) ^ (-(3 : ℝ) / 4) * (Real.log β) ^ ((3 : ℝ) / 4)) := by ring
      _ = 1 := by rw [hb, hl, mul_one]
  have hinv_2t : 1 / (2 * t) = (1 / 2 : ℝ) * E_β := by
    field_simp [ne_of_gt ht_pos]
    linarith only [htEβ]
  have ht_ge_one : 1 ≤ t := by
    have hmul := mul_le_mul_of_nonneg_right ht_ge1
      (le_of_lt (Real.rpow_pos_of_pos hlog_pos (-(3 : ℝ) / 4)))
    have hl_inv : (Real.log β) ^ ((3 : ℝ) / 4) * (Real.log β) ^ (-(3 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    rw [hl_inv] at hmul
    exact hmul
  have hsum_sqrt : (∑ x ∈ S, Real.sqrt (E x)) ≤ t * B_tot + (S.card : ℝ) * ((1 / 2 : ℝ) * E_β) := by
    have h1 : (∑ x ∈ S, Real.sqrt (E x)) ≤ ∑ x ∈ S, ((t / 2) * E x + 1 / (2 * t)) :=
      Finset.sum_le_sum fun x _ => sqrt_le_linear_amgm (hE_nn x) ht_pos
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hinv_2t] at h1
    have h2 : (t / 2) * (∑ x ∈ S, E x) ≤ t * B_tot := by
      have hm := mul_le_mul_of_nonneg_left hsum_E_le (by positivity : 0 ≤ t / 2)
      linarith only [hm]
    linarith only [h1, h2]
  have hsum_univ :
      (∑ x ∈ S, Wick x) - 8 * (D + 1) ^ 2 * (∑ x ∈ S, Real.sqrt (E x)) -
        2 * (D + 1) ^ 2 * (∑ x ∈ S, E x) ≤ (S.card : ℝ) * C_torus := by
    have h1 := Finset.sum_le_sum hpt_univ
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h8_eq : (∑ x ∈ S, 8 * (D + 1) ^ 2 * Real.sqrt (E x)) =
        8 * (D + 1) ^ 2 * ∑ x ∈ S, Real.sqrt (E x) :=
      (Finset.mul_sum S (fun x => Real.sqrt (E x)) (8 * (D + 1) ^ 2)).symm
    have h2_eq : (∑ x ∈ S, 2 * (D + 1) ^ 2 * E x) =
        2 * (D + 1) ^ 2 * ∑ x ∈ S, E x :=
      (Finset.mul_sum S (fun x => E x) (2 * (D + 1) ^ 2)).symm
    linarith only [h1, h8_eq, h2_eq]
  have hwick_sum := sum_wick_boxMaxwellProj_ge (N := N) hm_pos hm_le r
  -- Divide by S.card > 0
  have hinv_b24 : (β ^ ((1 : ℝ) / 24))⁻¹ = β ^ (-(1 : ℝ) / 24) := by
    rw [neg_div, Real.rpow_neg (le_of_lt hβ_pos)]
  have hB_div_S : B_tot / (S.card : ℝ) ≤ 16 * C_B * β ^ (-(1 : ℝ) / 24) * Real.log β := by
    have h1 : B_tot / (S.card : ℝ) ≤ B_tot / (((n : ℝ) ^ 4) / 8) :=
      div_le_div_of_nonneg_left hBtot_nn (by positivity) hS_card_ge
    have h2 : B_tot / (((n : ℝ) ^ 4) / 8) = 8 * C_B * Real.log β / (n : ℝ) := by
      dsimp only [B_tot]
      field_simp [ne_of_gt hn_pos]
    have h3 : 8 * C_B * Real.log β / (n : ℝ) ≤
        8 * C_B * Real.log β / ((1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24)) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hβ_pos _)) hn_low
    have h4 : 8 * C_B * Real.log β / ((1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24)) =
        16 * C_B * β ^ (-(1 : ℝ) / 24) * Real.log β := by
      rw [div_eq_mul_inv, mul_inv, hinv_b24]
      ring
    exact le_trans h1 (by rwa [h2, ← h4])
  have htB_div_S : t * (B_tot / (S.card : ℝ)) ≤ 16 * C_B * E_β := by
    have hm := mul_le_mul_of_nonneg_left hB_div_S (le_of_lt ht_pos)
    have hpow_eq : t * (16 * C_B * β ^ (-(1 : ℝ) / 24) * Real.log β) =
        16 * C_B * β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((1 : ℝ) / 4) := by
      dsimp only [t]
      have hb : β ^ ((1 : ℝ) / 48) * β ^ (-(1 : ℝ) / 24) = β ^ (-(1 : ℝ) / 48) := by
        rw [← Real.rpow_add hβ_pos]; norm_num
      have hl : (Real.log β) ^ (-(3 : ℝ) / 4) * Real.log β = (Real.log β) ^ ((1 : ℝ) / 4) := by
        have hl1 : (Real.log β) ^ (-(3 : ℝ) / 4) * (Real.log β) ^ (1 : ℝ) =
            (Real.log β) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hlog_pos]; norm_num
        rwa [Real.rpow_one] at hl1
      calc
        (β ^ ((1 : ℝ) / 48) * (Real.log β) ^ (-(3 : ℝ) / 4)) *
            (16 * C_B * β ^ (-(1 : ℝ) / 24) * Real.log β)
            = 16 * C_B * (β ^ ((1 : ℝ) / 48) * β ^ (-(1 : ℝ) / 24)) *
                ((Real.log β) ^ (-(3 : ℝ) / 4) * Real.log β) := by ring
        _ = 16 * C_B * β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((1 : ℝ) / 4) := by rw [hb, hl]
    rw [hpow_eq] at hm
    have hlog_pow : (Real.log β) ^ ((1 : ℝ) / 4) ≤ (Real.log β) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hlog_gt1) (by norm_num)
    have hm2 := mul_le_mul_of_nonneg_left hlog_pow
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * C_B)
        (le_of_lt (Real.rpow_pos_of_pos hβ_pos (-(1 : ℝ) / 48))))
    have hmul_eq : (16 * C_B * β ^ (-(1 : ℝ) / 48)) * (Real.log β) ^ ((3 : ℝ) / 4) =
        16 * C_B * E_β := by dsimp only [E_β]; ring
    linarith only [hm, hm2, hmul_eq]
  have h2B_div_S : (2 * B_tot) / (S.card : ℝ) ≤ 32 * C_B * E_β := by
    have h1 : (2 * B_tot) / (S.card : ℝ) = 2 * (B_tot / (S.card : ℝ)) := by ring
    rw [h1]
    have h2 : B_tot / (S.card : ℝ) ≤ t * (B_tot / (S.card : ℝ)) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right ht_ge_one (div_nonneg hBtot_nn (le_of_lt hS_pos))
    linarith only [h2, htB_div_S]
  have hdef_div_S : (D * (16 * (n : ℝ) ^ 3 + 1)) / (S.card : ℝ) ≤ 272 * D * E_β := by
    have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
      exact_mod_cast this
    have h17 : 16 * (n : ℝ) ^ 3 + 1 ≤ 17 * (n : ℝ) ^ 3 := by linarith only [hn3_ge1]
    have h1 : (D * (16 * (n : ℝ) ^ 3 + 1)) / (S.card : ℝ) ≤
        (D * (17 * (n : ℝ) ^ 3)) / (((n : ℝ) ^ 4) / 8) := by
      refine le_trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h17 hD_nn) (le_of_lt hS_pos))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hS_card_ge)
    have h2 : (D * (17 * (n : ℝ) ^ 3)) / (((n : ℝ) ^ 4) / 8) = 136 * D / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]; ring
    have h3 : 136 * D / (n : ℝ) ≤ 136 * D / ((1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24)) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hβ_pos _)) hn_low
    have h4 : 136 * D / ((1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24)) = 272 * D * β ^ (-(1 : ℝ) / 24) := by
      rw [div_eq_mul_inv, mul_inv, hinv_b24]; ring
    have hb_le : β ^ (-(1 : ℝ) / 24) ≤ β ^ (-(1 : ℝ) / 48) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hβ_gt1) (by norm_num)
    have hl_ge1 : 1 ≤ (Real.log β) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow (le_of_lt hlog_gt1) (by norm_num)
    have h5 : β ^ (-(1 : ℝ) / 24) ≤ E_β := by
      dsimp only [E_β]
      calc
        β ^ (-(1 : ℝ) / 24) ≤ β ^ (-(1 : ℝ) / 48) * 1 := by rw [mul_one]; exact hb_le
        _ ≤ β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hl_ge1 (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
    calc
      (D * (16 * (n : ℝ) ^ 3 + 1)) / (S.card : ℝ)
          ≤ 272 * D * β ^ (-(1 : ℝ) / 24) := by
            rw [h2] at h1; rw [h4] at h3; exact le_trans h1 h3
      _ ≤ 272 * D * E_β := mul_le_mul_of_nonneg_left h5 (by positivity)
  -- Combine all averaged inequalities
  have hdiv_all :
      ((∑ x ∈ S, Wick x) - 8 * (D + 1) ^ 2 * (∑ x ∈ S, Real.sqrt (E x)) -
        2 * (D + 1) ^ 2 * (∑ x ∈ S, E x)) / (S.card : ℝ) ≤ C_torus := by
    rw [div_le_iff₀ hS_pos]
    linarith only [hsum_univ]
  have hwick_div :
      suNFreeMaxwellWickConst N / ((r : ℝ) ^ (8 : ℕ)) - 272 * D * E_β ≤
        (∑ x ∈ S, Wick x) / (S.card : ℝ) := by
    have hw1 : ((S.card : ℝ) * suNFreeMaxwellWickCovariance N r -
        D * (16 * (n : ℝ) ^ 3 + 1)) / (S.card : ℝ) ≤
        (∑ x ∈ S, Wick x) / (S.card : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hS_pos)
      dsimp only [S, Wick, D, p0_fn, pr_fn]
      rw [Finset.card_attach]
      exact hwick_sum
    have hw2 : ((S.card : ℝ) * suNFreeMaxwellWickCovariance N r -
        D * (16 * (n : ℝ) ^ 3 + 1)) / (S.card : ℝ) =
        suNFreeMaxwellWickCovariance N r - (D * (16 * (n : ℝ) ^ 3 + 1)) / (S.card : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hS_pos)]
    rw [hw2] at hw1
    have hfree := suNFreeMaxwellWickCovariance_ge_inv_r_pow_eight (N := N) hr1
    linarith only [hw1, hfree, hdef_div_S]
  have hsqrt_div :
      (∑ x ∈ S, Real.sqrt (E x)) / (S.card : ℝ) ≤ (16 * C_B + 1 / 2) * E_β := by
    have h1 := div_le_div_of_nonneg_right hsum_sqrt (le_of_lt hS_pos)
    have h2 : (t * B_tot + (S.card : ℝ) * ((1 / 2 : ℝ) * E_β)) / (S.card : ℝ) =
        t * (B_tot / (S.card : ℝ)) + (1 / 2 : ℝ) * E_β := by
      rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hS_pos)]
    rw [h2] at h1
    linarith only [h1, htB_div_S]
  have hE_div : (∑ x ∈ S, E x) / (S.card : ℝ) ≤ 32 * C_B * E_β :=
    le_trans (div_le_div_of_nonneg_right hsum_E_le (le_of_lt hS_pos)) h2B_div_S
  have hsplit_div :
      ((∑ x ∈ S, Wick x) - 8 * (D + 1) ^ 2 * (∑ x ∈ S, Real.sqrt (E x)) -
        2 * (D + 1) ^ 2 * (∑ x ∈ S, E x)) / (S.card : ℝ) =
      (∑ x ∈ S, Wick x) / (S.card : ℝ) -
        8 * (D + 1) ^ 2 * ((∑ x ∈ S, Real.sqrt (E x)) / (S.card : ℝ)) -
        2 * (D + 1) ^ 2 * ((∑ x ∈ S, E x) / (S.card : ℝ)) := by
    field_simp [ne_of_gt hS_pos]
  rw [hsplit_div] at hdiv_all
  have h8_term := mul_le_mul_of_nonneg_left hsqrt_div (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg (D + 1)))
  have h2_term := mul_le_mul_of_nonneg_left hE_div (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (D + 1)))
  have hextra : 0 ≤ E_β := le_of_lt hEβ_pos
  have hcomb :
      (272 * D + (D + 1) ^ 2 * (192 * C_B + 4) + 1) * E_β =
        272 * D * E_β + 8 * (D + 1) ^ 2 * ((16 * C_B + 1 / 2) * E_β) +
          2 * (D + 1) ^ 2 * (32 * C_B * E_β) + E_β := by
    ring
  have hgoal_eq :
      (272 * D + (D + 1) ^ 2 * (192 * C_B + 4) + 1) *
          β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4) =
        (272 * D + (D + 1) ^ 2 * (192 * C_B + 4) + 1) * E_β := by
    dsimp only [E_β]; ring
  rw [hgoal_eq]
  linarith only [hdiv_all, hwick_div, h8_term, h2_term, hcomb, hextra]

/-- A coupled tile in the exact periodic Wilson law. Every continuous test
of the entire vector of tile energies has the correct torus expectation.
The matrix approximation is an averaged squared error over all orientations. -/
structure WilsonTileCoupling (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (n : ℕ) (β C_B : ℝ) where
  hn : 1 ≤ n
  hL : ∀ ν, 2 * n ≤ L ν
  idx : TileIdx L n
  Ω : Type
  [meas : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  sample : Ω → (BoxNonTreeLink (tileSide L n idx) → SUN N)
  normal : Ω → (Fin (Fintype.card (BoxNonTreeLink (tileSide L n idx))) × Fin (N ^ 2 - 1) → ℝ)
  sample_meas : Measurable sample
  normal_mp : MeasurePreserving normal P (stdNormalPi _)
  error : (∑ p : BoxPlaquette (tileSide L n idx), (1 / (N : ℝ)) * ∫ ω,
    TruthMines.Core.LinearAlgebra.hsNormSq
      (boxPlaqScaledMat β _ (sample ω) p -
        boxLinearPlaqMat (tileSide_pos hn hL idx) p (normal ω)) ∂P) ≤
    C_B * (n : ℝ) ^ 3 * Real.log β
  joint : ∀ F : (BoxPlaquette (tileSide L n idx) → ℝ) → ℝ, Continuous F →
    (∫ ω, F (fun p => boxTilePlaqObs β _ p (sample ω)) ∂P) =
      wilsonExpectation N L β (fun U =>
        F (fun p => torusPlaqDefect β (inTilePlaquetteEquiv hn hL ⟨idx, p⟩).1 U))

attribute [instance] WilsonTileCoupling.meas WilsonTileCoupling.prob

/-- Existence of one coupled tile for each sufficiently large torus at weak
coupling, with a common surface-order error constant independent of all side lengths. -/
theorem exists_wilsonTileCoupling {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ C_B : ℝ, Real.exp 1 < β₀ ∧ 0 < C_B ∧
      ∀ {β : ℝ}, β₀ ≤ β → ∀ (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)],
        (∀ ν : Fin 4, 8 * ⌊β ^ ((1 : ℝ) / 24)⌋₊ + 8 ≤ L ν) →
        let n := ⌊β ^ ((1 : ℝ) / 24)⌋₊
        4 ≤ n ∧ (1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24) ≤ (n : ℝ) ∧
          16 * C_B * Real.log β ≤ (n : ℝ) ∧
          (Real.log β) ^ ((3 : ℝ) / 4) ≤ β ^ ((1 : ℝ) / 48) ∧
          Nonempty (WilsonTileCoupling N L n β C_B) := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  let M_kl : ℝ := 288 * D + 1030
  have hMkl_nn : 0 ≤ M_kl := by dsimp only [M_kl]; linarith only [hD_nn]
  let C_B : ℝ := 1050 * D + 20 * M_kl + 50
  have hCB_pos : 0 < C_B := by dsimp only [C_B, M_kl]; linarith only [hD_nn]
  obtain ⟨β₀_reg, r_chart, δ_chart, c_haar, C_jac, V_chart, Φ_inv, j_haar,
      hβ₀_reg, hr_pos, hr_le1, hδ_pos, hc_haar, hCjac_pos, hV_open, _h1_V,
      hΦ_cont, hj_cont, hball_V, hexp_inv, hV_inv, hj_bounds, h_one_chart, hreg⟩ :=
    exists_weakCoupling_tile_regime hN
  -- Additional small-o thresholds B_mean and B_t
  have hlim_mean : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 24)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 24 by norm_num)).tendsto_div_nhds_zero
  obtain ⟨B_mean, hB_mean⟩ := eventually_atTop.mp
    (hlim_mean.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (32 * C_B))))
  have hlim_t : Tendsto (fun x : ℝ => (Real.log x) ^ ((3 : ℝ) / 4) / x ^ ((1 : ℝ) / 48))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop ((3 : ℝ) / 4)
      (show (0 : ℝ) < 1 / 48 by norm_num)).tendsto_div_nhds_zero
  obtain ⟨B_t, hB_t⟩ := eventually_atTop.mp
    (hlim_t.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  let β₀ : ℝ := max (max β₀_reg ((60 : ℝ) ^ (24 : ℕ))) (max B_mean B_t)
  have hβ₀_gt : Real.exp 1 < β₀ :=
    lt_of_lt_of_le hβ₀_reg (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨β₀, C_B, hβ₀_gt, hCB_pos, fun {β} hβ L _ hL_big => ?_⟩
  have hβ_reg : β₀_reg ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ_60 : (60 : ℝ) ^ (24 : ℕ) ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ_mean : B_mean ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ_t : B_t ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hβ_e, hn4, hn_low, _hn_hi, h_tiny, h_surf_one, h_c4, h_c5, h_c6a, h_c6b, h_c7⟩ :=
    hreg hβ_reg
  rw [neg_mul] at h_tiny h_surf_one
  let n : ℕ := ⌊β ^ ((1 : ℝ) / 24)⌋₊
  have hn1 : 1 ≤ n := by omega
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hL : ∀ ν : Fin 4, 2 * n ≤ L ν := fun ν => by
    have hb := hL_big ν
    change 8 * n + 8 ≤ L ν at hb
    omega
  -- Check hn_Mkl, hn_CB, ht_ge1
  have hn_ge30 : (30 : ℝ) ≤ (n : ℝ) := by
    have h60_le : (60 : ℝ) ≤ β ^ ((1 : ℝ) / 24) := by
      have h1 : ((60 : ℝ) ^ (24 : ℕ)) ^ ((1 : ℝ) / 24) ≤ β ^ ((1 : ℝ) / 24) :=
        Real.rpow_le_rpow (by positivity) hβ_60 (by norm_num)
      have h2 : ((60 : ℝ) ^ (24 : ℕ)) ^ ((1 : ℝ) / 24) = 60 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [h2] at h1
    linarith only [hn_low, h60_le]
  have hn_Mkl : 8 * (M_kl + 1) ≤ tileGoodCoeff N * (n : ℝ) := by
    have hA_def : tileGoodCoeff N = 300 * D + 300 := rfl
    have h30 : 8 * (M_kl + 1) ≤ (300 * D + 300) * 30 := by
      dsimp only [M_kl]; linarith only [hD_nn]
    have hm := mul_le_mul_of_nonneg_left hn_ge30 (by linarith only [hD_nn] : 0 ≤ 300 * D + 300)
    rw [hA_def]
    linarith only [h30, hm]
  have hn_CB : 16 * C_B * Real.log β ≤ (n : ℝ) := by
    have hlt := le_of_lt (hB_mean β hβ_mean)
    have hb24_pos : 0 < β ^ ((1 : ℝ) / 24) := Real.rpow_pos_of_pos hβ_pos _
    rw [div_le_iff₀ hb24_pos] at hlt
    have hm := mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ 16 * C_B)
    have h1 : (16 * C_B) * ((1 / (32 * C_B)) * β ^ ((1 : ℝ) / 24)) =
        (1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24) := by
      field_simp [ne_of_gt hCB_pos]; ring
    rw [h1] at hm
    linarith only [hm, hn_low]
  have ht_ge1 : (Real.log β) ^ ((3 : ℝ) / 4) ≤ β ^ ((1 : ℝ) / 48) := by
    have hlt := le_of_lt (hB_t β hβ_t)
    have hb48_pos : 0 < β ^ ((1 : ℝ) / 48) := Real.rpow_pos_of_pos hβ_pos _
    rwa [div_le_one hb48_pos] at hlt
  -- Single-tile partition bounds across all tiles α : TileIdx L n
  have hj_nn : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 → 0 ≤ j_haar x :=
    fun x hx => le_trans (by norm_num) (hj_bounds x hx).1
  have h_tile_part : ∀ α : TileIdx L n,
      0 < boxTileSurfPartFn N (tileSide L n α) β ∧
      boxTilePartFn N (tileSide L n α) β ≤
        Real.exp ((256 * D + 6) * (n : ℝ) ^ 3 * Real.log β) *
          boxTileSurfPartFn N (tileSide L n α) β := by
    intro α
    have hm_α := tileSide_pos hn1 hL α
    have hm_le_α := tileSide_le_two_mul hn1 hL α
    obtain ⟨hCtile_pos, h_bridge⟩ :=
      tileHaar_gaussianBridge_exact hN (boxOrthonormalToNonTreeEquiv hm_α)
        (Real.sqrt_pos.mpr (div_pos hNr_pos hβ_pos)) hc_haar hV_open hj_cont hj_nn h_one_chart
    obtain ⟨hsurf_pos, hpart_le, _, _, _⟩ :=
      boxTile_partition_gaussian_bounds hN hm_α hm_le_α hn4 hβ_e hr_pos hr_le1 hδ_pos
        hCjac_pos hCtile_pos hV_open (Φ_inv := Φ_inv) hball_V hexp_inv hV_inv hj_bounds
        h_bridge h_tiny h_c4 h_c5 h_c6a h_c6b h_c7
    exact ⟨hsurf_pos, hpart_le⟩
  -- Torus partition ratio & good-tile selection
  have h_ratio := torusPartRatio_le hN hn4 hL hβ_e h_surf_one h_tile_part
  obtain ⟨α_star, r_m, hr_cont, hr_nn, hr_int1, hr_expect, hr_kl⟩ :=
    exists_goodTile_marginal_kl_le hN hn4 hL hβ_e h_ratio
  let m := tileSide L n α_star
  have hm_pos : ∀ ν, 1 ≤ m ν := tileSide_pos hn1 hL α_star
  have hm_le : ∀ ν, m ν ≤ 2 * n := tileSide_le_two_mul hn1 hL α_star
  obtain ⟨hCtiles_pos, h_bridge_s⟩ :=
    tileHaar_gaussianBridge_exact hN (boxOrthonormalToNonTreeEquiv hm_pos)
      (Real.sqrt_pos.mpr (div_pos hNr_pos hβ_pos)) hc_haar hV_open hj_cont hj_nn h_one_chart
  obtain ⟨Ω, instM, P, instP, π_V, π_Z, hπV_meas, _hπZ_meas, hπZ_mp, hπV_marg, hL2_sum⟩ :=
    exists_boxTile_l2Coupling_of_kl_le hN hm_pos hm_le hn4 hβ_e hr_pos hr_le1 hδ_pos
      hCjac_pos hCtiles_pos hV_open hΦ_cont hj_cont hball_V hexp_inv hV_inv hj_bounds
      h_bridge_s h_tiny h_c4 h_c5 h_c6a h_c6b h_c7 hr_cont hr_nn hr_int1 hMkl_nn hr_kl hn_Mkl
  let _ : MeasurableSpace Ω := instM
  have _ : IsProbabilityMeasure P := instP
  refine ⟨hn4, hn_low, hn_CB, ht_ge1, ⟨{
    hn := hn1
    hL := hL
    idx := α_star
    Ω := Ω
    meas := instM
    P := P
    prob := instP
    sample := π_V
    normal := π_Z
    sample_meas := hπV_meas
    normal_mp := hπZ_mp
    error := hL2_sum
    joint := ?_ }⟩⟩
  intro F hF
  let H := fun v : BoxNonTreeLink m → SUN N => F (fun p => boxTilePlaqObs β m p v)
  have hH : Continuous H := hF.comp (continuous_pi fun p => continuous_boxTilePlaqObs β m p)
  rw [hπV_marg (H := H) hH]
  symm
  refine hr_expect _ H (hF.comp (continuous_pi fun p => continuous_torusPlaqDefect β _))
    hH (fun g U => ?_) (fun V V_cross => ?_)
  · exact congrArg F (funext fun p => torusPlaqDefect_gaugeTransform β _ g U)
  · exact congrArg F (funext fun p =>
      torusPlaqDefect_inTile_assembleConfig_one β hn1 hL α_star p V V_cross)

/-- The first moments and axial connected second moment do not depend on
the position inside the tile. -/
theorem WilsonTileCoupling.axial_moments {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {n : ℕ} {β C_B : ℝ} (T : WilsonTileCoupling N L n β C_B)
    (hN1 : 1 ≤ N) (hβ_pos : 0 < β) (r : ℕ) :
    let m := tileSide L n T.idx
    let μ_B := wilsonExpectation N L β (torusPlaqDefect β (torusPlaq12 0))
    let C_torus := plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r
    let π_V := T.sample
    let P := T.P
    ∀ x : { y : BoxSite m // y ∈ boxAxialSites m r },
      let p0 := boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
      let pr := boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
        (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
      (∫ ω, boxTilePlaqObs β m p0 (π_V ω) ∂P) = μ_B ∧
      (∫ ω, boxTilePlaqObs β m pr (π_V ω) ∂P) = μ_B ∧
      C_torus =
        (∫ ω, boxTilePlaqObs β m p0 (π_V ω) * boxTilePlaqObs β m pr (π_V ω) ∂P) -
        (∫ ω, boxTilePlaqObs β m p0 (π_V ω) ∂P) *
          (∫ ω, boxTilePlaqObs β m pr (π_V ω) ∂P) := by
  intro m μ_B C_torus π_V P
  let α_star := T.idx
  have hn1 := T.hn
  have hL := T.hL
  intro x
  let p0 : BoxPlaquette m :=
    boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
  let pr : BoxPlaquette m :=
    boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
      (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
  let a : Site4D L := tileSiteEquiv hn1 hL ⟨α_star, x.1⟩
  let z_r : Site4D L := periodicLiftSite L (timeAxisSiteZ4 r)
  have ha_trans := plaquetteAxialCorrelator_eq_translated_torusPlaq12 hN1 (le_of_lt hβ_pos) r a
  have hp0_eq : (inTilePlaquetteEquiv hn1 hL ⟨α_star, p0⟩).1 = torusPlaq12 a := rfl
  have hzr_add : z_r + a =
      tileSiteEquiv hn1 hL
        ⟨α_star, Function.update x.1 0 ⟨(x.1 0 : ℕ) + r, (mem_boxAxialSites.mp x.2).1⟩⟩ := by
    funext ν
    rw [Pi.add_apply]
    by_cases hν : ν = 0
    · subst hν
      have hzr0 : z_r 0 = (r : ZMod (L 0)) := by
        dsimp only [z_r, periodicLiftSite, timeAxisSiteZ4]
        simp
      have ha_0 : a 0 = (((α_star 0 : ℕ) * n + (x.1 0 : ℕ) : ℕ) : ZMod (L 0)) := rfl
      have hrhs_0 : (tileSiteEquiv hn1 hL
          ⟨α_star, Function.update x.1 0 ⟨(x.1 0 : ℕ) + r, (mem_boxAxialSites.mp x.2).1⟩⟩) 0 =
          (((α_star 0 : ℕ) * n + ((x.1 0 : ℕ) + r) : ℕ) : ZMod (L 0)) := rfl
      rw [hzr0, ha_0, hrhs_0]
      have hnat : (α_star 0 : ℕ) * n + ((x.1 0 : ℕ) + r) =
          r + ((α_star 0 : ℕ) * n + (x.1 0 : ℕ)) := by omega
      have hcast : ((((α_star 0 : ℕ) * n + ((x.1 0 : ℕ) + r) : ℕ)) : ZMod (L 0)) =
          (((r + ((α_star 0 : ℕ) * n + (x.1 0 : ℕ)) : ℕ)) : ZMod (L 0)) :=
        congrArg Nat.cast hnat
      rw [hcast]
      simp [Nat.cast_add]
    · have hzrν : z_r ν = 0 := by
        dsimp only [z_r, periodicLiftSite, timeAxisSiteZ4]
        simp [hν]
      rw [hzrν, zero_add]
      exact congrArg (fun j : Fin (tileSide L n α_star ν) => tile1DEquiv hn1 (hL ν) ⟨α_star ν, j⟩)
        (Function.update_of_ne hν _ x.1).symm
  have hpr_eq : (inTilePlaquetteEquiv hn1 hL ⟨α_star, pr⟩).1 = torusPlaq12 (z_r + a) := by
    apply Subtype.ext
    rw [inTilePlaquetteEquiv_coe]
    dsimp only [pr, boxAxialPlaqR, torusPlaq12]
    rw [hzr_add]
  have heval_one : ∀ (p : BoxPlaquette m) (q : Plaquette4D L),
      (inTilePlaquetteEquiv hn1 hL ⟨α_star, p⟩).1 = q →
      (∫ ω, boxTilePlaqObs β m p (π_V ω) ∂P) =
        wilsonExpectation N L β (torusPlaqDefect β q) := by
    intro p q hpq
    rw [← hpq]
    exact T.joint (fun v => v p) (continuous_apply p)
  have heval_two :
      (∫ ω, boxTilePlaqObs β m p0 (π_V ω) * boxTilePlaqObs β m pr (π_V ω) ∂P) =
        wilsonExpectation N L β (fun U =>
          torusPlaqDefect β (torusPlaq12 a) U * torusPlaqDefect β (torusPlaq12 (z_r + a)) U) := by
    rw [← hp0_eq, ← hpr_eq]
    exact T.joint (fun v => v p0 * v pr) ((continuous_apply p0).mul (continuous_apply pr))
  have hm0 : (∫ ω, boxTilePlaqObs β m p0 (π_V ω) ∂P) = μ_B := by
    rw [heval_one p0 (torusPlaq12 a) hp0_eq]
    exact ha_trans.2.2.1
  have hmr : (∫ ω, boxTilePlaqObs β m pr (π_V ω) ∂P) = μ_B := by
    rw [heval_one pr (torusPlaq12 (z_r + a)) hpr_eq]
    exact ha_trans.2.2.2.1
  refine ⟨hm0, hmr, ?_⟩
  rw [heval_two, heval_one p0 (torusPlaq12 a) hp0_eq,
    heval_one pr (torusPlaq12 (z_r + a)) hpr_eq]
  exact ha_trans.2.2.2.2

/-- **Finite-Torus Weak-Coupling Mesoscopic Plaquette Covariance Lower Bound**:
For every `N ≥ 2`, there exist `β₀ > exp 1`, `c_cov > 0`, and `C_err > 0` such that for every
`β ≥ β₀`, every 4D periodic torus `L : Fin 4 → ℕ` (`[∀ ν, NeZero (L ν)]`) of side lengths
`L ν ≥ 8 * ⌊β ^ (1 / 24)⌋₊ + 8`, and every integer time separation `1 ≤ r` with
`4 * r ≤ ⌊β ^ (1 / 24)⌋₊`, the connected `(1, 2)`-plaquette axial correlator satisfies
`c_cov / r⁸ - C_err * β ^ (-1 / 48) * (log β) ^ (3 / 4) ≤ C_{N, L, β}(r)`. -/
theorem wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₀ c_cov C_err : ℝ),
      Real.exp 1 < β₀ ∧ 0 < c_cov ∧ 0 < C_err ∧
      ∀ {β : ℝ}, β₀ ≤ β →
        ∀ (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)],
          (∀ ν : Fin 4, 8 * ⌊β ^ ((1 : ℝ) / 24)⌋₊ + 8 ≤ L ν) →
          ∀ {r : ℕ}, 1 ≤ r → 4 * r ≤ ⌊β ^ ((1 : ℝ) / 24)⌋₊ →
            c_cov / ((r : ℝ) ^ (8 : ℕ)) -
                C_err * β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4) ≤
              plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨β₀, C_B, hβ₀_gt, hCB_pos, hcouple⟩ := exists_wilsonTileCoupling hN
  let c_cov : ℝ := suNFreeMaxwellWickConst N
  have hc_cov : 0 < c_cov := suNFreeMaxwellWickConst_pos hN
  let C_err : ℝ := 272 * D + (D + 1) ^ 2 * (192 * C_B + 4) + 1
  have hC_err : 0 < C_err := by positivity
  refine ⟨β₀, c_cov, C_err, hβ₀_gt, hc_cov, hC_err,
    fun {β} hβ L _ hL_big {r} hr1 hr4 => ?_⟩
  obtain ⟨hn4, hn_low, hn_CB, ht_ge1, ⟨T⟩⟩ := hcouple hβ L hL_big
  have hβ_e := lt_of_lt_of_le hβ₀_gt hβ
  have hβ_pos := (Real.exp_pos 1).trans hβ_e
  have hm_pos := tileSide_pos T.hn T.hL T.idx
  have hm_ge := tileSide_ge T.hn T.hL T.idx
  have hm_le := tileSide_le_two_mul T.hn T.hL T.idx
  have h0_trans := plaquetteAxialCorrelator_eq_translated_torusPlaq12
    (N := N) hN1 (le_of_lt hβ_pos) r (0 : Site4D L)
  refine singleTile_axialCorrelator_lowerBound hN hm_pos hm_ge hm_le hn4 hr1 hr4 hβ_e
    hn_low hCB_pos hn_CB ht_ge1 T.sample_meas T.normal_mp.measurable T.normal_mp T.error
    h0_trans.1 h0_trans.2.1 (T.axial_moments hN1 hβ_pos r)

end TruthMines.YangMills4DPlaquetteCorrelationLength
