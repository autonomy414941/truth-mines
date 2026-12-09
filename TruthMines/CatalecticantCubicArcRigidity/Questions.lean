import TruthMines.Frontier
import TruthMines.CatalecticantCubicArcRigidity.FrobeniusBidegreeObstructions
import TruthMines.CatalecticantCubicArcRigidity.FivefoldBoundsAndSharpness

set_option autoImplicit false

/-!
# Catalecticant Cubic First-Order Hasse-Jet Rigidity on Projective Arcs

Frontier theorems and open converse for homogeneous cubics vanishing together with all first
partial derivatives (`CubicHasseJetNullspace v`) along projective `m`-arcs `v` (`IsArc v`, general
linear position) over arbitrary fields:

* **Relation to Alexander–Hirschowitz double-point interpolation** (Alexander–Hirschowitz,
  *J. Algebraic Geom.* 4 (1995), 201–222; Brambilla–Ottaviani, *J. Pure Appl. Algebra* 212 (2008),
  1229–1251, `arXiv:math/0701409`): in characteristic `0`, *Zariski-general* point sets have the
  expected cubic double-point dimension except at `(r = 4, d = 3, m = 7)` (the secant cubic
  `σ₂(C₄)` of the unique rational normal quartic through `7` points), vanishing generically for
  `m ≥ 8` in `PG(4)` and `m ≥ 10` in `PG(5)`. Here we classify *all* projective `m`-arcs (`IsArc`)
  over arbitrary fields without Zariski-genericity or characteristic-`0` hypotheses: in `PG(4, F)`
  with `(2 : F) ≠ 0` and `m ≥ 8`, `dim_F = 1 ↔ LiesOnProjectiveNRC v`
  (`ThreefoldAndFourfoldCubicJetRigidity`); in `PG(5, F)` of arbitrary characteristic and `m ≥ 10`,
  `dim_F ≤ 4` uniformly with `dim_F = 4` on every normal rational quintic arc
  (`FivefoldCubicJetExactCapAndNineArcSharpness`).
* **Relation to Castelnuovo's rational normal curve thresholds and Veronese / Cayley–Bacharach
  geometry** (Castelnuovo 1889; Griffiths–Harris, *Principles of Algebraic Geometry*, p. 531;
  Chern–Griffiths 1978, Lemma 1.4; Harris, *Algebraic Geometry: A First Course*, Lectures 1 & 9):
  in `PG(r, F)`, every `(r + 3)`-arc lies on a unique NRC whereas Castelnuovo's quadric-intersection
  criterion requires `m ≥ 2r + 3` points (`11` in `PG(4, F)`, `13` in `PG(5, F)`; `2r + 1` is only
  the degree-`2` Hilbert function `h_{C_r}(2)`). Thus `m = 8 = r + 4 = 2r` in `PG(4, F)` sits right
  at the minimum non-trivial arc size, three points below Castelnuovo's `2r + 3 = 11` threshold. In
  `PG(5, F)` at `m = 9 = r + 4`, nine Cayley–Bacharach base points of a plane cubic pencil embedded
  via the Veronese surface `ν₂(P²) ⊂ P⁵` in general linear position over `ZMod 19` carry a
  `4`-dimensional space of singular cubics (`Sym²` of the pencil plus the `3 × 3` symmetric secant
  determinant of `ν₂(P²)`) without lying on a normal rational quintic, proving sharpness of
  `m ≥ 10 = 2r` (three points below `2r + 3 = 13`).
* **Relation to MDS conjecture and Chowdhury–Fan arc matrices** (Ball 2012; Chowdhury,
  *Electron. J. Combin.* 23(4) (2016), #P4.22, `arXiv:1511.03623`; Fan 2026, `arXiv:2610.03740`):
  at `(b, e, m) = (4, 1, 8)`, Chowdhury's matrix `M_v^{↑1}` loses Fan's full-row-rank property on
  NRC `8`-arcs in characteristic `3`, while in characteristics `≠ 2, 3` it has full row rank on
  *every* `8`-arc and thus cannot separate NRC from non-NRC `8`-arcs; `CubicHasseJetNullspace v`
  separates NRC `m`-arcs (`m ≥ 8`) uniformly across all characteristics `≠ 2`.
-/

open MvPolynomial TruthMines.ArcMatrix

namespace TruthMines.CatalecticantCubicArcRigidity

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Complete Catalecticant cubic first-order Hasse-jet vanishing on projective arcs in `PG(3, F)`
(`m ≥ 5`, characteristic-free) and biconditional normal rational curve rigidity in `PG(4, F)`
(`m ≥ 8`, `(2 : F) ≠ 0`, at the minimum non-trivial arc size `r + 4 = 8` and three points below
Castelnuovo's eleven-point `2r + 3 = 11` quadric-intersection threshold). -/
@[open_question, search_keys "Catalecticant cubic" "normal rational curve" "Castelnuovo lemma"
  "projective arc rigidity"]
def ThreefoldAndFourfoldCubicJetRigidity : Prop :=
  (∀ (F : Type) [Field F] (m : ℕ), 5 ≤ m →
    ∀ v : Matrix (Fin m) (Fin 4) F, IsArc v →
      Module.finrank F (CubicHasseJetNullspace v) = 0) ∧
  (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
    ∀ (m : ℕ), 8 ≤ m →
      ∀ v : Matrix (Fin m) (Fin 5) F, IsArc v →
        Module.finrank F (CubicHasseJetNullspace v) ≤ 1 ∧
        (Module.finrank F (CubicHasseJetNullspace v) = 1 ↔ LiesOnProjectiveNRC v))

theorem threefoldAndFourfoldCubicJetRigidity_proved :
    ThreefoldAndFourfoldCubicJetRigidity := by
  refine ⟨fun F _ m hm v hv => ?_, fun F _ htwo m hm v hv => ?_⟩
  · exact cubicHasseJetNullspace_threefold_finrank_eq_zero hm
      ((isProjectiveArc_iff_isArc (by omega) v).mpr hv)
  · have hv' : IsProjectiveArc v := (isProjectiveArc_iff_isArc (by omega) v).mpr hv
    exact ⟨cubicHasseJet_fourfold_finrank_le_one htwo (by omega) hv',
           cubicHasseJet_fourfold_finrank_eq_one_iff htwo hm hv'⟩

/-- Characteristic-free `PG(5, F)` Catalecticant cubic first-order Hasse-jet dimension cap
(`finrank ≤ 4` for `m ≥ 10`), exact normal rational curve nullity (`finrank = 4`), and sharp
nine-arc Veronese Cayley–Bacharach counterexample over `ZMod 19`. -/
@[open_question, search_keys "Catalecticant cubic" "Veronese surface" "Cayley-Bacharach"
  "normal rational quintic"]
def FivefoldCubicJetExactCapAndNineArcSharpness : Prop :=
  (∀ (F : Type) [Field F] (m : ℕ), 10 ≤ m →
    ∀ v : Matrix (Fin m) (Fin 6) F, IsArc v →
      Module.finrank F (CubicHasseJetNullspace v) ≤ 4 ∧
      (LiesOnProjectiveNRC v → Module.finrank F (CubicHasseJetNullspace v) = 4)) ∧
  (∃ v : Matrix (Fin 9) (Fin 6) (ZMod 19),
    IsArc v ∧
    4 ≤ Module.finrank (ZMod 19) (CubicHasseJetNullspace v) ∧
    ¬ LiesOnProjectiveNRC v)

theorem fivefoldCubicJetExactCapAndNineArcSharpness_proved :
    FivefoldCubicJetExactCapAndNineArcSharpness := by
  refine ⟨fun F _ m hm v hv => ?_, ?_⟩
  · have hv' : IsProjectiveArc v := (isProjectiveArc_iff_isArc (by omega) v).mpr hv
    exact ⟨cubicHasseJet_fivefold_finrank_le_four hm hv',
           cubicHasseJet_fivefold_nrc_finrank_eq_four hm hv'⟩
  · rcases exists_fivefold_nine_arc_finrank_ge_four_not_nrc with ⟨v, hv, hrk, hnot⟩
    exact ⟨v, (isProjectiveArc_iff_isArc (by decide) v).mp hv, hrk, hnot⟩

/-- Fivefold-to-fourfold projection-kernel normal rational curve descent: over every field `F`
with `(2 : F) ≠ 0`, a nonzero `X_5`-independent cubic in `CubicHasseJetNullspace v` on an
`(m + 1)`-arc (`m ≥ 8`) normalized at `v_5 = e_5` forces the projected `m`-arc in `PG(4, F)` to
lie on a normal rational curve. -/
@[open_question, search_keys "Catalecticant cubic" "projection from a point"
  "normal rational curve" "PG(5)"]
def FivefoldProjectionKernelNrcDescent : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
    ∀ (m : ℕ) (hm : 8 ≤ m) (v : Matrix (Fin (m + 1)) (Fin 6) F),
      IsArc v →
      v ⟨5, by omega⟩ = Pi.single 5 1 →
      (∃ P ∈ CubicHasseJetNullspace v, P ≠ 0 ∧ pderiv (5 : Fin 6) P = 0) →
      LiesOnProjectiveNRC (projectedArcFromFinalVertex v (by omega))

theorem fivefoldProjectionKernelNrcDescent_proved :
    FivefoldProjectionKernelNrcDescent := by
  intro F _ htwo m hm v hv hvertex ⟨_, hP, hP_nz, hpd⟩
  exact fivefold_finalDeriv_kernel_implies_projected_nrc htwo hm
    ((isProjectiveArc_iff_isArc (by omega) v).mpr hv) hvertex hP hP_nz hpd

/-- Open converse in `PG(5, F)` three points below Castelnuovo's thirteen-point (`2r + 3 = 13`)
quadric-intersection threshold: over every field `F` with `(2 : F) ≠ 0`, does attaining the maximal
Catalecticant cubic first-order Hasse-jet nullity `finrank = 4` on a projective `m`-arc (`m ≥ 10`)
in `PG(5, F)` conversely force the arc to lie on a normal rational curve? -/
@[open_question, search_keys "Catalecticant cubic" "normal rational quintic"
  "secant variety of cubics" "projective ten-arc"]
def FivefoldTenArcCubicJetRigidityConverse : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
    ∀ (m : ℕ), 10 ≤ m →
      ∀ v : Matrix (Fin m) (Fin 6) F, IsArc v →
        Module.finrank F (CubicHasseJetNullspace v) = 4 →
        LiesOnProjectiveNRC v

end TruthMines.CatalecticantCubicArcRigidity
