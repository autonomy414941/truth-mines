import TruthMines.Frontier
import TruthMines.CatalecticantCubicArcRigidity.FrobeniusBidegreeObstructions
import TruthMines.CatalecticantCubicArcRigidity.FivefoldBoundsAndSharpness

set_option autoImplicit false

/-!
# Catalecticant Cubic Hasse-Jet Rigidity and Frobenius-Bidegree Obstructions on Projective Arcs
-/

open MvPolynomial TruthMines.ArcMatrix

namespace TruthMines.CatalecticantCubicArcRigidity

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- First-order Hasse-jet collapse for Frobenius-bidegree `(1, d₁)` forms in positive
characteristic together with the universal bidegree-`(2, 2)` Frobenius-curve syzygy. -/
@[open_question, search_keys "Stepanov method" "Frobenius bidegree" "Hasse derivative" "MDS conjecture"]
def FrobeniusBidegreeJetCollapseAndCurveSyzygy : Prop :=
  (∀ (F : Type) [Field F] (k p : ℕ) [CharP F p], 0 < p →
    ∀ (Q : Fin k → MvPolynomial (Fin k) F) (G : Set (Fin k → F)),
      (∀ v ∈ G, eval v (frobeniusBidegreeLinearForm p Q) = 0 ∧
        ∀ i : Fin k, eval v (pderiv i (frobeniusBidegreeLinearForm p Q)) = 0) ↔
      (∀ i : Fin k, ∀ v ∈ G, eval v (Q i) = 0)) ∧
  (∀ (R : Type) [CommRing R] (p k : ℕ) (t : R),
    eval (frobeniusCurvePoint p k t) (frobeniusCurveBidegreeTwoForm (R := R) p k) = 0 ∧
    ∀ j : Fin (k + 3),
      eval (frobeniusCurvePoint p k t)
        (pderiv j (frobeniusCurveBidegreeTwoForm (R := R) p k)) = 0)

theorem frobeniusBidegreeJetCollapseAndCurveSyzygy_proved :
    FrobeniusBidegreeJetCollapseAndCurveSyzygy :=
  ⟨fun _ _ _ p _ hp Q G => frobeniusBidegreeLinear_jet_vanish_iff p hp Q G,
   fun _ _ p k t => frobeniusCurveBidegreeTwo_jet_vanish p k t⟩

/-- Complete Catalecticant cubic first-order Hasse-jet vanishing on projective arcs in `PG(3, F)`
(`m ≥ 5`, characteristic-free) and biconditional normal rational curve rigidity in `PG(4, F)`
(`m ≥ 8`, `(2 : F) ≠ 0`, one point below Castelnuovo's nine-point quadric threshold). -/
@[open_question, search_keys "Catalecticant cubic" "normal rational curve" "Castelnuovo lemma" "projective arc rigidity"]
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
@[open_question, search_keys "Catalecticant cubic" "Veronese surface" "Cayley-Bacharach" "normal rational quintic"]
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
@[open_question, search_keys "Catalecticant cubic" "projection from a point" "normal rational curve" "PG(5)"]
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

/-- Open converse in `PG(5, F)` one point below Castelnuovo's eleven-point quadric threshold:
over every field `F` with `(2 : F) ≠ 0`, does attaining the maximal Catalecticant cubic
first-order Hasse-jet nullity `finrank = 4` on a projective `m`-arc (`m ≥ 10`) in `PG(5, F)`
conversely force the arc to lie on a normal rational curve? -/
@[open_question, search_keys "Catalecticant cubic" "normal rational quintic" "secant variety of cubics" "projective ten-arc"]
def FivefoldTenArcCubicJetRigidityConverse : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
    ∀ (m : ℕ), 10 ≤ m →
      ∀ v : Matrix (Fin m) (Fin 6) F, IsArc v →
        Module.finrank F (CubicHasseJetNullspace v) = 4 →
        LiesOnProjectiveNRC v

end TruthMines.CatalecticantCubicArcRigidity
