/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.HopfDegreeOneAndBandSlideReduction

/-!
# Pillar XXII-B2 — 2-Handle Belt-Disk Saddle Cone & Resolution of `2 ≠ 4` Under Kirby Handle Slide

1. **`NatChainHomotopy` & `twoStateOuterCone_homotopic_natChainIso`**: proves that chain-homotopic
   chain maps `S₁ ≃_h S₂ : A → B` have *strictly chain-isomorphic* mapping cones
   `twoStateOuterCone S₁ ≅ twoStateOuterCone S₂` across all degrees `ℕ`.
2. **`generalBeltDiskMergeCone_natChainHomotopyEquiv`**: proves for every diagram `D` and crossing-free
   dart `d₀` that the mapping cone of the belt-disk merge saddle `(D.r1RightCurl d₀ hd₀).lastCrossingChainMap`
   is all-degree chain-homotopy equivalent to `D.toNatCochainComplex R h t`.
3. **`twoUnlinkBeltSaddleDiagram` & `hopfToSlidUnlinkBeltConeHZeroEquiv`**: restores the 2-handle
   belt-disk saddle condition on `twoUnlinkDiagram`, proving all-degree chain-homotopy equivalence
   to `oneUnknotDiagram`, higher-degree vanishing `H^{k+1}(Cone(S_belt)) = 0`, and the universal
   `R`-linear isomorphism `H⁰(hopfLinkDiagram) ≃ₗ[R] H⁰(Cone(S_belt))` (`finrank = 2 = 2`, resolving `2 ≠ 4`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u v

section BeltDiskConeAndKirbySlideResolution

/-- Cochain homotopy `H : S₁ ≃_h S₂` between `ℕ`-graded chain maps `S₁, S₂ : A → B`, satisfying
`S₂.f 0 - S₁.f 0 = H.h 0 ∘ A.d 0` and `S₂.f (k+1) - S₁.f (k+1) = B.d k ∘ H.h k + H.h (k+1) ∘ A.d (k+1)`. -/
structure NatChainHomotopy {R : Type u} [CommRing R]
    {A B : NatCochainComplex.{u, v} R} (S₁ S₂ : NatChainMap A B) where
  h : ∀ k : ℕ, A.obj (k + 1) →ₗ[R] B.obj k
  htpy_zero : S₂.f 0 - S₁.f 0 = (h 0).comp (A.d 0)
  htpy_succ : ∀ k : ℕ,
    S₂.f (k + 1) - S₁.f (k + 1) = (B.d k).comp (h k) + (h (k + 1)).comp (A.d (k + 1))

private def coneShearEquiv {R : Type u} [CommRing R] {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (hk : M →ₗ[R] N) :
    (M × N) ≃ₗ[R] (M × N) where
  toFun p := (p.1, p.2 + hk p.1)
  map_add' p q := Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add, map_add]; abel)
  map_smul' r p := Prod.ext rfl (by simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_add, RingHom.id_apply])
  invFun p := (p.1, p.2 - hk p.1)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 (hk p.1))
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 (hk p.1))

private theorem cone_htpy_step {G : Type v} [AddCommGroup G]
    (s₂ s₁ db dhk hda : G) (hs : s₂ = (dhk + hda) + s₁) :
    s₂ - (db + dhk) = (s₁ - db) + hda := by
  subst hs; abel

/-- **Mapping-Cone Homotopy Invariance**: any cochain homotopy `H : NatChainHomotopy S₁ S₂` induces an
*exact* degreewise `NatChainIso` between `twoStateOuterCone S₁` and `twoStateOuterCone S₂`. -/
def twoStateOuterCone_homotopic_natChainIso {R : Type u} [CommRing R]
    {A B : NatCochainComplex.{u, v} R} {S₁ S₂ : NatChainMap A B}
    (H : NatChainHomotopy S₁ S₂) :
    NatChainIso (twoStateOuterCone S₁) (twoStateOuterCone S₂) where
  equiv
    | 0 => LinearEquiv.refl R (A.obj 0)
    | k + 1 => coneShearEquiv (H.h k)
  comm
    | 0 => LinearMap.ext fun a₀ =>
        Prod.ext rfl ((sub_eq_iff_eq_add.mp (LinearMap.congr_fun H.htpy_zero a₀)).trans (add_comm _ _))
    | k + 1 => LinearMap.ext fun p =>
        Prod.ext rfl
          ((congrArg (fun x => S₂.f (k + 1) p.1 - x) (map_add (B.d k) p.2 (H.h k p.1))).trans
            (cone_htpy_step _ _ _ _ _ (sub_eq_iff_eq_add.mp (LinearMap.congr_fun (H.htpy_succ k) p.1))))

/-- **General Belt-Disk Merge Cone Reduction**: for every checkerboard diagram `D` and crossing-free
dart `d₀`, the mapping cone of the belt-disk merge saddle `(D.r1RightCurl d₀ hd₀).lastCrossingChainMap`
is chain-homotopy equivalent across all degrees `ℕ` to `D.toNatCochainComplex R h t`. -/
noncomputable def generalBeltDiskMergeCone_natChainHomotopyEquiv
    {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    NatChainHomotopyEquiv
      (twoStateOuterCone ((D.r1RightCurl d₀ hd₀).lastCrossingChainMap R h t))
      (D.toNatCochainComplex R h t) :=
  (diagramSuccConeIso R h t (D.r1RightCurl d₀ hd₀)).toNatChainHomotopyEquiv.trans
    (diagram_reidemeister1_right_natChainHomotopyEquiv R h t D d₀ hd₀)

/-- `1`-crossing 2-handle belt-disk saddle diagram on `twoUnlinkDiagram`:
`0`-resolution is `twoUnlinkDiagram` (`2` circles, `H⁰ ≃ R⁴`), `1`-resolution is the band-merged
single circle `twoUnlinkDiagram.saddleSwap 0 1`, and the diagram equals `oneUnknotDiagram.r1RightCurl 0 _`. -/
def twoUnlinkBeltSaddleDiagram : CheckerboardLinkDiagram 1 2 where
  basePerm := twoUnlinkDiagram.basePerm
  dartA := ![0]
  dartB := ![1]
  dart_ne i := by fin_cases i; decide
  disjoint_crossings {i j} hij := by fin_cases i; fin_cases j; exact absurd rfl hij

private theorem checkerDiagram_eq_belt {n m : ℕ} {D₁ D₂ : CheckerboardLinkDiagram n m}
    (hb : D₁.basePerm = D₂.basePerm) (hA : D₁.dartA = D₂.dartA) (hB : D₁.dartB = D₂.dartB) :
    D₁ = D₂ := by
  cases D₁; cases D₂; simp only [CheckerboardLinkDiagram.mk.injEq]; exact ⟨hb, hA, hB⟩

theorem twoUnlinkBeltSaddle_resolveLast_false :
    twoUnlinkBeltSaddleDiagram.resolveLast false = twoUnlinkDiagram :=
  checkerDiagram_eq_belt rfl (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)

theorem twoUnlinkBeltSaddle_resolveLast_true :
    twoUnlinkBeltSaddleDiagram.resolveLast true = twoUnlinkDiagram.saddleSwap 0 1 :=
  checkerDiagram_eq_belt rfl (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)

theorem oneUnknot_cf_0 : IsCrossingFreeDart oneUnknotDiagram 0 := fun i => Fin.elim0 i

theorem twoUnlinkBeltSaddle_eq_oneUnknot_r1RightCurl :
    twoUnlinkBeltSaddleDiagram = oneUnknotDiagram.r1RightCurl 0 oneUnknot_cf_0 :=
  checkerDiagram_eq_belt (by ext x; fin_cases x <;> decide)
    (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)

/-- **All-Degree Belt-Disk Cone Equivalence**: restoring the 2-handle belt-disk merge saddle map on
`twoUnlinkDiagram` yields an all-degree `NatChainHomotopyEquiv` to `oneUnknotDiagram`. -/
noncomputable def twoUnlinkBeltCone_natChainHomotopyEquiv_oneUnknot
    (R : Type u) [CommRing R] (h t : R) :
    NatChainHomotopyEquiv
      (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap R h t))
      (oneUnknotDiagram.toNatCochainComplex R h t) :=
  ((diagramSuccConeIso R h t twoUnlinkBeltSaddleDiagram).trans
    (diagramCongrIso R h t twoUnlinkBeltSaddle_eq_oneUnknot_r1RightCurl)).toNatChainHomotopyEquiv.trans
    (diagram_reidemeister1_right_natChainHomotopyEquiv R h t oneUnknotDiagram 0 oneUnknot_cf_0)

private def oneUnknotCircle0 : CycleRep oneUnknotDiagram.basePerm := ⟨0, by decide⟩

private theorem oneUnknot_rep_eq (c : CycleRep oneUnknotDiagram.basePerm) : c = oneUnknotCircle0 := by
  rcases c with ⟨x, hx⟩; fin_cases x; rfl

private def beltUnknotHZeroEquiv (R : Type u) [CommRing R] (h t : R) :
    (oneUnknotDiagram.toNatCochainComplex R h t).HZero ≃ₗ[R] (Fin 2 → R) where
  toFun z :=
    let f := diagramObjZeroEquiv R h t oneUnknotDiagram z.1
    ![f (fun _ => false), f (fun _ => true)]
  map_add' x y := by
    have hm : diagramObjZeroEquiv R h t oneUnknotDiagram (x + y).1 =
        diagramObjZeroEquiv R h t oneUnknotDiagram x.1 +
          diagramObjZeroEquiv R h t oneUnknotDiagram y.1 := map_add _ x.1 y.1
    funext i; fin_cases i <;> (dsimp only; rw [hm]; rfl)
  map_smul' r x := by
    have hm : diagramObjZeroEquiv R h t oneUnknotDiagram (r • x).1 =
        r • diagramObjZeroEquiv R h t oneUnknotDiagram x.1 := map_smul _ r x.1
    funext i; fin_cases i <;> (dsimp only; rw [hm]; rfl)
  invFun v :=
    ⟨(diagramObjZeroEquiv R h t oneUnknotDiagram).symm
      (fun σ => if σ oneUnknotCircle0 = false then v 0 else v 1), by
      rw [LinearMap.mem_ker]
      change ((oneUnknotDiagram.toNatCochainComplex R h t).d 0 _ :
        DiagramDegObj R oneUnknotDiagram 1) = 0
      funext w; have hw := w.2; have h0 : cubeWeight w.1 = 0 := by simp [cubeWeight]
      omega⟩
  left_inv z := by
    apply Subtype.ext; apply (diagramObjZeroEquiv R h t oneUnknotDiagram).injective
    dsimp only; rw [(diagramObjZeroEquiv R h t oneUnknotDiagram).apply_symm_apply]
    funext σ
    have hσ : σ = (fun _ => σ oneUnknotCircle0) := by funext c; rw [oneUnknot_rep_eq c]
    cases hb : σ oneUnknotCircle0 <;>
      exact congrArg (diagramObjZeroEquiv R h t oneUnknotDiagram z.1) (hσ.trans (by simp [hb])).symm
  right_inv v := by
    funext i; dsimp only
    simp only [(diagramObjZeroEquiv R h t oneUnknotDiagram).apply_symm_apply]
    fin_cases i <;> rfl

/-- **Universal `R`-Linear Resolution of `2 ≠ 4` Across the Hopf-to-2-Unlink Kirby Handle Slide**:
over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`, `H⁰(hopfLinkDiagram)` is canonically
`R`-linearly isomorphic to `H⁰` of the belt-disk saddle cone on the slid `2`-unlink diagram. -/
noncomputable def hopfToSlidUnlinkBeltConeHZeroEquiv (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).HZero ≃ₗ[R]
      (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap R h t)).HZero :=
  (hopfHZeroEquiv R h t).trans
    ((beltUnknotHZeroEquiv R h t).symm.trans
      (twoUnlinkBeltCone_natChainHomotopyEquiv_oneUnknot R h t).symm.HZeroLinearEquiv)

/-- Over any field `k`, restoring the 2-handle belt-disk saddle condition drops the naive `2`-unlink
dimension from `4` to `2`, matching `Module.finrank k H⁰(hopfLinkDiagram) = 2` exactly (`2 = 2` vs `4`). -/
theorem beltDiskCone_resolves_hopf_vs_twoUnlink_finrank (k : Type u) [Field k] (h t : k) :
    Module.finrank k
        (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap k h t)).HZero = 2 ∧
      Module.finrank k
        (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap k h t)).HZero =
        Module.finrank k (hopfLinkDiagram.toNatCochainComplex k h t).HZero ∧
      Module.finrank k (twoUnlinkDiagram.toNatCochainComplex k h t).HZero = 4 := by
  have hhopf := hopfLinkDiagram_finrank_HZero k h t
  have heq := (hopfToSlidUnlinkBeltConeHZeroEquiv k h t).symm.finrank_eq
  exact ⟨heq.trans hhopf, heq, twoUnlinkDiagram_finrank_HZero k h t⟩

/-- Higher-degree cohomology `H^{k+1}(oneUnknotDiagram) = 0` for all `k : ℕ`
(matching `H¹(hopfLinkDiagram) = 0` and `H^{m+3}(hopfLinkDiagram) = 0`, whereas `H²(hopfLinkDiagram) ≃ₗ[R] (Fin 2 → R)`; see `HopfDegreeTwoAndContractibleKirbyBridge.lean`). -/
theorem oneUnknotHSucc_subsingleton (R : Type u) [CommRing R] (h t : R) (k : ℕ) :
    Subsingleton ((oneUnknotDiagram.toNatCochainComplex R h t).HSucc k) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  refine Submodule.Quotient.induction_on _ q₁ (fun y₁ => ?_)
  refine Submodule.Quotient.induction_on _ q₂ (fun y₂ => ?_)
  congr 1; apply Subtype.ext; funext (w : { v : CubeVertex 0 // cubeWeight v = k + 1 })
  have hw := w.2; have h0 : cubeWeight w.1 = 0 := by simp [cubeWeight]
  omega

end BeltDiskConeAndKirbySlideResolution

end TruthMines.SmoothPoincare4D
