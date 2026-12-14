/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.TorusNeckCuttingAndPlanarDiagramCompiler

/-!
# General `n`-Crossing Diagram-Level Reidemeister I, II, and III Chain-Homotopy Equivalences on `CheckerboardLinkDiagram`

This twenty-first pillar module (Part A) proves two-sided `R`-linear chain-homotopy equivalences
(`NatChainHomotopyEquiv`) under Reidemeister moves I, II, and III **directly on the general
`n`-crossing planar link diagram-to-hypercube compiler `CheckerboardLinkDiagram.toNatCochainComplex`**
over *every* commutative ring `R` and arbitrary deformed Bar-Natan Frobenius parameters `h, t : R`:

1. **Hypercube Last-Crossing Mapping-Cone Factorization (`diagramSuccConeIso`), Dart Subdivision
   (`subdivideDart_natChainIso`), and Isolated-Circle Delooping (`addIsolatedCircle_delooping_natChainIso`)**:
   * Factors any `(n + 1)`-crossing `D : CheckerboardLinkDiagram (n + 1) m` strictly (`NatChainIso`)
     as `twoStateOuterCone (D.lastCrossingChainMap R h t)` between its `n`-crossing `0`- and `1`-slices
     `D.resolveLast false` and `D.resolveLast true`.
   * Proves strict `NatChainIso` invariance under subdividing any crossing-free dart (`D.subdivideDart`)
     and Bar-Natan's delooping isomorphism `(D.addIsolatedCircle).toNatCochainComplex R h t ≅
     indexedTensorNatComplex (ULift (Fin 2)) (D.toNatCochainComplex R h t)`.

2. **Universal Cochain Gaussian Elimination / Mapping-Cone SDRs & General `n`-Crossing Diagram-Level
   Reidemeister I, II, and III Chain-Homotopy Equivalences**:
   * Proves universal division-free mapping-cone strong deformation retractions (`outerCircleMergeCone_sdr`,
     `outerCircleSplitCone_sdr`, `twoStateOuterCone_rightSDR`, `coneFirstProj_sdr`).
   * Proves general `(n + 1)`-crossing **Reidemeister I** invariance (`D.r1RightCurl` unshifted
     `NatChainHomotopyEquiv` to `D`, and `D.r1LeftCurl` degree-`+1`-shifted `NatChainHomotopyEquiv`
     to `shiftSuccNatComplex D`, exhibiting the exact cochain-level blackboard writhe shift).
   * Proves general `(n + 2)`-crossing **Reidemeister II** bigon-cancellation invariance
     (`D.r2BigonPoke` degree-`+1`-shifted `NatChainHomotopyEquiv` to `shiftSuccNatComplex D`).
   * Proves general `(n + 3)`-crossing **Reidemeister III** 3-strand braid invariance
     (`(D.r3BraidLeft).toNatCochainComplex R h t ≃_h (D.r3BraidRight).toNatCochainComplex R h t`
     in unshifted cohomological degree `0` across all `k : ℕ`).
-/

namespace TruthMines.SmoothPoincare4D

noncomputable section

/-!
## Section 1: `NatChainIso` / `NatChainHomotopyEquiv` Combinators, Degree Shift `C[-1]`, and
Last-Crossing Hypercube Mapping-Cone Factorization on `CheckerboardLinkDiagram`
-/

section HypercubeConeFactorizationAndCombinators

universe u v

/-- Reflexive `NatChainIso`. -/
def NatChainIso.refl {R : Type u} [CommRing R] (C : NatCochainComplex.{u, v} R) :
    NatChainIso C C where
  equiv _ := LinearEquiv.refl R _
  comm _ := rfl

/-- Symmetric `NatChainIso`. -/
def NatChainIso.symm {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatChainIso C D) :
    NatChainIso D C where
  equiv n := (E.equiv n).symm
  comm n := by
    apply LinearMap.ext; intro y
    apply (E.equiv (n + 1)).injective
    have hc := LinearMap.congr_fun (E.comm n) ((E.equiv n).symm y)
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc ⊢
    rw [(E.equiv (n + 1)).apply_symm_apply, ← hc, (E.equiv n).apply_symm_apply]

/-- Transitive composition of `NatChainIso`s. -/
def NatChainIso.trans {R : Type u} [CommRing R]
    {A B C : NatCochainComplex.{u, v} R} (E₁ : NatChainIso A B) (E₂ : NatChainIso B C) :
    NatChainIso A C where
  equiv n := (E₁.equiv n).trans (E₂.equiv n)
  comm n := by
    apply LinearMap.ext; intro x
    have h1 := LinearMap.congr_fun (E₁.comm n) x
    have h2 := LinearMap.congr_fun (E₂.comm n) (E₁.equiv n x)
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply] at h1 h2 ⊢
    rw [h2, h1]

/-- Reflexive `NatChainHomotopyEquiv`. -/
def NatChainHomotopyEquiv.refl {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) : NatChainHomotopyEquiv C C :=
  (NatChainIso.refl C).toNatChainHomotopyEquiv

/-- Symmetric `NatChainHomotopyEquiv`. -/
def NatChainHomotopyEquiv.symm {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatChainHomotopyEquiv C D) :
    NatChainHomotopyEquiv D C where
  f := E.g
  g := E.f
  f_comm := E.g_comm
  g_comm := E.f_comm
  hC := E.hD
  hD := E.hC
  gf_zero := E.fg_zero
  gf_succ := E.fg_succ
  fg_zero := E.gf_zero
  fg_succ := E.gf_succ

/-- Transitive composition of two-sided `NatChainHomotopyEquiv`s across all degrees `ℕ`. -/
def NatChainHomotopyEquiv.trans {R : Type u} [CommRing R]
    {A B C : NatCochainComplex.{u, v} R}
    (E₁ : NatChainHomotopyEquiv A B) (E₂ : NatChainHomotopyEquiv B C) :
    NatChainHomotopyEquiv A C where
  f n := (E₂.f n).comp (E₁.f n)
  g n := (E₁.g n).comp (E₂.g n)
  f_comm n := by
    rw [← LinearMap.comp_assoc, E₂.f_comm n, LinearMap.comp_assoc, E₁.f_comm n, ← LinearMap.comp_assoc]
  g_comm n := by
    rw [← LinearMap.comp_assoc, E₁.g_comm n, LinearMap.comp_assoc, E₂.g_comm n, ← LinearMap.comp_assoc]
  hC n := E₁.hC n + (E₁.g n).comp ((E₂.hC n).comp (E₁.f (n + 1)))
  hD n := E₂.hD n + (E₂.f n).comp ((E₁.hD n).comp (E₂.g (n + 1)))
  gf_zero := by
    apply LinearMap.ext; intro x
    have h1 := LinearMap.congr_fun E₁.gf_zero x
    have h2 := LinearMap.congr_fun E₂.gf_zero (E₁.f 0 x)
    have hfc := LinearMap.congr_fun (E₁.f_comm 0) x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hfc ⊢
    rw [← hfc]
    have harg :
        E₁.g 0 (E₂.g 0 (E₂.f 0 (E₁.f 0 x))) +
          (E₁.hC 0 (A.d 0 x) + E₁.g 0 (E₂.hC 0 (B.d 0 (E₁.f 0 x)))) =
        E₁.g 0 (E₂.g 0 (E₂.f 0 (E₁.f 0 x)) + E₂.hC 0 (B.d 0 (E₁.f 0 x))) +
          E₁.hC 0 (A.d 0 x) := by
      rw [map_add (E₁.g 0)]; abel
    rw [harg, h2, h1]
  gf_succ n := by
    apply LinearMap.ext; intro x
    have h1 := LinearMap.congr_fun (E₁.gf_succ n) x
    have h2 := LinearMap.congr_fun (E₂.gf_succ n) (E₁.f (n + 1) x)
    have hfc := LinearMap.congr_fun (E₁.f_comm (n + 1)) x
    have hgc := LinearMap.congr_fun (E₁.g_comm n) (E₂.hC n (E₁.f (n + 1) x))
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hfc hgc ⊢
    rw [map_add (A.d n), hgc, ← hfc]
    have harg :
        E₁.g (n + 1) (E₂.g (n + 1) (E₂.f (n + 1) (E₁.f (n + 1) x))) +
          (A.d n (E₁.hC n x) + E₁.g (n + 1) (B.d n (E₂.hC n (E₁.f (n + 1) x)))) +
          (E₁.hC (n + 1) (A.d (n + 1) x) +
            E₁.g (n + 1) (E₂.hC (n + 1) (B.d (n + 1) (E₁.f (n + 1) x)))) =
        E₁.g (n + 1)
          (E₂.g (n + 1) (E₂.f (n + 1) (E₁.f (n + 1) x)) +
            B.d n (E₂.hC n (E₁.f (n + 1) x)) +
            E₂.hC (n + 1) (B.d (n + 1) (E₁.f (n + 1) x))) +
          A.d n (E₁.hC n x) + E₁.hC (n + 1) (A.d (n + 1) x) := by
      rw [map_add (E₁.g (n + 1)), map_add (E₁.g (n + 1))]
      abel
    rw [harg, h2, h1]
  fg_zero := by
    apply LinearMap.ext; intro z
    have h2 := LinearMap.congr_fun E₂.fg_zero z
    have h1 := LinearMap.congr_fun E₁.fg_zero (E₂.g 0 z)
    have hgc := LinearMap.congr_fun (E₂.g_comm 0) z
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hgc ⊢
    rw [← hgc]
    have harg :
        E₂.f 0 (E₁.f 0 (E₁.g 0 (E₂.g 0 z))) +
          (E₂.hD 0 (C.d 0 z) + E₂.f 0 (E₁.hD 0 (B.d 0 (E₂.g 0 z)))) =
        E₂.f 0 (E₁.f 0 (E₁.g 0 (E₂.g 0 z)) + E₁.hD 0 (B.d 0 (E₂.g 0 z))) +
          E₂.hD 0 (C.d 0 z) := by
      rw [map_add (E₂.f 0)]; abel
    rw [harg, h1, h2]
  fg_succ n := by
    apply LinearMap.ext; intro z
    have h2 := LinearMap.congr_fun (E₂.fg_succ n) z
    have h1 := LinearMap.congr_fun (E₁.fg_succ n) (E₂.g (n + 1) z)
    have hgc := LinearMap.congr_fun (E₂.g_comm (n + 1)) z
    have hfc := LinearMap.congr_fun (E₂.f_comm n) (E₁.hD n (E₂.g (n + 1) z))
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hgc hfc ⊢
    rw [map_add (C.d n), hfc, ← hgc]
    have harg :
        E₂.f (n + 1) (E₁.f (n + 1) (E₁.g (n + 1) (E₂.g (n + 1) z))) +
          (C.d n (E₂.hD n z) + E₂.f (n + 1) (B.d n (E₁.hD n (E₂.g (n + 1) z)))) +
          (E₂.hD (n + 1) (C.d (n + 1) z) +
            E₂.f (n + 1) (E₁.hD (n + 1) (B.d (n + 1) (E₂.g (n + 1) z)))) =
        E₂.f (n + 1)
          (E₁.f (n + 1) (E₁.g (n + 1) (E₂.g (n + 1) z)) +
            B.d n (E₁.hD n (E₂.g (n + 1) z)) +
            E₁.hD (n + 1) (B.d (n + 1) (E₂.g (n + 1) z))) +
          C.d n (E₂.hD n z) + E₂.hD (n + 1) (C.d (n + 1) z) := by
      rw [map_add (E₂.f (n + 1)), map_add (E₂.f (n + 1))]
      abel
    rw [harg, h1, h2]

instance instAddCommGroupULiftPUnit : AddCommGroup (ULift.{v} PUnit) where
  add _ _ := ⟨PUnit.unit⟩
  add_assoc _ _ _ := rfl
  zero := ⟨PUnit.unit⟩
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul _ _ := ⟨PUnit.unit⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg _ := ⟨PUnit.unit⟩
  sub _ _ := ⟨PUnit.unit⟩
  zsmul _ _ := ⟨PUnit.unit⟩
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl

instance instModuleULiftPUnit (R : Type u) [CommRing R] : Module R (ULift.{v} PUnit) where
  smul _ _ := ⟨PUnit.unit⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- Right-shifted cochain complex `C[-1]` (`obj 0 = 0`, `obj (k + 1) = C.obj k`, `d (k + 1) = C.d k`),
recording the `+1` cohomological writhe shift under negative Reidemeister I and Reidemeister II moves. -/
def shiftSuccNatComplex {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) : NatCochainComplex.{u, v} R where
  obj
    | 0 => ULift.{v} PUnit
    | k + 1 => C.obj k
  addGrp
    | 0 => inferInstance
    | k + 1 => C.addGrp k
  mod
    | 0 => inferInstance
    | k + 1 => C.mod k
  d
    | 0 => 0
    | k + 1 => C.d k
  d_sq
    | 0 => by apply LinearMap.ext; intro _; exact map_zero (C.d 0)
    | k + 1 => C.d_sq k

theorem shiftSuccNatComplex_HZero_eq_zero {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) (z : (shiftSuccNatComplex C).HZero) :
    z = 0 :=
  Subtype.ext rfl

/-- Canonical degree-`1` shift isomorphism `H¹(C[-1]) ≃ₗ[R] H⁰(C)`. -/
def shiftSuccNatComplex_HOneEquivHZero {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) :
    (shiftSuccNatComplex C).HSucc 0 ≃ₗ[R] C.HZero where
  toFun := Submodule.liftQ ((shiftSuccNatComplex C).BSuccSubmodule 0) (LinearMap.id) (by
    intro z hz
    rw [NatCochainComplex.BSuccSubmodule, Submodule.mem_comap, LinearMap.mem_range] at hz
    rcases hz with ⟨u, hu⟩
    apply Subtype.ext
    exact hu.symm)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun z := Submodule.Quotient.mk z
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h _ => rfl
  right_inv _ := rfl

/-- Canonical higher-degree shift isomorphism `H^{k+2}(C[-1]) ≃ₗ[R] H^{k+1}(C)`. -/
def shiftSuccNatComplex_HSuccSuccEquiv {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) (k : ℕ) :
    (shiftSuccNatComplex C).HSucc (k + 1) ≃ₗ[R] C.HSucc k :=
  LinearEquiv.refl R _

/-- Concrete degree-`k` cochain type of `D : CheckerboardLinkDiagram n m`. -/
abbrev DiagramDegObj (R : Type u) {n m : ℕ} (D : CheckerboardLinkDiagram n m) (k : ℕ) : Type u :=
  CubeDegreeObj R (fun v => CycleRep (smoothedPerm D v)) k

theorem diagramToNatComplex_d_apply {R : Type u} [CommRing R] {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (h t : R) (k : ℕ)
    (x : DiagramDegObj R D k)
    (w : { v : CubeVertex n // cubeWeight v = k + 1 }) :
    ((D.toNatCochainComplex R h t).d k x w :
        MultiCircleState R (CycleRep (smoothedPerm D w.1))) =
      ∑ i : Fin n,
        if hwi : w.1 i = true then
          koszulEdgeSign R (Function.update w.1 i false) i •
            (permSwapValidSaddle
              (smoothedPerm D (Function.update w.1 i false)) (smoothedPerm D w.1)
              (D.dartA i) (D.dartB i) (D.dart_ne i)
              (smoothedPerm_step D w.1 i hwi)).toPlanarSaddleEdge.eval h t
              (if hv : cubeWeight (Function.update w.1 i false) = k then
                x ⟨Function.update w.1 i false, hv⟩
              else 0)
        else 0 := by
  have h1 :
      ((D.toNatCochainComplex R h t).d k x w :
          MultiCircleState R (CycleRep (smoothedPerm D w.1))) =
        ∑ i : Fin n,
          if w.1 i = true then
            koszulEdgeSign R (Function.update w.1 i false) i •
              D.toSymmetricCube.inEdge h t w.1 i
                (if hv : cubeWeight (Function.update w.1 i false) = k then
                  x ⟨Function.update w.1 i false, hv⟩
                else 0)
          else 0 := rfl
  rw [h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hwi : w.1 i = true
  · simp only [hwi, ↓reduceIte, ↓reduceDIte, SymmetricPlanarSmoothingCube.inEdge]
    rfl
  · simp only [hwi, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; rfl

/-- Append a final crossing bit `b : Bool` to `v : CubeVertex n`. -/
def snocVertex {n : ℕ} (v : CubeVertex n) (b : Bool) : CubeVertex (n + 1) :=
  Fin.snoc (α := fun _ => Bool) v b

/-- Restrict `w : CubeVertex (n + 1)` to its first `n` crossing bits. -/
def initVertex {n : ℕ} (w : CubeVertex (n + 1)) : CubeVertex n :=
  fun i => w i.castSucc

@[simp]
theorem snocVertex_castSucc {n : ℕ} (v : CubeVertex n) (b : Bool) (i : Fin n) :
    snocVertex v b i.castSucc = v i := by
  simp [snocVertex]

@[simp]
theorem snocVertex_last {n : ℕ} (v : CubeVertex n) (b : Bool) :
    snocVertex v b (Fin.last n) = b := by
  simp [snocVertex]

@[simp]
theorem initVertex_snocVertex {n : ℕ} (v : CubeVertex n) (b : Bool) :
    initVertex (snocVertex v b) = v := by
  funext i; simp [initVertex]

@[simp]
theorem snocVertex_init_last {n : ℕ} (w : CubeVertex (n + 1)) :
    snocVertex (initVertex w) (w (Fin.last n)) = w := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · simp
  · intro i; simp [initVertex]

theorem update_snocVertex_castSucc {n : ℕ} (v : CubeVertex n) (b : Bool) (i : Fin n) (c : Bool) :
    Function.update (snocVertex v b) i.castSucc c = snocVertex (Function.update v i c) b := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm, snocVertex_last, snocVertex_last]
  · intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
      rw [Function.update_of_ne hne, snocVertex_castSucc, snocVertex_castSucc,
          Function.update_of_ne hji]

theorem update_snocVertex_last {n : ℕ} (v : CubeVertex n) (b c : Bool) :
    Function.update (snocVertex v b) (Fin.last n) c = snocVertex v c := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · simp
  · intro i
    rw [Function.update_of_ne (Fin.castSucc_ne_last i), snocVertex_castSucc, snocVertex_castSucc]

theorem initVertex_update_castSucc {n : ℕ} (w : CubeVertex (n + 1)) (i : Fin n) (c : Bool) :
    initVertex (Function.update w i.castSucc c) = Function.update (initVertex w) i c := by
  conv_lhs => rw [← snocVertex_init_last w]
  rw [update_snocVertex_castSucc, initVertex_snocVertex]

theorem initVertex_update_last {n : ℕ} (w : CubeVertex (n + 1)) (c : Bool) :
    initVertex (Function.update w (Fin.last n) c) = initVertex w := by
  conv_lhs => rw [← snocVertex_init_last w]
  rw [update_snocVertex_last, initVertex_snocVertex]

theorem cubeWeight_snocVertex_false {n : ℕ} (v : CubeVertex n) :
    cubeWeight (snocVertex v false) = cubeWeight v := by
  dsimp only [cubeWeight]
  have hbij :
      (Finset.univ.filter (fun k : Fin (n + 1) => snocVertex v false k = true)) =
        (Finset.univ.filter (fun i : Fin n => v i = true)).map
          ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro i
      simp only [snocVertex_castSucc]
      exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ => Fin.castSucc_inj.mp hji ▸ hj⟩
  rw [hbij, Finset.card_map]

theorem cubeWeight_snocVertex_true {n : ℕ} (v : CubeVertex n) :
    cubeWeight (snocVertex v true) = cubeWeight v + 1 := by
  have h1 := cubeWeight_update_false_add_one (snocVertex v true) (Fin.last n)
    (snocVertex_last v true)
  rw [update_snocVertex_last, cubeWeight_snocVertex_false] at h1
  exact h1.symm

theorem cubeWeight_initVertex_of_last_false {n : ℕ} (w : CubeVertex (n + 1))
    (hw : w (Fin.last n) = false) :
    cubeWeight (initVertex w) = cubeWeight w := by
  conv_rhs => rw [← snocVertex_init_last w, hw]
  exact (cubeWeight_snocVertex_false (initVertex w)).symm

theorem cubeWeight_initVertex_add_one_of_last_true {n : ℕ} (w : CubeVertex (n + 1))
    (hw : w (Fin.last n) = true) :
    cubeWeight (initVertex w) + 1 = cubeWeight w := by
  conv_rhs => rw [← snocVertex_init_last w, hw]
  exact (cubeWeight_snocVertex_true (initVertex w)).symm

theorem koszulEdgeSign_snocVertex_castSucc {n : ℕ} (R : Type*) [CommRing R]
    (v : CubeVertex n) (b : Bool) (i : Fin n) :
    koszulEdgeSign R (snocVertex v b) i.castSucc = koszulEdgeSign R v i := by
  dsimp only [koszulEdgeSign]
  congr 1
  have hbij :
      koszulPrefixSet (snocVertex v b) i.castSucc =
        (koszulPrefixSet v i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext k
    simp only [koszulPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    refine Fin.lastCases ?_ ?_ k
    · simp [not_lt_of_ge (Fin.le_last i.castSucc)]
    · intro j
      simp only [Fin.castSucc_lt_castSucc_iff, snocVertex_castSucc]
      exact ⟨fun hj => ⟨j, hj, rfl⟩, fun ⟨j', hj', hjj'⟩ => Fin.castSucc_inj.mp hjj' ▸ hj'⟩
  rw [hbij, Finset.card_map]

theorem koszulEdgeSign_snocVertex_last {n : ℕ} (R : Type*) [CommRing R]
    (v : CubeVertex n) (b : Bool) :
    koszulEdgeSign R (snocVertex v b) (Fin.last n) = (-1 : R) ^ cubeWeight v := by
  dsimp only [koszulEdgeSign, cubeWeight]
  congr 1
  have hbij :
      koszulPrefixSet (snocVertex v b) (Fin.last n) =
        (Finset.univ.filter (fun i : Fin n => v i = true)).map
          ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext k
    simp only [koszulPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro j
      simp only [Fin.castSucc_lt_last j, true_and, snocVertex_castSucc]
      exact ⟨fun hj => ⟨j, hj, rfl⟩, fun ⟨j', hj', hjj'⟩ => Fin.castSucc_inj.mp hjj' ▸ hj'⟩
  rw [hbij, Finset.card_map]

private theorem list_finRange_succ_snoc :
    ∀ n : ℕ, List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n]
  | 0 => rfl
  | n + 1 => by
      have ih := congrArg (List.map Fin.succ) (list_finRange_succ_snoc n)
      rw [List.finRange_succ, ih, List.map_append, List.map_map, List.map_singleton,
          List.finRange_succ, List.map_cons, List.cons_append]
      have hcomp : (Fin.succ ∘ Fin.castSucc : Fin n → Fin (n + 2)) = Fin.castSucc ∘ Fin.succ := by
        funext i; rfl
      rw [hcomp, ← List.map_map]; rfl

/-- Resolve the last crossing `Fin.last n` of `D : CheckerboardLinkDiagram (n + 1) m` to `b : Bool`
(`false` = `0`-resolution, `true` = `1`-resolution). -/
def CheckerboardLinkDiagram.resolveLast {n m : ℕ}
    (D : CheckerboardLinkDiagram (n + 1) m) (b : Bool) :
    CheckerboardLinkDiagram n m where
  basePerm :=
    if b = true then D.basePerm * Equiv.swap (D.dartA (Fin.last n)) (D.dartB (Fin.last n))
    else D.basePerm
  dartA i := D.dartA i.castSucc
  dartB i := D.dartB i.castSucc
  dart_ne i := D.dart_ne i.castSucc
  disjoint_crossings hij :=
    D.disjoint_crossings (fun h => hij (Fin.castSucc_inj.mp h))

private theorem list_prod_comm_last_swap {n m : ℕ}
    (D : CheckerboardLinkDiagram (n + 1) m) (v : CubeVertex n) :
    ∀ (l : List (Fin n)),
      ((l.map (fun i => crossingFactor (D.resolveLast true) v i)).prod) *
        Equiv.swap (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) =
      Equiv.swap (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) *
        ((l.map (fun i => crossingFactor (D.resolveLast true) v i)).prod)
  | [] => by simp
  | hd :: tl => by
      simp only [List.map_cons, List.prod_cons]
      have hcomm_hd :
          crossingFactor (D.resolveLast true) v hd *
            Equiv.swap (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) =
          Equiv.swap (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) *
            crossingFactor (D.resolveLast true) v hd := by
        unfold crossingFactor
        dsimp only [CheckerboardLinkDiagram.resolveLast]
        split_ifs
        · obtain ⟨h1, h2, h3, h4⟩ := D.disjoint_crossings (Fin.castSucc_ne_last hd)
          exact disjoint_swap_comm h1 h2 h3 h4
        · simp
      rw [mul_assoc, list_prod_comm_last_swap D v tl, ← mul_assoc, hcomm_hd, mul_assoc]

theorem smoothedPerm_snocVertex {n m : ℕ}
    (D : CheckerboardLinkDiagram (n + 1) m) (v : CubeVertex n) (b : Bool) :
    smoothedPerm D (snocVertex v b) = smoothedPerm (D.resolveLast b) v := by
  unfold smoothedPerm
  rw [list_finRange_succ_snoc n, List.map_append, List.prod_append, List.map_map,
      List.map_singleton, List.prod_singleton]
  have hmap :
      (crossingFactor D (snocVertex v b) ∘ Fin.castSucc) =
        crossingFactor (D.resolveLast b) v := by
    funext i
    unfold crossingFactor
    simp [CheckerboardLinkDiagram.resolveLast]
  rw [hmap]
  cases b
  · have hlast : crossingFactor D (snocVertex v false) (Fin.last n) = 1 := by
      unfold crossingFactor; simp
    rw [hlast, mul_one]; rfl
  · have hlast : crossingFactor D (snocVertex v true) (Fin.last n) =
        Equiv.swap (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) := by
      unfold crossingFactor; simp
    rw [hlast, list_prod_comm_last_swap D v (List.finRange n), ← mul_assoc]
    rfl

theorem smoothedPerm_resolveLast_true_eq {n m : ℕ}
    (D : CheckerboardLinkDiagram (n + 1) m) (v : CubeVertex n) :
    smoothedPerm (D.resolveLast true) v =
      smoothedPerm (D.resolveLast false) v *
        Equiv.swap (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) := by
  rw [← smoothedPerm_snocVertex D v true, ← smoothedPerm_snocVertex D v false]
  have h := smoothedPerm_step D (snocVertex v true) (Fin.last n) (snocVertex_last v true)
  rwa [update_snocVertex_last] at h

/-- Vertexwise `Fin.last n` saddle map `resolveLast false → resolveLast true`. -/
def lastCrossingVertexMap {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram (n + 1) m) (v : CubeVertex n) :
    MultiCircleState R (CycleRep (smoothedPerm (D.resolveLast false) v)) →ₗ[R]
      MultiCircleState R (CycleRep (smoothedPerm (D.resolveLast true) v)) :=
  (permSwapValidSaddle
    (smoothedPerm (D.resolveLast false) v)
    (smoothedPerm (D.resolveLast true) v)
    (D.dartA (Fin.last n)) (D.dartB (Fin.last n))
    (D.dart_ne (Fin.last n))
    (smoothedPerm_resolveLast_true_eq D v)).toPlanarSaddleEdge.eval h t

def lastCrossingDegLinearMap {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram (n + 1) m) (k : ℕ) :
    DiagramDegObj R (D.resolveLast false) k →ₗ[R] DiagramDegObj R (D.resolveLast true) k where
  toFun x v := lastCrossingVertexMap R h t D v.1 (x v)
  map_add' x y := by funext v; exact map_add (lastCrossingVertexMap R h t D v.1) (x v) (y v)
  map_smul' r x := by funext v; exact map_smul (lastCrossingVertexMap R h t D v.1) r (x v)

@[simp]
theorem lastCrossingDegLinearMap_apply {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram (n + 1) m) (k : ℕ)
    (x : DiagramDegObj R (D.resolveLast false) k)
    (v : { u : CubeVertex n // cubeWeight u = k }) :
    lastCrossingDegLinearMap R h t D k x v = lastCrossingVertexMap R h t D v.1 (x v) := rfl

/-- Horizontal `NatChainMap` `(D.resolveLast false) → (D.resolveLast true)` across `Fin.last n`. -/
def CheckerboardLinkDiagram.lastCrossingChainMap {n m : ℕ}
    (R : Type u) [CommRing R] (h t : R) (D : CheckerboardLinkDiagram (n + 1) m) :
    NatChainMap ((D.resolveLast false).toNatCochainComplex R h t)
                ((D.resolveLast true).toNatCochainComplex R h t) where
  f := lastCrossingDegLinearMap R h t D
  comm k := by
    refine LinearMap.ext (fun x => funext (fun w => ?_))
    let x' : DiagramDegObj R (D.resolveLast false) k := x
    change (((D.resolveLast true).toNatCochainComplex R h t).d k
        (lastCrossingDegLinearMap R h t D k x') w :
        MultiCircleState R (CycleRep (smoothedPerm (D.resolveLast true) w.1))) =
      lastCrossingVertexMap R h t D w.1
        (((D.resolveLast false).toNatCochainComplex R h t).d k x' w)
    rw [diagramToNatComplex_d_apply, diagramToNatComplex_d_apply, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hwi : w.1 i = true
    · simp only [hwi, ↓reduceDIte, map_smul]
      congr 1
      have hvw : cubeWeight (Function.update w.1 i false) = k := by
        have h1 := cubeWeight_update_false_add_one w.1 i hwi
        omega
      simp only [hvw, ↓reduceDIte]
      dsimp only [lastCrossingDegLinearMap, LinearMap.coe_mk, AddHom.coe_mk, lastCrossingVertexMap]
      have hface := permDisjointSwapsFace2D
        (smoothedPerm (D.resolveLast false) (Function.update w.1 i false))
        (smoothedPerm (D.resolveLast true) (Function.update w.1 i false))
        (smoothedPerm (D.resolveLast false) w.1)
        (smoothedPerm (D.resolveLast true) w.1)
        (D.dartA i.castSucc) (D.dartB i.castSucc)
        (D.dartA (Fin.last n)) (D.dartB (Fin.last n))
        (D.dart_ne i.castSucc) (D.dart_ne (Fin.last n))
        (smoothedPerm_resolveLast_true_eq D (Function.update w.1 i false))
        (smoothedPerm_step (D.resolveLast false) w.1 i hwi)
        (smoothedPerm_step (D.resolveLast true) w.1 i hwi)
        (smoothedPerm_resolveLast_true_eq D w.1)
      exact LinearMap.congr_fun (hface.commutes h t) (x' ⟨Function.update w.1 i false, hvw⟩)
    · simp only [hwi, Bool.false_eq_true, ↓reduceDIte, map_zero]; rfl

/-- Transport `MultiCircleState R (CycleRep π₁)` along `hπ : π₁ = π₂`. -/
def castPermState {R : Type u} [CommRing R] {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)}
    (hπ : π₁ = π₂) :
    MultiCircleState R (CycleRep π₁) ≃ₗ[R] MultiCircleState R (CycleRep π₂) where
  toFun f σ := f (fun c => σ ⟨c.1, hπ ▸ c.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g σ := g (fun c => σ ⟨c.1, hπ.symm ▸ c.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem castPermState_apply {R : Type u} [CommRing R] {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)}
    (hπ : π₁ = π₂) (f : MultiCircleState R (CycleRep π₁)) (σ : CycleRep π₂ → Bool) :
    castPermState (R := R) hπ f σ = f (fun c => σ ⟨c.1, hπ ▸ c.2⟩) := rfl

theorem diagramDegObj_congr_eval {R : Type u} {n m k : ℕ}
    (D' : CheckerboardLinkDiagram n m) (a : DiagramDegObj R D' k)
    {u₁ u₂ : { v : CubeVertex n // cubeWeight v = k }} (hu : u₁.1 = u₂.1)
    (σ₁ : CycleRep (smoothedPerm D' u₁.1) → Bool)
    (σ₂ : CycleRep (smoothedPerm D' u₂.1) → Bool)
    (hσ : ∀ (x : Fin m) (hx₁ : cycleMin (smoothedPerm D' u₁.1) x = x)
      (hx₂ : cycleMin (smoothedPerm D' u₂.1) x = x), σ₁ ⟨x, hx₁⟩ = σ₂ ⟨x, hx₂⟩) :
    a u₁ σ₁ = a u₂ σ₂ := by
  have hu' : u₁ = u₂ := Subtype.ext hu
  subst hu'
  congr 1
  funext ⟨x, hx⟩
  exact hσ x hx hx

theorem castPermState_permSwapValidSaddle_vertex {R : Type u} [CommRing R] (h t : R)
    {n m k : ℕ} (D₁' D₂' : CheckerboardLinkDiagram n m)
    (u₁ u₂ : { v : CubeVertex n // cubeWeight v = k }) (hu : u₁.1 = u₂.1)
    (v₀ : CubeVertex n) (π₂ π₂' : Equiv.Perm (Fin m))
    (h1 : smoothedPerm D₁' u₁.1 = π₂) (h1' : smoothedPerm D₂' v₀ = π₂')
    (da db : Fin m) (hdab : da ≠ db)
    (hs₀ : smoothedPerm D₂' v₀ = smoothedPerm D₁' u₂.1 * Equiv.swap da db)
    (hs₂ : π₂' = π₂ * Equiv.swap da db)
    (a : DiagramDegObj R D₁' k) :
    (permSwapValidSaddle π₂ π₂' da db hdab hs₂).toPlanarSaddleEdge.eval h t
        (castPermState (R := R) h1 (a u₁)) =
      castPermState (R := R) h1'
        ((permSwapValidSaddle (smoothedPerm D₁' u₂.1) (smoothedPerm D₂' v₀) da db hdab hs₀).toPlanarSaddleEdge.eval h t
          (a u₂)) := by
  have hu' : u₁ = u₂ := Subtype.ext hu
  subst hu'; subst h1; subst h1'; rfl

private theorem smoothedPerm_initVertex {n m : ℕ}
    (D : CheckerboardLinkDiagram (n + 1) m) (w : CubeVertex (n + 1)) (b : Bool)
    (hw : w (Fin.last n) = b) :
    smoothedPerm (D.resolveLast b) (initVertex w) = smoothedPerm D w := by
  conv_rhs => rw [← snocVertex_init_last w, hw]
  exact (smoothedPerm_snocVertex D (initVertex w) b).symm

def diagramConeZeroToFun {n m : ℕ} (R : Type u) [CommRing R]
    (D : CheckerboardLinkDiagram (n + 1) m)
    (a : DiagramDegObj R (D.resolveLast false) 0) : DiagramDegObj R D 0 :=
  fun w =>
    if hw : w.1 (Fin.last n) = false then
      castPermState (smoothedPerm_initVertex D w.1 false hw)
        (a ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩)
    else 0

def diagramConeZeroEquiv {n m : ℕ} (R : Type u) [CommRing R]
    (D : CheckerboardLinkDiagram (n + 1) m) :
    DiagramDegObj R (D.resolveLast false) 0 ≃ₗ[R] DiagramDegObj R D 0 where
  toFun := diagramConeZeroToFun R D
  map_add' a₁ a₂ := by
    funext w; unfold diagramConeZeroToFun; dsimp only [Pi.add_apply]
    split_ifs with hw
    · exact map_add _ _ _
    · simp
  map_smul' r a := by
    funext w; unfold diagramConeZeroToFun; dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with hw
    · exact map_smul _ _ _
    · simp
  invFun y v :=
    castPermState (smoothedPerm_snocVertex D v.1 false)
      (y ⟨snocVertex v.1 false, (cubeWeight_snocVertex_false v.1).trans v.2⟩)
  left_inv a := by
    funext v
    dsimp only [diagramConeZeroToFun]
    simp only [snocVertex_last, ↓reduceDIte]
    funext σ; simp only [castPermState_apply]
    exact diagramDegObj_congr_eval (D.resolveLast false) a (initVertex_snocVertex v.1 false) _ _
      (fun _ _ _ => rfl)
  right_inv y := by
    funext w
    dsimp only [diagramConeZeroToFun]
    by_cases hw : w.1 (Fin.last n) = false
    · simp only [hw, ↓reduceDIte]
      funext σ; simp only [castPermState_apply]
      refine diagramDegObj_congr_eval D y ?_ _ _ (fun _ _ _ => rfl)
      conv_rhs => rw [← snocVertex_init_last w.1, hw]
    · have hwt : w.1 (Fin.last n) = true := Bool.eq_true_of_not_eq_false hw
      have hbad := (cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2
      omega

def diagramConeSuccToFun {n m : ℕ} (R : Type u) [CommRing R]
    (D : CheckerboardLinkDiagram (n + 1) m) (k : ℕ)
    (ab : DiagramDegObj R (D.resolveLast false) (k + 1) ×
          DiagramDegObj R (D.resolveLast true) k) :
    DiagramDegObj R D (k + 1) :=
  fun w =>
    if hw : w.1 (Fin.last n) = false then
      castPermState (smoothedPerm_initVertex D w.1 false hw)
        (ab.1 ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩)
    else
      (-1 : R) ^ k •
        castPermState (smoothedPerm_initVertex D w.1 true (Bool.eq_true_of_not_eq_false hw))
          (ab.2 ⟨initVertex w.1,
            Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true w.1
              (Bool.eq_true_of_not_eq_false hw)).trans w.2)⟩)

theorem diagramConeZeroToFun_of_false {n m : ℕ} (R : Type u) [CommRing R]
    (D : CheckerboardLinkDiagram (n + 1) m)
    (a : DiagramDegObj R (D.resolveLast false) 0)
    (w : { v : CubeVertex (n + 1) // cubeWeight v = 0 })
    (hw : w.1 (Fin.last n) = false) :
    diagramConeZeroToFun R D a w =
      castPermState (smoothedPerm_initVertex D w.1 false hw)
        (a ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩) := by
  unfold diagramConeZeroToFun; simp [hw]

theorem diagramConeSuccToFun_of_false {n m : ℕ} (R : Type u) [CommRing R]
    (D : CheckerboardLinkDiagram (n + 1) m) (k : ℕ)
    (ab : DiagramDegObj R (D.resolveLast false) (k + 1) ×
          DiagramDegObj R (D.resolveLast true) k)
    (w : { v : CubeVertex (n + 1) // cubeWeight v = k + 1 })
    (hw : w.1 (Fin.last n) = false) :
    diagramConeSuccToFun R D k ab w =
      castPermState (smoothedPerm_initVertex D w.1 false hw)
        (ab.1 ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩) := by
  unfold diagramConeSuccToFun; simp [hw]

theorem diagramConeSuccToFun_of_true {n m : ℕ} (R : Type u) [CommRing R]
    (D : CheckerboardLinkDiagram (n + 1) m) (k : ℕ)
    (ab : DiagramDegObj R (D.resolveLast false) (k + 1) ×
          DiagramDegObj R (D.resolveLast true) k)
    (w : { v : CubeVertex (n + 1) // cubeWeight v = k + 1 })
    (hwt : w.1 (Fin.last n) = true) :
    diagramConeSuccToFun R D k ab w =
      (-1 : R) ^ k •
        castPermState (smoothedPerm_initVertex D w.1 true hwt)
          (ab.2 ⟨initVertex w.1,
            Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2)⟩) := by
  have hw : ¬ w.1 (Fin.last n) = false := by simp [hwt]
  unfold diagramConeSuccToFun; simp [hw]

def diagramConeSuccEquiv {n m : ℕ} (R : Type u) [CommRing R]
    (D : CheckerboardLinkDiagram (n + 1) m) (k : ℕ) :
    (DiagramDegObj R (D.resolveLast false) (k + 1) ×
      DiagramDegObj R (D.resolveLast true) k) ≃ₗ[R]
      DiagramDegObj R D (k + 1) where
  toFun := diagramConeSuccToFun R D k
  map_add' p q := by
    funext w; unfold diagramConeSuccToFun
    dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs with hw
    · exact map_add _ _ _
    · rw [map_add, smul_add]
  map_smul' r p := by
    funext w; unfold diagramConeSuccToFun
    dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    split_ifs with hw
    · exact map_smul _ _ _
    · rw [map_smul, smul_comm]
  invFun y :=
    (fun v =>
      castPermState (smoothedPerm_snocVertex D v.1 false)
        (y ⟨snocVertex v.1 false, (cubeWeight_snocVertex_false v.1).trans v.2⟩),
     fun v =>
      (-1 : R) ^ k •
        castPermState (smoothedPerm_snocVertex D v.1 true)
          (y ⟨snocVertex v.1 true,
            (cubeWeight_snocVertex_true v.1).trans (congrArg (· + 1) v.2)⟩))
  left_inv := fun ⟨a, b⟩ => by
    apply Prod.ext
    · funext v
      dsimp only [diagramConeSuccToFun]
      simp only [snocVertex_last, ↓reduceDIte]
      funext σ; simp only [castPermState_apply]
      exact diagramDegObj_congr_eval (D.resolveLast false) a (initVertex_snocVertex v.1 false) _ _
        (fun _ _ _ => rfl)
    · funext v
      dsimp only [diagramConeSuccToFun]
      simp only [snocVertex_last, Bool.true_eq_false, ↓reduceDIte, map_smul, smul_smul]
      have hsign : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [hsign, one_smul]
      funext σ; simp only [castPermState_apply]
      exact diagramDegObj_congr_eval (D.resolveLast true) b (initVertex_snocVertex v.1 true) _ _
        (fun _ _ _ => rfl)
  right_inv y := by
    funext w
    by_cases hw : w.1 (Fin.last n) = false
    · rw [diagramConeSuccToFun_of_false R D k _ w hw]
      funext σ; simp only [castPermState_apply]
      refine diagramDegObj_congr_eval D y ?_ _ _ (fun _ _ _ => rfl)
      conv_rhs => rw [← snocVertex_init_last w.1, hw]
    · have hwt : w.1 (Fin.last n) = true := Bool.eq_true_of_not_eq_false hw
      rw [diagramConeSuccToFun_of_true R D k _ w hwt]
      dsimp only
      rw [map_smul, smul_smul]
      have hsign : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [hsign, one_smul]
      funext σ; simp only [castPermState_apply]
      refine diagramDegObj_congr_eval D y ?_ _ _ (fun _ _ _ => rfl)
      conv_rhs => rw [← snocVertex_init_last w.1, hwt]

def diagramSuccConeEquiv {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram (n + 1) m) :
    ∀ k : ℕ,
      (twoStateOuterCone (D.lastCrossingChainMap R h t)).obj k ≃ₗ[R]
        (D.toNatCochainComplex R h t).obj k
  | 0 => diagramConeZeroEquiv R D
  | k + 1 => diagramConeSuccEquiv R D k

/-- **Last-Crossing Hypercube Mapping-Cone Factorization (`diagramSuccConeIso`)**:
for *every* `D : CheckerboardLinkDiagram (n + 1) m`, `D.toNatCochainComplex R h t` is strictly
isomorphic (`NatChainIso`) to `twoStateOuterCone (D.lastCrossingChainMap R h t)`. -/
def diagramSuccConeIso {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram (n + 1) m) :
    NatChainIso (twoStateOuterCone (D.lastCrossingChainMap R h t))
                (D.toNatCochainComplex R h t) where
  equiv := diagramSuccConeEquiv R h t D
  comm
    | 0 => by
        refine LinearMap.ext (fun a => funext (fun w => ?_))
        let a' : DiagramDegObj R (D.resolveLast false) 0 := a
        let d0a : DiagramDegObj R (D.resolveLast false) 1 :=
          ((D.resolveLast false).toNatCochainComplex R h t).d 0 a'
        refine (diagramToNatComplex_d_apply D h t 0 (diagramConeZeroToFun R D a') w).trans ?_
        change _ = diagramConeSuccToFun R D 0 (d0a, lastCrossingDegLinearMap R h t D 0 a') w
        rw [Fin.sum_univ_castSucc]
        by_cases hw : w.1 (Fin.last n) = false
        · have hlast_term :
              (if hwl : w.1 (Fin.last n) = true then
                koszulEdgeSign R (Function.update w.1 (Fin.last n) false) (Fin.last n) •
                  (permSwapValidSaddle
                    (smoothedPerm D (Function.update w.1 (Fin.last n) false)) (smoothedPerm D w.1)
                    (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) (D.dart_ne (Fin.last n))
                    (smoothedPerm_step D w.1 (Fin.last n) hwl)).toPlanarSaddleEdge.eval h t
                    (if hv : cubeWeight (Function.update w.1 (Fin.last n) false) = 0 then
                      diagramConeZeroToFun R D a' ⟨Function.update w.1 (Fin.last n) false, hv⟩
                    else 0)
              else 0) = 0 := by simp [hw]
          rw [hlast_term, add_zero, diagramConeSuccToFun_of_false _ D _ _ w hw]
          dsimp only [d0a]
          rw [diagramToNatComplex_d_apply, map_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hwi : initVertex w.1 i = true
          · have hwi' : w.1 i.castSucc = true := hwi
            simp only [hwi, hwi', ↓reduceDIte, map_smul]
            have hsign :
                koszulEdgeSign R (Function.update w.1 i.castSucc false) i.castSucc =
                  koszulEdgeSign R (Function.update (initVertex w.1) i false) i := by
              conv_lhs => rw [← snocVertex_init_last w.1, hw, update_snocVertex_castSucc]
              exact koszulEdgeSign_snocVertex_castSucc R _ false i
            rw [hsign]; congr 1
            have hup_last : (Function.update w.1 i.castSucc false) (Fin.last n) = false := by
              rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]; exact hw
            have hvw_D : cubeWeight (Function.update w.1 i.castSucc false) = 0 := by
              have h1 := cubeWeight_update_false_add_one w.1 i.castSucc hwi'
              omega
            have hvw_0 : cubeWeight (Function.update (initVertex w.1) i false) = 0 := by
              have h1 := cubeWeight_update_false_add_one (initVertex w.1) i hwi
              have h2 := (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2
              omega
            simp only [hvw_D, hvw_0, ↓reduceDIte]
            dsimp only [diagramConeZeroToFun]
            simp only [hup_last, ↓reduceDIte]
            exact castPermState_permSwapValidSaddle_vertex h t
              (D.resolveLast false) (D.resolveLast false)
              ⟨initVertex (Function.update w.1 i.castSucc false),
                (cubeWeight_initVertex_of_last_false _ hup_last).trans hvw_D⟩
              ⟨Function.update (initVertex w.1) i false, hvw_0⟩
              (initVertex_update_castSucc w.1 i false)
              (initVertex w.1)
              (smoothedPerm D (Function.update w.1 i.castSucc false))
              (smoothedPerm D w.1)
              (smoothedPerm_initVertex D (Function.update w.1 i.castSucc false) false hup_last)
              (smoothedPerm_initVertex D w.1 false hw)
              (D.dartA i.castSucc) (D.dartB i.castSucc) (D.dart_ne i.castSucc)
              (smoothedPerm_step (D.resolveLast false) (initVertex w.1) i hwi)
              (smoothedPerm_step D w.1 i.castSucc hwi')
              a'
          · have hwi0 : initVertex w.1 i = false := Bool.eq_false_iff.mpr hwi
            have hwi0' : w.1 i.castSucc = false := hwi0
            simp only [hwi0, hwi0', Bool.false_eq_true, ↓reduceDIte, map_zero]
        · have hwt : w.1 (Fin.last n) = true := Bool.eq_true_of_not_eq_false hw
          have hinit_wt : cubeWeight (initVertex w.1) = 0 :=
            Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2)
          have hsum_zero :
              (∑ i : Fin n,
                if hwi : w.1 i.castSucc = true then
                  koszulEdgeSign R (Function.update w.1 i.castSucc false) i.castSucc •
                    (permSwapValidSaddle
                      (smoothedPerm D (Function.update w.1 i.castSucc false)) (smoothedPerm D w.1)
                      (D.dartA i.castSucc) (D.dartB i.castSucc) (D.dart_ne i.castSucc)
                      (smoothedPerm_step D w.1 i.castSucc hwi)).toPlanarSaddleEdge.eval h t
                      (if hv : cubeWeight (Function.update w.1 i.castSucc false) = 0 then
                        diagramConeZeroToFun R D a' ⟨Function.update w.1 i.castSucc false, hv⟩
                      else 0)
                else (0 : MultiCircleState R (CycleRep (smoothedPerm D w.1)))) = 0 := by
            refine Finset.sum_eq_zero (fun i _ => ?_)
            by_cases hwi : w.1 i.castSucc = true
            · exfalso
              have h1 := cubeWeight_update_false_add_one (initVertex w.1) i hwi
              omega
            · simp [hwi]
          refine (congrArg (· + _) hsum_zero).trans ((zero_add _).trans ?_)
          simp only [hwt, ↓reduceDIte]
          have hup_last : (Function.update w.1 (Fin.last n) false) (Fin.last n) = false := by simp
          have hvw_D : cubeWeight (Function.update w.1 (Fin.last n) false) = 0 := by
            have h1 := cubeWeight_update_false_add_one w.1 (Fin.last n) hwt
            omega
          simp only [hvw_D, ↓reduceDIte]
          have hsign :
              koszulEdgeSign R (Function.update w.1 (Fin.last n) false) (Fin.last n) = 1 := by
            conv_lhs => rw [← snocVertex_init_last w.1, update_snocVertex_last]
            rw [koszulEdgeSign_snocVertex_last, hinit_wt, pow_zero]
          rw [hsign, one_smul]
          rw [diagramConeZeroToFun_of_false R D a' _ hup_last,
              diagramConeSuccToFun_of_true R D 0 _ w hwt]
          simp only [pow_zero, one_smul, lastCrossingDegLinearMap_apply]
          unfold lastCrossingVertexMap
          exact castPermState_permSwapValidSaddle_vertex h t
            (D.resolveLast false) (D.resolveLast true)
            ⟨initVertex (Function.update w.1 (Fin.last n) false),
              (cubeWeight_initVertex_of_last_false _ hup_last).trans hvw_D⟩
            ⟨initVertex w.1, hinit_wt⟩
            (initVertex_update_last w.1 false)
            (initVertex w.1)
            (smoothedPerm D (Function.update w.1 (Fin.last n) false))
            (smoothedPerm D w.1)
            (smoothedPerm_initVertex D (Function.update w.1 (Fin.last n) false) false hup_last)
            (smoothedPerm_initVertex D w.1 true hwt)
            (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) (D.dart_ne (Fin.last n))
            (smoothedPerm_resolveLast_true_eq D (initVertex w.1))
            (smoothedPerm_step D w.1 (Fin.last n) hwt)
            a'
    | k + 1 => by
        refine LinearMap.ext (fun p => funext (fun w => ?_))
        let a' : DiagramDegObj R (D.resolveLast false) (k + 1) := p.1
        let b' : DiagramDegObj R (D.resolveLast true) k := p.2
        let d0a : DiagramDegObj R (D.resolveLast false) (k + 2) :=
          ((D.resolveLast false).toNatCochainComplex R h t).d (k + 1) a'
        let d1b : DiagramDegObj R (D.resolveLast true) (k + 1) :=
          ((D.resolveLast true).toNatCochainComplex R h t).d k b'
        refine (diagramToNatComplex_d_apply D h t (k + 1)
          (diagramConeSuccToFun R D k (a', b')) w).trans ?_
        change _ = diagramConeSuccToFun R D (k + 1)
            (d0a, lastCrossingDegLinearMap R h t D (k + 1) a' - d1b) w
        rw [Fin.sum_univ_castSucc]
        by_cases hw : w.1 (Fin.last n) = false
        · have hlast_term :
              (if hwl : w.1 (Fin.last n) = true then
                koszulEdgeSign R (Function.update w.1 (Fin.last n) false) (Fin.last n) •
                  (permSwapValidSaddle
                    (smoothedPerm D (Function.update w.1 (Fin.last n) false)) (smoothedPerm D w.1)
                    (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) (D.dart_ne (Fin.last n))
                    (smoothedPerm_step D w.1 (Fin.last n) hwl)).toPlanarSaddleEdge.eval h t
                    (if hv : cubeWeight (Function.update w.1 (Fin.last n) false) = k + 1 then
                      diagramConeSuccToFun R D k (a', b')
                        ⟨Function.update w.1 (Fin.last n) false, hv⟩
                    else 0)
              else 0) = 0 := by simp [hw]
          rw [hlast_term, add_zero, diagramConeSuccToFun_of_false _ D _ _ w hw]
          dsimp only [d0a]
          rw [diagramToNatComplex_d_apply, map_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hwi : initVertex w.1 i = true
          · have hwi' : w.1 i.castSucc = true := hwi
            simp only [hwi, hwi', ↓reduceDIte, map_smul]
            have hsign :
                koszulEdgeSign R (Function.update w.1 i.castSucc false) i.castSucc =
                  koszulEdgeSign R (Function.update (initVertex w.1) i false) i := by
              conv_lhs => rw [← snocVertex_init_last w.1, hw, update_snocVertex_castSucc]
              exact koszulEdgeSign_snocVertex_castSucc R _ false i
            rw [hsign]; congr 1
            have hup_last : (Function.update w.1 i.castSucc false) (Fin.last n) = false := by
              rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]; exact hw
            have hvw_D : cubeWeight (Function.update w.1 i.castSucc false) = k + 1 := by
              have h1 := cubeWeight_update_false_add_one w.1 i.castSucc hwi'
              omega
            have hvw_0 : cubeWeight (Function.update (initVertex w.1) i false) = k + 1 := by
              have h1 := cubeWeight_update_false_add_one (initVertex w.1) i hwi
              have h2 := (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2
              omega
            simp only [hvw_D, hvw_0, ↓reduceDIte]
            rw [diagramConeSuccToFun_of_false R D k (a', b')
              ⟨Function.update w.1 i.castSucc false, hvw_D⟩ hup_last]
            exact castPermState_permSwapValidSaddle_vertex h t
              (D.resolveLast false) (D.resolveLast false)
              ⟨initVertex (Function.update w.1 i.castSucc false),
                (cubeWeight_initVertex_of_last_false _ hup_last).trans hvw_D⟩
              ⟨Function.update (initVertex w.1) i false, hvw_0⟩
              (initVertex_update_castSucc w.1 i false)
              (initVertex w.1)
              (smoothedPerm D (Function.update w.1 i.castSucc false))
              (smoothedPerm D w.1)
              (smoothedPerm_initVertex D (Function.update w.1 i.castSucc false) false hup_last)
              (smoothedPerm_initVertex D w.1 false hw)
              (D.dartA i.castSucc) (D.dartB i.castSucc) (D.dart_ne i.castSucc)
              (smoothedPerm_step (D.resolveLast false) (initVertex w.1) i hwi)
              (smoothedPerm_step D w.1 i.castSucc hwi')
              a'
          · have hwi0 : initVertex w.1 i = false := Bool.eq_false_iff.mpr hwi
            have hwi0' : w.1 i.castSucc = false := hwi0
            simp only [hwi0, hwi0', Bool.false_eq_true, ↓reduceDIte, map_zero]
        · have hwt : w.1 (Fin.last n) = true := Bool.eq_true_of_not_eq_false hw
          have hinit_wt : cubeWeight (initVertex w.1) = k + 1 :=
            Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2)
          have hfirst_sum :
              (∑ i : Fin n,
                if hwi : w.1 i.castSucc = true then
                  koszulEdgeSign R (Function.update w.1 i.castSucc false) i.castSucc •
                    (permSwapValidSaddle
                      (smoothedPerm D (Function.update w.1 i.castSucc false)) (smoothedPerm D w.1)
                      (D.dartA i.castSucc) (D.dartB i.castSucc) (D.dart_ne i.castSucc)
                      (smoothedPerm_step D w.1 i.castSucc hwi)).toPlanarSaddleEdge.eval h t
                      (if hv : cubeWeight (Function.update w.1 i.castSucc false) = k + 1 then
                        diagramConeSuccToFun R D k (a', b')
                          ⟨Function.update w.1 i.castSucc false, hv⟩
                      else 0)
                else (0 : MultiCircleState R (CycleRep (smoothedPerm D w.1)))) =
              (-1 : R) ^ k •
                castPermState (smoothedPerm_initVertex D w.1 true hwt)
                  (d1b ⟨initVertex w.1, hinit_wt⟩) := by
            dsimp only [d1b]
            rw [diagramToNatComplex_d_apply, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases hwi : initVertex w.1 i = true
            · have hwi' : w.1 i.castSucc = true := hwi
              simp only [hwi, hwi', ↓reduceDIte, map_smul]
              have hsign :
                  koszulEdgeSign R (Function.update w.1 i.castSucc false) i.castSucc =
                    koszulEdgeSign R (Function.update (initVertex w.1) i false) i := by
                conv_lhs => rw [← snocVertex_init_last w.1, hwt, update_snocVertex_castSucc]
                exact koszulEdgeSign_snocVertex_castSucc R _ true i
              rw [hsign, smul_comm ((-1 : R) ^ k)]
              congr 1
              have hup_last_not :
                  ¬ (Function.update w.1 i.castSucc false) (Fin.last n) = false := by
                rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]; simp [hwt]
              have hup_last_true :
                  (Function.update w.1 i.castSucc false) (Fin.last n) = true := by
                rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]; exact hwt
              have hvw_D : cubeWeight (Function.update w.1 i.castSucc false) = k + 1 := by
                have h1 := cubeWeight_update_false_add_one w.1 i.castSucc hwi'
                omega
              have hvw_1 : cubeWeight (Function.update (initVertex w.1) i false) = k := by
                have h1 := cubeWeight_update_false_add_one (initVertex w.1) i hwi
                omega
              simp only [hvw_D, hvw_1, ↓reduceDIte]
              rw [diagramConeSuccToFun_of_true R D k (a', b')
                ⟨Function.update w.1 i.castSucc false, hvw_D⟩ hup_last_true, map_smul]
              congr 1
              exact castPermState_permSwapValidSaddle_vertex h t
                (D.resolveLast true) (D.resolveLast true)
                ⟨initVertex (Function.update w.1 i.castSucc false),
                  Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true _ hup_last_true).trans
                    hvw_D)⟩
                ⟨Function.update (initVertex w.1) i false, hvw_1⟩
                (initVertex_update_castSucc w.1 i false)
                (initVertex w.1)
                (smoothedPerm D (Function.update w.1 i.castSucc false))
                (smoothedPerm D w.1)
                (smoothedPerm_initVertex D (Function.update w.1 i.castSucc false) true hup_last_true)
                (smoothedPerm_initVertex D w.1 true hwt)
                (D.dartA i.castSucc) (D.dartB i.castSucc) (D.dart_ne i.castSucc)
                (smoothedPerm_step (D.resolveLast true) (initVertex w.1) i hwi)
                (smoothedPerm_step D w.1 i.castSucc hwi')
                b'
            · have hwi' : ¬ w.1 i.castSucc = true := hwi
              simp [hwi, hwi']
          rw [hfirst_sum]
          simp only [hwt, ↓reduceDIte]
          have hup_last : (Function.update w.1 (Fin.last n) false) (Fin.last n) = false := by simp
          have hvw_D : cubeWeight (Function.update w.1 (Fin.last n) false) = k + 1 := by
            have h1 := cubeWeight_update_false_add_one w.1 (Fin.last n) hwt
            omega
          simp only [hvw_D, ↓reduceDIte]
          have hsign_last :
              koszulEdgeSign R (Function.update w.1 (Fin.last n) false) (Fin.last n) =
                (-1 : R) ^ (k + 1) := by
            conv_lhs => rw [← snocVertex_init_last w.1, update_snocVertex_last]
            rw [koszulEdgeSign_snocVertex_last, hinit_wt]
          rw [hsign_last]
          rw [diagramConeSuccToFun_of_false R D k (a', b') _ hup_last,
              diagramConeSuccToFun_of_true R D (k + 1) _ w hwt]
          change _ = (-1 : R) ^ (k + 1) •
            castPermState (smoothedPerm_initVertex D w.1 true hwt)
              (lastCrossingVertexMap R h t D (initVertex w.1) (a' ⟨initVertex w.1, hinit_wt⟩) -
               d1b ⟨initVertex w.1, hinit_wt⟩)
          unfold lastCrossingVertexMap
          have hstep := castPermState_permSwapValidSaddle_vertex h t
            (D.resolveLast false) (D.resolveLast true)
            ⟨initVertex (Function.update w.1 (Fin.last n) false),
              (cubeWeight_initVertex_of_last_false _ hup_last).trans hvw_D⟩
            ⟨initVertex w.1, hinit_wt⟩
            (initVertex_update_last w.1 false)
            (initVertex w.1)
            (smoothedPerm D (Function.update w.1 (Fin.last n) false))
            (smoothedPerm D w.1)
            (smoothedPerm_initVertex D (Function.update w.1 (Fin.last n) false) false hup_last)
            (smoothedPerm_initVertex D w.1 true hwt)
            (D.dartA (Fin.last n)) (D.dartB (Fin.last n)) (D.dart_ne (Fin.last n))
            (smoothedPerm_resolveLast_true_eq D (initVertex w.1))
            (smoothedPerm_step D w.1 (Fin.last n) hwt)
            a'
          rw [hstep, map_sub, smul_sub, pow_succ, mul_neg_one, neg_smul, neg_smul, sub_neg_eq_add]
          exact add_comm _ _

end HypercubeConeFactorizationAndCombinators

/-!
## Section 2: Universal Division-Free Mapping-Cone Strong Deformation Retractions &
2D/3D Cube Bigon Gaussian Elimination (for Diagram-Level Reidemeister I, II, and III)
-/

section UniversalMappingConeGaussianElimination

universe u v

/-- Identity `NatChainMap`. -/
def NatChainMap.id {R : Type u} [CommRing R] (C : NatCochainComplex.{u, v} R) :
    NatChainMap C C where
  f _ := LinearMap.id
  comm _ := rfl

/-- Composition of `NatChainMap`s. -/
def NatChainMap.comp {R : Type u} [CommRing R]
    {A B C : NatCochainComplex.{u, v} R}
    (G : NatChainMap B C) (F : NatChainMap A B) : NatChainMap A C where
  f n := (G.f n).comp (F.f n)
  comm n := by
    rw [← LinearMap.comp_assoc, G.comm n, LinearMap.comp_assoc, F.comm n, ← LinearMap.comp_assoc]

/-- Extensional equality of `NatChainMap`s. -/
theorem NatChainMap.ext_f {R : Type u} [CommRing R]
    {A B : NatCochainComplex.{u, v} R} {F G : NatChainMap A B}
    (h : ∀ n : ℕ, F.f n = G.f n) : F = G := by
  cases F; cases G; simp only [mk.injEq]; funext n; exact h n

/-- Strict `NatChainIso` between `twoStateOuterCone S₁` and `twoStateOuterCone S₂` when `S₁ = S₂`. -/
def twoStateOuterCone_congrIso {R : Type u} [CommRing R]
    {A B : NatCochainComplex.{u, v} R} {S₁ S₂ : NatChainMap A B}
    (hS : ∀ n : ℕ, S₁.f n = S₂.f n) :
    NatChainIso (twoStateOuterCone S₁) (twoStateOuterCone S₂) where
  equiv
    | 0 => LinearEquiv.refl R (A.obj 0)
    | k + 1 => LinearEquiv.refl R (A.obj (k + 1) × B.obj k)
  comm
    | 0 => by
        apply LinearMap.ext; intro a₀
        apply Prod.ext
        · rfl
        · exact (LinearMap.congr_fun (hS 0) a₀).symm
    | k + 1 => by
        apply LinearMap.ext; intro ⟨a, b⟩
        apply Prod.ext
        · rfl
        · change S₂.f (k + 1) a - B.d k b = S₁.f (k + 1) a - B.d k b
          rw [hS (k + 1)]

/-- Strict `NatChainIso` on `twoStateOuterCone` induced by strict `NatChainIso`s `E₀ : C₀ ≅ D₀` and
`E₁ : C₁ ≅ D₁` intertwining `S_C : C₀ → C₁` and `S_D : D₀ → D₁`. -/
def twoStateOuterCone_natChainIso {R : Type u} [CommRing R]
    {C₀ C₁ D₀ D₁ : NatCochainComplex.{u, v} R}
    (E₀ : NatChainIso C₀ D₀) (E₁ : NatChainIso C₁ D₁)
    (S_C : NatChainMap C₀ C₁) (S_D : NatChainMap D₀ D₁)
    (hcomm : ∀ n : ℕ,
      (E₁.equiv n).toLinearMap.comp (S_C.f n) = (S_D.f n).comp (E₀.equiv n).toLinearMap) :
    NatChainIso (twoStateOuterCone S_C) (twoStateOuterCone S_D) where
  equiv
    | 0 => E₀.equiv 0
    | n + 1 => LinearEquiv.prodCongr (E₀.equiv (n + 1)) (E₁.equiv n)
  comm
    | 0 => by
        apply LinearMap.ext; intro x
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.comm 0) x
        · exact (LinearMap.congr_fun (hcomm 0) x).symm
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.comm (n + 1)) x
        · have h1 := LinearMap.congr_fun (hcomm (n + 1)) x
          have h2 := LinearMap.congr_fun (E₁.comm n) y
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
          change S_D.f (n + 1) (E₀.equiv (n + 1) x) - D₁.d n (E₁.equiv n y) =
            E₁.equiv (n + 1) (S_C.f (n + 1) x - C₁.d n y)
          rw [map_sub, h1, h2]

/-- Induced `NatChainMap` between `twoStateOuterCone S₀` and `twoStateOuterCone S₁` from a commuting
2D square of `NatChainMap`s `S₁ ∘ H₀ = H₁ ∘ S₀` (with **no** alternating signs!). -/
def twoStateOuterCone_mapOfSquare {R : Type u} [CommRing R]
    {A₀ A₁ B₀ B₁ : NatCochainComplex.{u, v} R}
    (S₀ : NatChainMap A₀ A₁) (S₁ : NatChainMap B₀ B₁)
    (H₀ : NatChainMap A₀ B₀) (H₁ : NatChainMap A₁ B₁)
    (hsq : ∀ n : ℕ, (S₁.f n).comp (H₀.f n) = (H₁.f n).comp (S₀.f n)) :
    NatChainMap (twoStateOuterCone S₀) (twoStateOuterCone S₁) where
  f
    | 0 => H₀.f 0
    | k + 1 =>
        ((H₀.f (k + 1)).comp (LinearMap.fst R (A₀.obj (k + 1)) (A₁.obj k))).prod
          ((H₁.f k).comp (LinearMap.snd R (A₀.obj (k + 1)) (A₁.obj k)))
  comm
    | 0 => by
        apply LinearMap.ext; intro a₀
        apply Prod.ext
        · exact LinearMap.congr_fun (H₀.comm 0) a₀
        · exact LinearMap.congr_fun (hsq 0) a₀
    | k + 1 => by
        apply LinearMap.ext; intro ⟨a, b⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (H₀.comm (k + 1)) a
        · have hs := LinearMap.congr_fun (hsq (k + 1)) a
          have hc := LinearMap.congr_fun (H₁.comm k) b
          dsimp only [LinearMap.comp_apply] at hs hc
          change S₁.f (k + 1) (H₀.f (k + 1) a) - B₁.d k (H₁.f k b) =
            H₁.f (k + 1) (S₀.f (k + 1) a - A₁.d k b)
          rw [map_sub, hs, hc]

/-- **Strong Deformation Retraction (`NatStrongDR`)** between `ℕ`-graded cochain complexes `C` and `D`
(`f ∘ g = id`, `g ∘ f + d ∘ hC + hC ∘ d = id`, and side condition `f ∘ hC = 0`), closed under
composition and homological perturbation on `twoStateOuterCone`. -/
structure NatStrongDR {R : Type u} [CommRing R]
    (C D : NatCochainComplex.{u, v} R) where
  f : ∀ n : ℕ, C.obj n →ₗ[R] D.obj n
  g : ∀ n : ℕ, D.obj n →ₗ[R] C.obj n
  f_comm : ∀ n : ℕ, (D.d n).comp (f n) = (f (n + 1)).comp (C.d n)
  g_comm : ∀ n : ℕ, (C.d n).comp (g n) = (g (n + 1)).comp (D.d n)
  hC : ∀ n : ℕ, C.obj (n + 1) →ₗ[R] C.obj n
  gf_zero : (g 0).comp (f 0) + (hC 0).comp (C.d 0) = LinearMap.id
  gf_succ : ∀ n : ℕ,
    (g (n + 1)).comp (f (n + 1)) + (C.d n).comp (hC n) + (hC (n + 1)).comp (C.d (n + 1)) =
      LinearMap.id
  fg_id : ∀ n : ℕ, (f n).comp (g n) = LinearMap.id
  f_hC : ∀ n : ℕ, (f n).comp (hC n) = 0

/-- Forward `NatChainMap` of a `NatStrongDR`. -/
def NatStrongDR.fChainMap {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatStrongDR C D) : NatChainMap C D where
  f := E.f
  comm := E.f_comm

/-- Every `NatStrongDR` is a two-sided `NatChainHomotopyEquiv` with `hD = 0`. -/
def NatStrongDR.toNatChainHomotopyEquiv {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatStrongDR C D) :
    NatChainHomotopyEquiv C D where
  f := E.f
  g := E.g
  f_comm := E.f_comm
  g_comm := E.g_comm
  hC := E.hC
  hD _ := 0
  gf_zero := E.gf_zero
  gf_succ := E.gf_succ
  fg_zero := by simp [E.fg_id 0]
  fg_succ n := by simp [E.fg_id (n + 1)]

/-- Every `NatChainIso` is a `NatStrongDR` with `hC = 0`. -/
def NatStrongDR.ofIso {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatChainIso C D) :
    NatStrongDR C D where
  f n := (E.equiv n).toLinearMap
  g n := (E.equiv n).symm.toLinearMap
  f_comm := E.comm
  g_comm := E.toNatChainHomotopyEquiv.g_comm
  hC _ := 0
  gf_zero := E.toNatChainHomotopyEquiv.gf_zero
  gf_succ := E.toNatChainHomotopyEquiv.gf_succ
  fg_id n := by
    apply LinearMap.ext; intro y
    exact (E.equiv n).apply_symm_apply y
  f_hC _ := by
    apply LinearMap.ext; intro x
    change (E.equiv _).toLinearMap 0 = 0
    exact map_zero _

/-- Composition of `NatStrongDR`s preserves both `f ∘ g = id` and `f ∘ hC = 0`. -/
def NatStrongDR.trans {R : Type u} [CommRing R]
    {A B C : NatCochainComplex.{u, v} R}
    (E₁ : NatStrongDR A B) (E₂ : NatStrongDR B C) :
    NatStrongDR A C where
  f n := (E₂.f n).comp (E₁.f n)
  g n := (E₁.g n).comp (E₂.g n)
  f_comm := (E₁.toNatChainHomotopyEquiv.trans E₂.toNatChainHomotopyEquiv).f_comm
  g_comm := (E₁.toNatChainHomotopyEquiv.trans E₂.toNatChainHomotopyEquiv).g_comm
  hC n := E₁.hC n + (E₁.g n).comp ((E₂.hC n).comp (E₁.f (n + 1)))
  gf_zero := (E₁.toNatChainHomotopyEquiv.trans E₂.toNatChainHomotopyEquiv).gf_zero
  gf_succ := (E₁.toNatChainHomotopyEquiv.trans E₂.toNatChainHomotopyEquiv).gf_succ
  fg_id n := by
    apply LinearMap.ext; intro z
    have h1 := LinearMap.congr_fun (E₁.fg_id n) (E₂.g n z)
    have h2 := LinearMap.congr_fun (E₂.fg_id n) z
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 ⊢
    rw [h1, h2]
  f_hC n := by
    apply LinearMap.ext; intro x
    have h1 := LinearMap.congr_fun (E₁.f_hC n) x
    have hfg := LinearMap.congr_fun (E₁.fg_id n) (E₂.hC n (E₁.f (n + 1) x))
    have h2 := LinearMap.congr_fun (E₂.f_hC n) (E₁.f (n + 1) x)
    dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply,
      LinearMap.id_apply] at h1 hfg h2 ⊢
    rw [map_add, map_add, h1, map_zero, zero_add, hfg, h2]

private def rightSDRF {R : Type u} [CommRing R]
    {A B B' : NatCochainComplex.{u, v} R}
    (Φ : NatChainMap A B) (E : NatStrongDR B B') :
    ∀ n : ℕ, (twoStateOuterCone Φ).obj n →ₗ[R] (twoStateOuterCone (E.fChainMap.comp Φ)).obj n
  | 0 => LinearMap.id
  | k + 1 =>
      (LinearMap.fst R (A.obj (k + 1)) (B.obj k)).prod
        ((E.f k).comp (LinearMap.snd R (A.obj (k + 1)) (B.obj k)))

private def rightSDRG {R : Type u} [CommRing R]
    {A B B' : NatCochainComplex.{u, v} R}
    (Φ : NatChainMap A B) (E : NatStrongDR B B') :
    ∀ n : ℕ, (twoStateOuterCone (E.fChainMap.comp Φ)).obj n →ₗ[R] (twoStateOuterCone Φ).obj n
  | 0 => LinearMap.id
  | k + 1 =>
      (LinearMap.fst R (A.obj (k + 1)) (B'.obj k)).prod
        (((E.g k).comp (LinearMap.snd R (A.obj (k + 1)) (B'.obj k))) +
          ((E.hC k).comp ((Φ.f (k + 1)).comp (LinearMap.fst R (A.obj (k + 1)) (B'.obj k)))))

private def rightSDRH {R : Type u} [CommRing R]
    {A B B' : NatCochainComplex.{u, v} R}
    (Φ : NatChainMap A B) (E : NatStrongDR B B') :
    ∀ n : ℕ, (twoStateOuterCone Φ).obj (n + 1) →ₗ[R] (twoStateOuterCone Φ).obj n
  | 0 => 0
  | k + 1 =>
      (0 : (A.obj (k + 2) × B.obj (k + 1)) →ₗ[R] A.obj (k + 1)).prod
        (-(E.hC k).comp (LinearMap.snd R (A.obj (k + 2)) (B.obj (k + 1))))

/-- **Target-Factor Homological Perturbation / Gaussian Elimination on `twoStateOuterCone`**:
given *any* `Φ : NatChainMap A B` and *any* `E : NatStrongDR B B'`, `twoStateOuterCone Φ`
strong-deformation-retracts (`NatStrongDR`) onto `twoStateOuterCone (E.fChainMap.comp Φ)`. -/
def twoStateOuterCone_rightSDR {R : Type u} [CommRing R]
    {A B B' : NatCochainComplex.{u, v} R}
    (Φ : NatChainMap A B) (E : NatStrongDR B B') :
    NatStrongDR (twoStateOuterCone Φ) (twoStateOuterCone (E.fChainMap.comp Φ)) where
  f := rightSDRF Φ E
  g := rightSDRG Φ E
  f_comm
    | 0 => rfl
    | k + 1 => by
        apply LinearMap.ext; intro ⟨a, b⟩
        apply Prod.ext
        · rfl
        · have hfc := LinearMap.congr_fun (E.f_comm k) b
          dsimp only [LinearMap.comp_apply] at hfc
          change E.f (k + 1) (Φ.f (k + 1) a) - B'.d k (E.f k b) =
            E.f (k + 1) (Φ.f (k + 1) a - B.d k b)
          rw [map_sub, hfc]
  g_comm
    | 0 => by
        apply LinearMap.ext; intro a₀
        let a' : A.obj 0 := a₀
        apply Prod.ext
        · rfl
        · have hphi := LinearMap.congr_fun (Φ.comm 0) a'
          have hgf := LinearMap.congr_fun E.gf_zero (Φ.f 0 a')
          dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at hphi hgf
          change Φ.f 0 a' = E.g 0 (E.f 0 (Φ.f 0 a')) + E.hC 0 (Φ.f 1 (A.d 0 a'))
          rw [← hphi, hgf]
    | k + 1 => by
        apply LinearMap.ext; intro ⟨a, b'⟩
        apply Prod.ext
        · rfl
        · have hphi := LinearMap.congr_fun (Φ.comm (k + 1)) a
          have hgc := LinearMap.congr_fun (E.g_comm k) b'
          have hgf := LinearMap.congr_fun (E.gf_succ k) (Φ.f (k + 1) a)
          dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at hphi hgc hgf
          change Φ.f (k + 1) a - B.d k (E.g k b' + E.hC k (Φ.f (k + 1) a)) =
            E.g (k + 1) (E.f (k + 1) (Φ.f (k + 1) a) - B'.d k b') +
              E.hC (k + 1) (Φ.f (k + 2) (A.d (k + 1) a))
          rw [map_add, map_sub, ← hgc, ← hphi]
          have hrew :
              E.g (k + 1) (E.f (k + 1) (Φ.f (k + 1) a)) - B.d k (E.g k b') +
                E.hC (k + 1) (B.d (k + 1) (Φ.f (k + 1) a)) =
              (E.g (k + 1) (E.f (k + 1) (Φ.f (k + 1) a)) +
                B.d k (E.hC k (Φ.f (k + 1) a)) +
                E.hC (k + 1) (B.d (k + 1) (Φ.f (k + 1) a))) -
                (B.d k (E.g k b') + B.d k (E.hC k (Φ.f (k + 1) a))) := by
            abel
          rw [hrew, hgf]
  hC := rightSDRH Φ E
  gf_zero := by
    apply LinearMap.ext; intro a₀
    let a' : A.obj 0 := a₀
    change a' + 0 = a'
    exact add_zero a'
  gf_succ
    | 0 => by
        apply LinearMap.ext; intro ⟨a, b⟩
        apply Prod.ext
        · change a + A.d 0 0 + 0 = a
          rw [map_zero, add_zero, add_zero]
        · have hgf := LinearMap.congr_fun E.gf_zero b
          dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hgf
          change (E.g 0 (E.f 0 b) + E.hC 0 (Φ.f 1 a)) + Φ.f 0 0 +
            (-E.hC 0 (Φ.f 1 a - B.d 0 b)) = b
          rw [map_zero, add_zero, map_sub, neg_sub]
          have hrew :
              (E.g 0 (E.f 0 b) + E.hC 0 (Φ.f 1 a)) +
                (E.hC 0 (B.d 0 b) - E.hC 0 (Φ.f 1 a)) =
              E.g 0 (E.f 0 b) + E.hC 0 (B.d 0 b) := by
            abel
          rw [hrew, hgf]
    | k + 1 => by
        apply LinearMap.ext; intro ⟨a, b⟩
        apply Prod.ext
        · change a + A.d (k + 1) 0 + 0 = a
          rw [map_zero, add_zero, add_zero]
        · have hgf := LinearMap.congr_fun (E.gf_succ k) b
          dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hgf
          change (E.g (k + 1) (E.f (k + 1) b) + E.hC (k + 1) (Φ.f (k + 2) a)) +
            (Φ.f (k + 1) 0 - B.d k (-E.hC k b)) +
            (-E.hC (k + 1) (Φ.f (k + 2) a - B.d (k + 1) b)) = b
          rw [map_zero, map_neg, zero_sub, neg_neg, map_sub, neg_sub]
          have hrew :
              (E.g (k + 1) (E.f (k + 1) b) + E.hC (k + 1) (Φ.f (k + 2) a)) +
                B.d k (E.hC k b) +
                (E.hC (k + 1) (B.d (k + 1) b) - E.hC (k + 1) (Φ.f (k + 2) a)) =
              E.g (k + 1) (E.f (k + 1) b) + B.d k (E.hC k b) +
                E.hC (k + 1) (B.d (k + 1) b) := by
            abel
          rw [hrew, hgf]
  fg_id
    | 0 => rfl
    | k + 1 => by
        apply LinearMap.ext; intro ⟨a, b'⟩
        apply Prod.ext
        · rfl
        · have hfg := LinearMap.congr_fun (E.fg_id k) b'
          have hfh := LinearMap.congr_fun (E.f_hC k) (Φ.f (k + 1) a)
          dsimp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at hfg hfh
          change E.f k (E.g k b' + E.hC k (Φ.f (k + 1) a)) = b'
          rw [map_add, hfg, hfh, add_zero]
  f_hC
    | 0 => by
        apply LinearMap.ext; intro p
        let p' : A.obj 1 × B.obj 0 := p
        change (0 : A.obj 0) = 0
        rfl
    | k + 1 => by
        apply LinearMap.ext; intro ⟨a, b⟩
        apply Prod.ext
        · rfl
        · have hfh := LinearMap.congr_fun (E.f_hC k) b
          dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hfh
          change E.f k (-E.hC k b) = 0
          rw [map_neg, hfh, neg_zero]

/-- **Universal Reidemeister-I Right-Curl Merge Mapping-Cone SDR (`outerCircleMergeCone_sdr`)**:
for *every* cochain complex `C : NatCochainComplex R` and endomorphism `αX : NatChainEndo C`,
`twoStateOuterCone (outerCircleMergeNatMap αX)` strong-deformation-retracts (`NatStrongDR`) onto `C`
over *every* commutative ring `R` (with zero division and zero degree shift). -/
def outerCircleMergeCone_sdr {R : Type u} [CommRing R]
    {C : NatCochainComplex.{u, v} R} (αX : NatChainEndo C) :
    NatStrongDR (twoStateOuterCone (outerCircleMergeNatMap αX)) C where
  f
    | 0 =>
        { toFun := fun φ => φ (ULift.up 1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    | k + 1 =>
        { toFun := fun p =>
            (p : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj (k + 1) × C.obj k).1
              (ULift.up 1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
  g
    | 0 =>
        { toFun := fun z idx => if idx.down = 0 then -αX.f 0 z else z
          map_add' := fun x y => by
            funext idx
            change (if idx.down = 0 then -αX.f 0 (x + y) else x + y) =
              (if idx.down = 0 then -αX.f 0 x else x) +
              (if idx.down = 0 then -αX.f 0 y else y)
            split_ifs
            · rw [map_add]; abel
            · rfl
          map_smul' := fun r x => by
            funext idx
            change (if idx.down = 0 then -αX.f 0 (r • x) else r • x) =
              r • (if idx.down = 0 then -αX.f 0 x else x)
            split_ifs
            · rw [map_smul, smul_neg]
            · rfl }
    | k + 1 =>
        { toFun := fun z =>
            ((fun idx => if idx.down = 0 then -αX.f (k + 1) z else z :
                (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj (k + 1)),
             (0 : C.obj k))
          map_add' := fun x y => by
            apply Prod.ext
            · funext idx
              change (if idx.down = 0 then -αX.f (k + 1) (x + y) else x + y) =
                (if idx.down = 0 then -αX.f (k + 1) x else x) +
                (if idx.down = 0 then -αX.f (k + 1) y else y)
              split_ifs
              · rw [map_add]; abel
              · rfl
            · exact (add_zero 0).symm
          map_smul' := fun r x => by
            apply Prod.ext
            · funext idx
              change (if idx.down = 0 then -αX.f (k + 1) (r • x) else r • x) =
                r • (if idx.down = 0 then -αX.f (k + 1) x else x)
              split_ifs
              · rw [map_smul, smul_neg]
              · rfl
            · exact (smul_zero r).symm }
  f_comm
    | 0 => rfl
    | k + 1 => rfl
  g_comm
    | 0 => by
        apply LinearMap.ext; intro z
        apply Prod.ext
        · funext idx
          have hc := LinearMap.congr_fun (αX.comm 0) z
          dsimp only [LinearMap.comp_apply] at hc
          change C.d 0 (if idx.down = 0 then -αX.f 0 z else z) =
            (if idx.down = 0 then -αX.f 1 (C.d 0 z) else C.d 0 z)
          split_ifs
          · rw [map_neg, hc]
          · rfl
        · change (-αX.f 0 z) + αX.f 0 z = 0
          abel
    | k + 1 => by
        apply LinearMap.ext; intro z
        apply Prod.ext
        · funext idx
          have hc := LinearMap.congr_fun (αX.comm (k + 1)) z
          dsimp only [LinearMap.comp_apply] at hc
          change C.d (k + 1) (if idx.down = 0 then -αX.f (k + 1) z else z) =
            (if idx.down = 0 then -αX.f (k + 2) (C.d (k + 1) z) else C.d (k + 1) z)
          split_ifs
          · rw [map_neg, hc]
          · rfl
        · change ((-αX.f (k + 1) z) + αX.f (k + 1) z) - C.d k 0 = 0
          rw [map_zero, sub_zero]; abel
  hC
    | 0 =>
        { toFun := fun p idx =>
            if idx.down = 0 then
              (p : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj 1 × C.obj 0).2
            else 0
          map_add' := fun p q => by
            funext idx
            let p' : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj 1 × C.obj 0 := p
            let q' : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj 1 × C.obj 0 := q
            change (if idx.down = 0 then p'.2 + q'.2 else 0) =
              (if idx.down = 0 then p'.2 else 0) + (if idx.down = 0 then q'.2 else 0)
            split_ifs
            · rfl
            · exact (add_zero 0).symm
          map_smul' := fun r p => by
            funext idx
            let p' : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj 1 × C.obj 0 := p
            change (if idx.down = 0 then r • p'.2 else 0) =
              r • (if idx.down = 0 then p'.2 else 0)
            split_ifs
            · rfl
            · exact (smul_zero r).symm }
    | k + 1 =>
        { toFun := fun p =>
            ((fun idx =>
                if idx.down = 0 then
                  (p : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj (k + 2) ×
                    C.obj (k + 1)).2
                else 0 :
                (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj (k + 1)),
             (0 : C.obj k))
          map_add' := fun p q => by
            apply Prod.ext
            · funext idx
              let p' : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj (k + 2) ×
                C.obj (k + 1) := p
              let q' : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj (k + 2) ×
                C.obj (k + 1) := q
              change (if idx.down = 0 then p'.2 + q'.2 else 0) =
                (if idx.down = 0 then p'.2 else 0) + (if idx.down = 0 then q'.2 else 0)
              split_ifs
              · rfl
              · exact (add_zero 0).symm
            · exact (add_zero 0).symm
          map_smul' := fun r p => by
            apply Prod.ext
            · funext idx
              let p' : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj (k + 2) ×
                C.obj (k + 1) := p
              change (if idx.down = 0 then r • p'.2 else 0) =
                r • (if idx.down = 0 then p'.2 else 0)
              split_ifs
              · rfl
              · exact (smul_zero r).symm
            · exact (smul_zero r).symm }
  gf_zero := by
    apply LinearMap.ext; intro φ; funext ⟨i⟩
    fin_cases i
    · change (-αX.f 0 (φ (ULift.up 1))) + (φ (ULift.up 0) + αX.f 0 (φ (ULift.up 1))) =
        φ (ULift.up 0)
      abel
    · change φ (ULift.up 1) + 0 = φ (ULift.up 1)
      exact add_zero _
  gf_succ
    | 0 => by
        apply LinearMap.ext; intro ⟨ψ, y⟩
        apply Prod.ext
        · funext ⟨i⟩
          fin_cases i
          · change (-αX.f 1 (ψ (ULift.up 1))) + C.d 0 y +
              ((ψ (ULift.up 0) + αX.f 1 (ψ (ULift.up 1))) - C.d 0 y) = ψ (ULift.up 0)
            abel
          · change ψ (ULift.up 1) + C.d 0 0 + 0 = ψ (ULift.up 1)
            rw [map_zero, add_zero, add_zero]
        · change 0 + (y + αX.f 0 0) + 0 = y
          rw [map_zero, add_zero, zero_add, add_zero]
    | k + 1 => by
        apply LinearMap.ext; intro ⟨ψ, y⟩
        apply Prod.ext
        · funext ⟨i⟩
          fin_cases i
          · change (-αX.f (k + 2) (ψ (ULift.up 1))) + C.d (k + 1) y +
              ((ψ (ULift.up 0) + αX.f (k + 2) (ψ (ULift.up 1))) - C.d (k + 1) y) =
              ψ (ULift.up 0)
            abel
          · change ψ (ULift.up 1) + C.d (k + 1) 0 + 0 = ψ (ULift.up 1)
            rw [map_zero, add_zero, add_zero]
        · change 0 + ((y + αX.f (k + 1) 0) - C.d k 0) + 0 = y
          rw [map_zero, map_zero, sub_zero, add_zero, zero_add, add_zero]
  fg_id
    | 0 => rfl
    | k + 1 => rfl
  f_hC
    | 0 => rfl
    | k + 1 => rfl

/-- **Universal Reidemeister-I Left-Curl Split Mapping-Cone SDR (`outerCircleSplitCone_sdr`)**:
for *every* cochain complex `C : NatCochainComplex R` and endomorphism `αXh : NatChainEndo C`,
`twoStateOuterCone (outerCircleSplitNatMap αXh)` strong-deformation-retracts (`NatStrongDR`) onto
`shiftSuccNatComplex C` (`C[-1]`) over *every* commutative ring `R`. -/
def outerCircleSplitCone_sdr {R : Type u} [CommRing R]
    {C : NatCochainComplex.{u, v} R} (αXh : NatChainEndo C) :
    NatStrongDR (twoStateOuterCone (outerCircleSplitNatMap αXh)) (shiftSuccNatComplex C) where
  f
    | 0 => 0
    | k + 1 =>
        { toFun := fun p =>
            let p' : C.obj (k + 1) × (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj k := p
            ((-1 : R) ^ k • (p'.2 (ULift.up 0) - αXh.f k (p'.2 (ULift.up 1))) : C.obj k)
          map_add' := fun p q => by
            let p' : C.obj (k + 1) × (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj k := p
            let q' : C.obj (k + 1) × (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj k := q
            change ((-1 : R) ^ k •
                ((p'.2 (ULift.up 0) + q'.2 (ULift.up 0)) -
                  αXh.f k (p'.2 (ULift.up 1) + q'.2 (ULift.up 1))) : C.obj k) =
              (-1 : R) ^ k • (p'.2 (ULift.up 0) - αXh.f k (p'.2 (ULift.up 1))) +
              (-1 : R) ^ k • (q'.2 (ULift.up 0) - αXh.f k (q'.2 (ULift.up 1)))
            rw [map_add, ← smul_add]; congr 1; abel
          map_smul' := fun r p => by
            let p' : C.obj (k + 1) × (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj k := p
            change ((-1 : R) ^ k •
                (r • p'.2 (ULift.up 0) - αXh.f k (r • p'.2 (ULift.up 1))) : C.obj k) =
              r • ((-1 : R) ^ k • (p'.2 (ULift.up 0) - αXh.f k (p'.2 (ULift.up 1))))
            rw [map_smul, ← smul_sub, smul_smul, mul_comm, ← smul_smul] }
  g
    | 0 => 0
    | k + 1 =>
        { toFun := fun z =>
            let z' : C.obj k := z
            ((0 : C.obj (k + 1)),
             (fun idx => if idx.down = 0 then (-1 : R) ^ k • z' else 0 :
               (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj k))
          map_add' := fun x y => by
            let x' : C.obj k := x
            let y' : C.obj k := y
            apply Prod.ext
            · exact (add_zero 0).symm
            · funext idx
              change (if idx.down = 0 then (-1 : R) ^ k • (x' + y') else 0) =
                (if idx.down = 0 then (-1 : R) ^ k • x' else 0) +
                (if idx.down = 0 then (-1 : R) ^ k • y' else 0)
              split_ifs
              · exact smul_add _ _ _
              · exact (add_zero 0).symm
          map_smul' := fun r x => by
            let x' : C.obj k := x
            apply Prod.ext
            · exact (smul_zero r).symm
            · funext idx
              change (if idx.down = 0 then (-1 : R) ^ k • (r • x') else 0) =
                r • (if idx.down = 0 then (-1 : R) ^ k • x' else 0)
              split_ifs
              · rw [smul_smul, mul_comm, ← smul_smul]
              · exact (smul_zero r).symm }
  f_comm
    | 0 => by
        apply LinearMap.ext; intro x
        change (0 : C.obj 0) = (-1 : R) ^ 0 • (αXh.f 0 x - αXh.f 0 x)
        rw [sub_self, smul_zero]
    | k + 1 => by
        apply LinearMap.ext; intro ⟨x, φ⟩
        have hc := LinearMap.congr_fun (αXh.comm k) (φ (ULift.up 1))
        dsimp only [LinearMap.comp_apply] at hc
        change C.d k ((-1 : R) ^ k • (φ (ULift.up 0) - αXh.f k (φ (ULift.up 1)))) =
          (-1 : R) ^ (k + 1) •
            ((αXh.f (k + 1) x - C.d k (φ (ULift.up 0))) -
              αXh.f (k + 1) (x - C.d k (φ (ULift.up 1))))
        rw [map_smul, map_sub, map_sub, ← hc]
        have hsub :
            (αXh.f (k + 1) x - C.d k (φ (ULift.up 0))) -
              (αXh.f (k + 1) x - C.d k (αXh.f k (φ (ULift.up 1)))) =
            -(C.d k (φ (ULift.up 0)) - C.d k (αXh.f k (φ (ULift.up 1)))) := by
          abel
        rw [hsub, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg]
  g_comm
    | 0 => by
        apply LinearMap.ext; intro _
        apply Prod.ext
        · exact map_zero (C.d 0)
        · funext idx
          change (if idx.down = 0 then αXh.f 0 0 else 0) =
            (if idx.down = 0 then (-1 : R) ^ 0 • (0 : C.obj 0) else 0)
          split_ifs
          · rw [map_zero, smul_zero]
          · rfl
    | k + 1 => by
        apply LinearMap.ext; intro z
        let z' : C.obj k := z
        apply Prod.ext
        · exact map_zero (C.d (k + 1))
        · funext idx
          change (if idx.down = 0 then αXh.f (k + 1) 0 else 0) -
              C.d k (if idx.down = 0 then (-1 : R) ^ k • z' else 0) =
            (if idx.down = 0 then (-1 : R) ^ (k + 1) • C.d k z' else 0)
          split_ifs
          · rw [map_zero, zero_sub, map_smul, pow_succ, mul_neg_one, neg_smul]
          · rw [map_zero, sub_zero]
  hC
    | 0 =>
        { toFun := fun p =>
            (p : C.obj 1 × (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj 0).2 (ULift.up 1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    | k + 1 =>
        { toFun := fun p =>
            (((p : C.obj (k + 2) ×
                (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj (k + 1)).2 (ULift.up 1)),
             (0 : (indexedTensorNatComplex (ULift.{v} (Fin 2)) C).obj k))
          map_add' := fun _ _ => by
            apply Prod.ext
            · rfl
            · exact (add_zero 0).symm
          map_smul' := fun r _ => by
            apply Prod.ext
            · rfl
            · exact (smul_zero r).symm }
  gf_zero := by
    apply LinearMap.ext; intro x
    change 0 + x = x
    exact zero_add x
  gf_succ
    | 0 => by
        apply LinearMap.ext; intro ⟨x, φ⟩
        apply Prod.ext
        · change 0 + C.d 0 (φ (ULift.up 1)) + (x - C.d 0 (φ (ULift.up 1))) = x
          abel
        · funext ⟨i⟩
          fin_cases i
          · change (-1 : R) ^ 0 • ((-1 : R) ^ 0 • (φ (ULift.up 0) - αXh.f 0 (φ (ULift.up 1)))) +
              αXh.f 0 (φ (ULift.up 1)) + 0 = φ (ULift.up 0)
            simp
          · change 0 + φ (ULift.up 1) + 0 = φ (ULift.up 1)
            simp
    | k + 1 => by
        apply LinearMap.ext; intro ⟨x, φ⟩
        apply Prod.ext
        · change 0 + C.d (k + 1) (φ (ULift.up 1)) + (x - C.d (k + 1) (φ (ULift.up 1))) = x
          abel
        · funext ⟨i⟩
          fin_cases i
          · have hsign : (-1 : R) ^ (k + 1) * (-1 : R) ^ (k + 1) = 1 := by
              rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
            change (-1 : R) ^ (k + 1) •
                ((-1 : R) ^ (k + 1) • (φ (ULift.up 0) - αXh.f (k + 1) (φ (ULift.up 1)))) +
              (αXh.f (k + 1) (φ (ULift.up 1)) - C.d k 0) + 0 = φ (ULift.up 0)
            rw [smul_smul, hsign, one_smul, map_zero, sub_zero, add_zero]
            abel
          · change 0 + (φ (ULift.up 1) - C.d k 0) + 0 = φ (ULift.up 1)
            rw [map_zero, sub_zero, zero_add, add_zero]
  fg_id
    | 0 => by apply LinearMap.ext; intro u; cases u; rfl
    | k + 1 => by
        apply LinearMap.ext; intro z
        let z' : C.obj k := z
        have hsign : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        change (-1 : R) ^ k • ((-1 : R) ^ k • z' - αXh.f k 0) = z'
        rw [map_zero, sub_zero, smul_smul, hsign, one_smul]
  f_hC
    | 0 => by apply LinearMap.ext; intro _; rfl
    | k + 1 => by
        apply LinearMap.ext; intro _
        change ((-1 : R) ^ k • ((0 : C.obj k) - αXh.f k 0) : C.obj k) = 0
        rw [map_zero, sub_zero, smul_zero]

/-- Canonical first-factor projection `NatChainMap (twoStateOuterCone S) A` (`(a, b) ↦ a`). -/
def coneFirstProjChainMap {R : Type u} [CommRing R]
    {A B : NatCochainComplex.{u, v} R} (S : NatChainMap A B) :
    NatChainMap (twoStateOuterCone S) A where
  f
    | 0 => LinearMap.id
    | k + 1 => LinearMap.fst R (A.obj (k + 1)) (B.obj k)
  comm
    | 0 => rfl
    | _ + 1 => rfl

/-- **Universal Second-Step Mapping-Cone SDR (`coneFirstProj_sdr`)**:
for *any* `S : NatChainMap A B`, the iterated cone `twoStateOuterCone (coneFirstProjChainMap S)`
strong-deformation-retracts (`NatStrongDR`) onto `shiftSuccNatComplex B` (`B[-1]`), eliminating
`A` completely without division over *every* commutative ring `R`. -/
def coneFirstProj_sdr {R : Type u} [CommRing R]
    {A B : NatCochainComplex.{u, v} R} (S : NatChainMap A B) :
    NatStrongDR (twoStateOuterCone (coneFirstProjChainMap S)) (shiftSuccNatComplex B) where
  f
    | 0 => 0
    | k + 1 =>
        { toFun := fun p =>
            let p' : (A.obj (k + 1) × B.obj k) × A.obj k := p
            ((-1 : R) ^ k • (p'.1.2 - S.f k p'.2) : B.obj k)
          map_add' := fun p q => by
            let p' : (A.obj (k + 1) × B.obj k) × A.obj k := p
            let q' : (A.obj (k + 1) × B.obj k) × A.obj k := q
            change ((-1 : R) ^ k • ((p'.1.2 + q'.1.2) - S.f k (p'.2 + q'.2)) : B.obj k) =
              (-1 : R) ^ k • (p'.1.2 - S.f k p'.2) + (-1 : R) ^ k • (q'.1.2 - S.f k q'.2)
            rw [map_add, ← smul_add]; congr 1; abel
          map_smul' := fun r p => by
            let p' : (A.obj (k + 1) × B.obj k) × A.obj k := p
            change ((-1 : R) ^ k • (r • p'.1.2 - S.f k (r • p'.2)) : B.obj k) =
              r • ((-1 : R) ^ k • (p'.1.2 - S.f k p'.2))
            rw [map_smul, ← smul_sub, smul_smul, mul_comm, ← smul_smul] }
  g
    | 0 => 0
    | k + 1 =>
        { toFun := fun w =>
            let w' : B.obj k := w
            ((((0 : A.obj (k + 1)), (-1 : R) ^ k • w') : A.obj (k + 1) × B.obj k),
             (0 : A.obj k))
          map_add' := fun x y => by
            let x' : B.obj k := x
            let y' : B.obj k := y
            apply Prod.ext
            · apply Prod.ext
              · exact (add_zero 0).symm
              · exact smul_add _ _ _
            · exact (add_zero 0).symm
          map_smul' := fun r x => by
            let x' : B.obj k := x
            change ((((0 : A.obj (k + 1)), (-1 : R) ^ k • (r • x')) : A.obj (k + 1) × B.obj k),
                (0 : A.obj k)) =
              (((r • (0 : A.obj (k + 1)), r • ((-1 : R) ^ k • x')) : A.obj (k + 1) × B.obj k),
                r • (0 : A.obj k))
            apply Prod.ext
            · apply Prod.ext
              · exact (smul_zero r).symm
              · rw [smul_smul, mul_comm, ← smul_smul]
            · exact (smul_zero r).symm }
  f_comm
    | 0 => by
        apply LinearMap.ext; intro a₀
        change (0 : B.obj 0) = (-1 : R) ^ 0 • (S.f 0 a₀ - S.f 0 a₀)
        rw [sub_self, smul_zero]
    | k + 1 => by
        apply LinearMap.ext; intro ⟨⟨x, y⟩, z⟩
        have hs := LinearMap.congr_fun (S.comm k) z
        dsimp only [LinearMap.comp_apply] at hs
        change B.d k ((-1 : R) ^ k • (y - S.f k z)) =
          (-1 : R) ^ (k + 1) • ((S.f (k + 1) x - B.d k y) - S.f (k + 1) (x - A.d k z))
        rw [map_smul, map_sub, map_sub, ← hs]
        have hsub :
            (S.f (k + 1) x - B.d k y) - (S.f (k + 1) x - B.d k (S.f k z)) =
            -(B.d k y - B.d k (S.f k z)) := by
          abel
        rw [hsub, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg]
  g_comm
    | 0 => by
        apply LinearMap.ext; intro _
        apply Prod.ext
        · apply Prod.ext
          · exact map_zero (A.d 0)
          · change S.f 0 0 = (-1 : R) ^ 0 • (0 : B.obj 0)
            rw [map_zero, smul_zero]
        · rfl
    | k + 1 => by
        apply LinearMap.ext; intro w
        let w' : B.obj k := w
        apply Prod.ext
        · apply Prod.ext
          · exact map_zero (A.d (k + 1))
          · change S.f (k + 1) 0 - B.d k ((-1 : R) ^ k • w') =
              (-1 : R) ^ (k + 1) • B.d k w'
            rw [map_zero, zero_sub, map_smul, pow_succ, mul_neg_one, neg_smul]
        · change (0 : A.obj (k + 1)) - A.d k 0 = 0
          rw [map_zero, sub_zero]
  hC
    | 0 =>
        { toFun := fun p => (p : (A.obj 1 × B.obj 0) × A.obj 0).2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    | k + 1 =>
        { toFun := fun p =>
            (((((p : (A.obj (k + 2) × B.obj (k + 1)) × A.obj (k + 1)).2), (0 : B.obj k)) :
               A.obj (k + 1) × B.obj k),
             (0 : A.obj k))
          map_add' := fun _ _ => by
            apply Prod.ext
            · apply Prod.ext
              · rfl
              · exact (add_zero 0).symm
            · exact (add_zero 0).symm
          map_smul' := fun r _ => by
            apply Prod.ext
            · apply Prod.ext
              · rfl
              · exact (smul_zero r).symm
            · exact (smul_zero r).symm }
  gf_zero := by
    apply LinearMap.ext; intro a₀
    change 0 + a₀ = a₀
    exact zero_add a₀
  gf_succ
    | 0 => by
        apply LinearMap.ext; intro ⟨⟨x, y⟩, z⟩
        apply Prod.ext
        · apply Prod.ext
          · change 0 + A.d 0 z + (x - A.d 0 z) = x; abel
          · change (-1 : R) ^ 0 • ((-1 : R) ^ 0 • (y - S.f 0 z)) + S.f 0 z + 0 = y
            simp
        · change 0 + z + 0 = z; simp
    | k + 1 => by
        apply LinearMap.ext; intro ⟨⟨x, y⟩, z⟩
        apply Prod.ext
        · apply Prod.ext
          · change 0 + A.d (k + 1) z + (x - A.d (k + 1) z) = x; abel
          · have hsign : (-1 : R) ^ (k + 1) * (-1 : R) ^ (k + 1) = 1 := by
              rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
            change (-1 : R) ^ (k + 1) • ((-1 : R) ^ (k + 1) • (y - S.f (k + 1) z)) +
              (S.f (k + 1) z - B.d k 0) + 0 = y
            rw [smul_smul, hsign, one_smul, map_zero, sub_zero, add_zero]; abel
        · change 0 + (z - A.d k 0) + 0 = z
          rw [map_zero, sub_zero, zero_add, add_zero]
  fg_id
    | 0 => by apply LinearMap.ext; intro u; cases u; rfl
    | k + 1 => by
        apply LinearMap.ext; intro w
        let w' : B.obj k := w
        have hsign : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        change (-1 : R) ^ k • ((-1 : R) ^ k • w' - S.f k 0) = w'
        rw [map_zero, sub_zero, smul_smul, hsign, one_smul]
  f_hC
    | 0 => by apply LinearMap.ext; intro _; rfl
    | k + 1 => by
        apply LinearMap.ext; intro _
        change ((-1 : R) ^ k • ((0 : B.obj k) - S.f k 0) : B.obj k) = 0
        rw [map_zero, sub_zero, smul_zero]

/-- **Universal 2D Bigon-Square Reidemeister-II SDR (`r2TwoSquareBigon_sdr`)**:
for any commuting 2D square of cochain complexes `(U, D)` with a bigon vertex `U ⊗ A` (`(0, 1)`)
splitting out of `(0, 0) = U` (`outerCircleSplitNatMap αXh`) and merging into `(1, 1) = U`
(`outerCircleMergeNatMap αX`), the 2-fold cone contracts via division-free Gaussian elimination
directly onto `shiftSuccNatComplex D` (`D[-1]`). -/
def r2TwoSquareBigon_sdr {R : Type u} [CommRing R]
    {U D : NatCochainComplex.{u, v} R}
    (S_bot : NatChainMap U D)
    (S_right : NatChainMap D U)
    (αX αXh : NatChainEndo U)
    (hsq : ∀ n : ℕ,
      ((outerCircleMergeNatMap αX).f n).comp ((outerCircleSplitNatMap αXh).f n) =
        (S_right.f n).comp (S_bot.f n)) :
    NatStrongDR
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare S_bot (outerCircleMergeNatMap αX)
          (outerCircleSplitNatMap αXh) S_right hsq))
      (shiftSuccNatComplex D) :=
  let Φ := twoStateOuterCone_mapOfSquare S_bot (outerCircleMergeNatMap αX)
    (outerCircleSplitNatMap αXh) S_right hsq
  let E_top := outerCircleMergeCone_sdr αX
  let E_step1 := twoStateOuterCone_rightSDR Φ E_top
  have hproj : ∀ n : ℕ, (E_top.fChainMap.comp Φ).f n = (coneFirstProjChainMap S_bot).f n := by
    intro n
    cases n with
    | zero =>
        apply LinearMap.ext; intro u; rfl
    | succ k =>
        apply LinearMap.ext; intro ⟨u, d⟩; rfl
  (E_step1.trans (NatStrongDR.ofIso (twoStateOuterCone_congrIso hproj))).trans
    (coneFirstProj_sdr S_bot)

/-- Connecting `NatChainMap` from `Half0 = Cone(Cone(u₁) → Cone(m₂₁))` into `shiftSuccNatComplex W₂`
forming the 5-summand Bar-Natan reduced Reidemeister-III complex. -/
def r3Reduced5ConnectingMap {R : Type u} [CommRing R]
    {A₀ U₁ U₂ W₁ W₂ : NatCochainComplex.{u, v} R}
    (u₁ : NatChainMap A₀ U₁) (u₂ : NatChainMap A₀ U₂)
    (m₁₁ : NatChainMap U₁ W₁) (m₂₁ : NatChainMap U₂ W₁)
    (m₁₂ : NatChainMap U₁ W₂) (m₂₂ : NatChainMap U₂ W₂)
    (hsq₁ : ∀ n : ℕ, (m₂₁.f n).comp (u₂.f n) = (m₁₁.f n).comp (u₁.f n))
    (hsq₂ : ∀ n : ℕ, (m₂₂.f n).comp (u₂.f n) = (m₁₂.f n).comp (u₁.f n)) :
    NatChainMap
      (twoStateOuterCone (twoStateOuterCone_mapOfSquare u₁ m₂₁ u₂ m₁₁ hsq₁))
      (shiftSuccNatComplex W₂) where
  f
    | 0 => 0
    | 1 =>
        { toFun := fun p =>
            let p' : (A₀.obj 1 × U₁.obj 0) × U₂.obj 0 := p
            (m₁₂.f 0 p'.1.2 - m₂₂.f 0 p'.2 : W₂.obj 0)
          map_add' := fun p q => by
            let p' : (A₀.obj 1 × U₁.obj 0) × U₂.obj 0 := p
            let q' : (A₀.obj 1 × U₁.obj 0) × U₂.obj 0 := q
            change (m₁₂.f 0 (p'.1.2 + q'.1.2) - m₂₂.f 0 (p'.2 + q'.2) : W₂.obj 0) =
              (m₁₂.f 0 p'.1.2 - m₂₂.f 0 p'.2) + (m₁₂.f 0 q'.1.2 - m₂₂.f 0 q'.2)
            rw [map_add, map_add]; abel
          map_smul' := fun r p => by
            let p' : (A₀.obj 1 × U₁.obj 0) × U₂.obj 0 := p
            change (m₁₂.f 0 (r • p'.1.2) - m₂₂.f 0 (r • p'.2) : W₂.obj 0) =
              r • (m₁₂.f 0 p'.1.2 - m₂₂.f 0 p'.2)
            rw [map_smul, map_smul, smul_sub] }
    | m + 2 =>
        { toFun := fun p =>
            let p' : (A₀.obj (m + 2) × U₁.obj (m + 1)) × (U₂.obj (m + 1) × W₁.obj m) := p
            ((-1 : R) ^ (m + 1) • (m₁₂.f (m + 1) p'.1.2 - m₂₂.f (m + 1) p'.2.1) : W₂.obj (m + 1))
          map_add' := fun p q => by
            let p' : (A₀.obj (m + 2) × U₁.obj (m + 1)) × (U₂.obj (m + 1) × W₁.obj m) := p
            let q' : (A₀.obj (m + 2) × U₁.obj (m + 1)) × (U₂.obj (m + 1) × W₁.obj m) := q
            change ((-1 : R) ^ (m + 1) •
                (m₁₂.f (m + 1) (p'.1.2 + q'.1.2) - m₂₂.f (m + 1) (p'.2.1 + q'.2.1)) :
                W₂.obj (m + 1)) =
              (-1 : R) ^ (m + 1) • (m₁₂.f (m + 1) p'.1.2 - m₂₂.f (m + 1) p'.2.1) +
              (-1 : R) ^ (m + 1) • (m₁₂.f (m + 1) q'.1.2 - m₂₂.f (m + 1) q'.2.1)
            rw [map_add, map_add, ← smul_add]; congr 1; abel
          map_smul' := fun r p => by
            let p' : (A₀.obj (m + 2) × U₁.obj (m + 1)) × (U₂.obj (m + 1) × W₁.obj m) := p
            change ((-1 : R) ^ (m + 1) •
                (m₁₂.f (m + 1) (r • p'.1.2) - m₂₂.f (m + 1) (r • p'.2.1)) : W₂.obj (m + 1)) =
              r • ((-1 : R) ^ (m + 1) • (m₁₂.f (m + 1) p'.1.2 - m₂₂.f (m + 1) p'.2.1))
            rw [map_smul, map_smul, ← smul_sub, smul_smul, mul_comm, ← smul_smul] }
  comm
    | 0 => by
        apply LinearMap.ext; intro a₀
        let a' : A₀.obj 0 := a₀
        have hs := LinearMap.congr_fun (hsq₂ 0) a'
        dsimp only [LinearMap.comp_apply] at hs
        change (0 : W₂.obj 0) = m₁₂.f 0 (u₁.f 0 a') - m₂₂.f 0 (u₂.f 0 a')
        rw [hs, sub_self]
    | 1 => by
        apply LinearMap.ext; intro ⟨⟨a, x₁⟩, x₂⟩
        let x₂' : U₂.obj 0 := x₂
        have hs := LinearMap.congr_fun (hsq₂ 1) a
        have hc₁ := LinearMap.congr_fun (m₁₂.comm 0) x₁
        have hc₂ := LinearMap.congr_fun (m₂₂.comm 0) x₂'
        dsimp only [LinearMap.comp_apply] at hs hc₁ hc₂
        change W₂.d 0 (m₁₂.f 0 x₁ - m₂₂.f 0 x₂') =
          (-1 : R) ^ 1 •
            (m₁₂.f 1 (u₁.f 1 a - U₁.d 0 x₁) - m₂₂.f 1 (u₂.f 1 a - U₂.d 0 x₂'))
        rw [map_sub, map_sub, map_sub, hs, ← hc₁, ← hc₂, pow_one, neg_one_smul]
        abel
    | m + 2 => by
        apply LinearMap.ext; intro ⟨⟨a, x₁⟩, ⟨x₂, w₁⟩⟩
        have hs := LinearMap.congr_fun (hsq₂ (m + 2)) a
        have hc₁ := LinearMap.congr_fun (m₁₂.comm (m + 1)) x₁
        have hc₂ := LinearMap.congr_fun (m₂₂.comm (m + 1)) x₂
        dsimp only [LinearMap.comp_apply] at hs hc₁ hc₂
        change W₂.d (m + 1) ((-1 : R) ^ (m + 1) • (m₁₂.f (m + 1) x₁ - m₂₂.f (m + 1) x₂)) =
          (-1 : R) ^ (m + 2) •
            (m₁₂.f (m + 2) (u₁.f (m + 2) a - U₁.d (m + 1) x₁) -
              m₂₂.f (m + 2) (u₂.f (m + 2) a - U₂.d (m + 1) x₂))
        rw [map_smul, map_sub, map_sub, map_sub, hs, ← hc₁, ← hc₂]
        have hsub :
            (m₁₂.f (m + 2) (u₁.f (m + 2) a) - W₂.d (m + 1) (m₁₂.f (m + 1) x₁)) -
              (m₁₂.f (m + 2) (u₁.f (m + 2) a) - W₂.d (m + 1) (m₂₂.f (m + 1) x₂)) =
            -(W₂.d (m + 1) (m₁₂.f (m + 1) x₁) - W₂.d (m + 1) (m₂₂.f (m + 1) x₂)) := by
          abel
        rw [hsub, pow_succ (-1 : R) (m + 1), mul_neg_one, neg_smul, smul_neg, neg_neg]

/-- 5-summand Bar-Natan reduced Reidemeister-III cochain complex
`Cone(r3Reduced5ConnectingMap u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂)`. -/
def r3Reduced5Complex {R : Type u} [CommRing R]
    {A₀ U₁ U₂ W₁ W₂ : NatCochainComplex.{u, v} R}
    (u₁ : NatChainMap A₀ U₁) (u₂ : NatChainMap A₀ U₂)
    (m₁₁ : NatChainMap U₁ W₁) (m₂₁ : NatChainMap U₂ W₁)
    (m₁₂ : NatChainMap U₁ W₂) (m₂₂ : NatChainMap U₂ W₂)
    (hsq₁ : ∀ n : ℕ, (m₂₁.f n).comp (u₂.f n) = (m₁₁.f n).comp (u₁.f n))
    (hsq₂ : ∀ n : ℕ, (m₂₂.f n).comp (u₂.f n) = (m₁₂.f n).comp (u₁.f n)) :
    NatCochainComplex.{u, v} R :=
  twoStateOuterCone (r3Reduced5ConnectingMap u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂)

/-- **Universal 3D Bigon-Cube Reidemeister-III SDR (`r3ThreeCubeBigon_sdr`)**:
eliminates the isolated bigon face `(0, 1, 1) → (1, 1, 1)` (`U₂ ⊗ A → U₂`) and the adjacent pair
`(0, 0, 1) → (0, 1, 1)` (`U₂ → U₂ ⊗ A`) inside any 3-fold `twoStateOuterCone`, contracting the
8-vertex 3D cube directly onto `r3Reduced5Complex u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂`. -/
def r3ThreeCubeBigon_sdr {R : Type u} [CommRing R]
    {A₀ U₁ U₂ W₁ W₂ : NatCochainComplex.{u, v} R}
    (u₁ : NatChainMap A₀ U₁) (u₂ : NatChainMap A₀ U₂)
    (m₁₁ : NatChainMap U₁ W₁) (m₂₁ : NatChainMap U₂ W₁)
    (m₁₂ : NatChainMap U₁ W₂) (m₂₂ : NatChainMap U₂ W₂)
    (αX αXh : NatChainEndo U₂)
    (s_w1 : NatChainMap W₁ U₂) (s_w2 : NatChainMap W₂ U₂)
    (hsq₁ : ∀ n : ℕ, (m₂₁.f n).comp (u₂.f n) = (m₁₁.f n).comp (u₁.f n))
    (hsq₂ : ∀ n : ℕ, (m₂₂.f n).comp (u₂.f n) = (m₁₂.f n).comp (u₁.f n))
    (hsq_top : ∀ n : ℕ,
      ((outerCircleMergeNatMap αX).f n).comp ((outerCircleSplitNatMap αXh).f n) =
        (s_w2.f n).comp (m₂₂.f n))
    (hsq_c1 : ∀ n : ℕ,
      ((outerCircleMergeNatMap αX).f n).comp ((outerCircleSplitNatMap αXh).f n) =
        (s_w1.f n).comp (m₂₁.f n))
    (hsq_cube : ∀ n : ℕ,
      ((twoStateOuterCone_mapOfSquare m₂₂ (outerCircleMergeNatMap αX)
          (outerCircleSplitNatMap αXh) s_w2 hsq_top).f n).comp
        ((twoStateOuterCone_mapOfSquare u₁ m₂₂ u₂ m₁₂ hsq₂).f n) =
      ((twoStateOuterCone_mapOfSquare m₂₁ (outerCircleMergeNatMap αX)
          (outerCircleSplitNatMap αXh) s_w1 hsq_c1).f n).comp
        ((twoStateOuterCone_mapOfSquare u₁ m₂₁ u₂ m₁₁ hsq₁).f n)) :
    NatStrongDR
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare
          (twoStateOuterCone_mapOfSquare u₁ m₂₁ u₂ m₁₁ hsq₁)
          (twoStateOuterCone_mapOfSquare m₂₂ (outerCircleMergeNatMap αX)
            (outerCircleSplitNatMap αXh) s_w2 hsq_top)
          (twoStateOuterCone_mapOfSquare u₁ m₂₂ u₂ m₁₂ hsq₂)
          (twoStateOuterCone_mapOfSquare m₂₁ (outerCircleMergeNatMap αX)
            (outerCircleSplitNatMap αXh) s_w1 hsq_c1)
          hsq_cube))
      (r3Reduced5Complex u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂) :=
  let Φ_B0 := twoStateOuterCone_mapOfSquare u₁ m₂₁ u₂ m₁₁ hsq₁
  let Φ_B1 := twoStateOuterCone_mapOfSquare m₂₂ (outerCircleMergeNatMap αX)
    (outerCircleSplitNatMap αXh) s_w2 hsq_top
  let Φ_C0 := twoStateOuterCone_mapOfSquare u₁ m₂₂ u₂ m₁₂ hsq₂
  let Φ_C1 := twoStateOuterCone_mapOfSquare m₂₁ (outerCircleMergeNatMap αX)
    (outerCircleSplitNatMap αXh) s_w1 hsq_c1
  let Φ_C := twoStateOuterCone_mapOfSquare Φ_B0 Φ_B1 Φ_C0 Φ_C1 hsq_cube
  let E_half1 : NatStrongDR (twoStateOuterCone Φ_B1) (shiftSuccNatComplex W₂) :=
    r2TwoSquareBigon_sdr m₂₂ s_w2 αX αXh hsq_top
  let E_outer := twoStateOuterCone_rightSDR Φ_C E_half1
  have hconn : ∀ n : ℕ,
      (E_half1.fChainMap.comp Φ_C).f n =
        (r3Reduced5ConnectingMap u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂).f n := by
    intro n
    cases n with
    | zero =>
        apply LinearMap.ext; intro _; rfl
    | succ k =>
        cases k with
        | zero =>
            apply LinearMap.ext; intro ⟨⟨a, x₁⟩, x₂⟩
            change (-1 : R) ^ 0 • (m₁₂.f 0 x₁ - m₂₂.f 0 x₂) = m₁₂.f 0 x₁ - m₂₂.f 0 x₂
            simp
        | succ m =>
            apply LinearMap.ext; intro ⟨⟨a, x₁⟩, ⟨x₂, w₁⟩⟩
            rfl
  E_outer.trans (NatStrongDR.ofIso (twoStateOuterCone_congrIso hconn))

private def r3SwapEquiv1 {R : Type u} [CommRing R]
    (A₀ U₁ U₂ : NatCochainComplex.{u, v} R) :
    (((A₀.obj 1 × U₁.obj 0) × U₂.obj 0) × ULift.{v} PUnit) ≃ₗ[R]
      (((A₀.obj 1 × U₂.obj 0) × U₁.obj 0) × ULift.{v} PUnit) where
  toFun p := (((p.1.1.1, p.1.2), p.1.1.2), p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := (((q.1.1.1, q.1.2), q.1.1.2), q.2)
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

private def r3SwapEquivSucc {R : Type u} [CommRing R]
    (A₀ U₁ U₂ W₁ W₂ : NatCochainComplex.{u, v} R) (m : ℕ) :
    (((A₀.obj (m + 2) × U₁.obj (m + 1)) × (U₂.obj (m + 1) × W₁.obj m)) × W₂.obj m) ≃ₗ[R]
      (((A₀.obj (m + 2) × U₂.obj (m + 1)) × (U₁.obj (m + 1) × W₂.obj m)) × W₁.obj m) where
  toFun p :=
    (((p.1.1.1, p.1.2.1), (p.1.1.2, (-1 : R) ^ (m + 1) • p.2)),
     (-1 : R) ^ (m + 1) • p.1.2.2)
  map_add' p q := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact smul_add _ _ _
    · exact smul_add _ _ _
  map_smul' r p := by
    change (((r • p.1.1.1, r • p.1.2.1), (r • p.1.1.2, (-1 : R) ^ (m + 1) • (r • p.2))),
        (-1 : R) ^ (m + 1) • (r • p.1.2.2)) =
      (((r • p.1.1.1, r • p.1.2.1), (r • p.1.1.2, r • ((-1 : R) ^ (m + 1) • p.2))),
        r • ((-1 : R) ^ (m + 1) • p.1.2.2))
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · dsimp only; rw [smul_smul, mul_comm, ← smul_smul]
    · dsimp only; rw [smul_smul, mul_comm, ← smul_smul]
  invFun q :=
    (((q.1.1.1, q.1.2.1), (q.1.1.2, (-1 : R) ^ (m + 1) • q.2)),
     (-1 : R) ^ (m + 1) • q.1.2.2)
  left_inv := fun ⟨⟨⟨a, x₁⟩, ⟨x₂, w₁⟩⟩, w₂⟩ => by
    have hsign : (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    dsimp only
    rw [smul_smul, smul_smul, hsign, one_smul, one_smul]
  right_inv := fun ⟨⟨⟨a, x₂⟩, ⟨x₁, w₂⟩⟩, w₁⟩ => by
    have hsign : (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    dsimp only
    rw [smul_smul, smul_smul, hsign, one_smul, one_smul]

/-- **Strict `NatChainIso` Between Left and Right 5-Summand Reduced Reidemeister-III Complexes
(`r3Reduced5SwapIso`)**:
swaps `(U₁, U₂)` in degree `≥ 1` and `(W₁, W₂)` with sign `(-1)^{k-1}` in degree `k ≥ 2`,
proving that the reduced complexes of the left and right 3-strand braids `σ₁ σ₂ σ₁` and `σ₂ σ₁ σ₂`
are **strictly isomorphic** across all cohomological degrees `ℕ`. -/
def r3Reduced5SwapIso {R : Type u} [CommRing R]
    {A₀ U₁ U₂ W₁ W₂ : NatCochainComplex.{u, v} R}
    (u₁ : NatChainMap A₀ U₁) (u₂ : NatChainMap A₀ U₂)
    (m₁₁ : NatChainMap U₁ W₁) (m₂₁ : NatChainMap U₂ W₁)
    (m₁₂ : NatChainMap U₁ W₂) (m₂₂ : NatChainMap U₂ W₂)
    (hsq₁ : ∀ n : ℕ, (m₂₁.f n).comp (u₂.f n) = (m₁₁.f n).comp (u₁.f n))
    (hsq₂ : ∀ n : ℕ, (m₂₂.f n).comp (u₂.f n) = (m₁₂.f n).comp (u₁.f n)) :
    NatChainIso
      (r3Reduced5Complex u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂)
      (r3Reduced5Complex u₂ u₁ m₂₂ m₁₂ m₂₁ m₁₁ (fun n => (hsq₂ n).symm) (fun n => (hsq₁ n).symm)) where
  equiv
    | 0 => LinearEquiv.refl R (A₀.obj 0)
    | 1 => r3SwapEquiv1 A₀ U₁ U₂
    | m + 2 => r3SwapEquivSucc A₀ U₁ U₂ W₁ W₂ m
  comm
    | 0 => by
        apply LinearMap.ext; intro a₀
        rfl
    | 1 => by
        apply LinearMap.ext; intro ⟨⟨⟨a, x₁⟩, x₂⟩, u⟩
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · change m₂₂.f 0 x₂ - m₁₂.f 0 x₁ =
                (-1 : R) ^ (0 + 1) • ((m₁₂.f 0 x₁ - m₂₂.f 0 x₂) - (0 : W₂.obj 0))
              rw [sub_zero, pow_one, neg_one_smul]; abel
        · change (m₂₁.f 0 x₂ - m₁₁.f 0 x₁) - (0 : W₁.obj 0) =
            (-1 : R) ^ (0 + 1) • (m₁₁.f 0 x₁ - m₂₁.f 0 x₂)
          rw [sub_zero, pow_one, neg_one_smul]; abel
    | m + 2 => by
        apply LinearMap.ext; intro ⟨⟨⟨a, x₁⟩, ⟨x₂, w₁⟩⟩, w₂⟩
        let w₁' : W₁.obj m := w₁
        let w₂' : W₂.obj m := w₂
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · change m₂₂.f (m + 1) x₂ - (m₁₂.f (m + 1) x₁ - W₂.d m ((-1 : R) ^ (m + 1) • w₂')) =
                (-1 : R) ^ (m + 2) •
                  ((-1 : R) ^ (m + 1) • (m₁₂.f (m + 1) x₁ - m₂₂.f (m + 1) x₂) - W₂.d m w₂')
              have hsign : (-1 : R) ^ (m + 2) * (-1 : R) ^ (m + 1) = -1 := by
                have h1 : (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1) = 1 := by
                  rw [← mul_pow]; norm_num
                rw [pow_succ (-1 : R) (m + 1)]
                linear_combination -h1
              rw [map_smul, smul_sub, smul_smul, hsign, neg_one_smul,
                  pow_succ (-1 : R) (m + 1), mul_neg_one, neg_smul, sub_neg_eq_add]
              abel
        · change (-1 : R) ^ (m + 1) • (m₂₁.f (m + 1) x₂ - m₁₁.f (m + 1) x₁) -
              W₁.d m ((-1 : R) ^ (m + 1) • w₁') =
            (-1 : R) ^ (m + 2) • (m₁₁.f (m + 1) x₁ - (m₂₁.f (m + 1) x₂ - W₁.d m w₁'))
          rw [map_smul, pow_succ (-1 : R) (m + 1), mul_neg_one, neg_smul,
              smul_sub, smul_sub, smul_sub]
          abel

end UniversalMappingConeGaussianElimination

end

end TruthMines.SmoothPoincare4D
