module

public import TruthMines.StrongBsdAndTamagawa.MinimalModelAndTamagawa
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Continuous Galois Cohomology, Kummer `m`-Selmer Descent, and Alternating Cassels–Tate Squareness for `WeierstrassCurve ℚ`

Develops the continuous Galois cohomology, Kummer `m`-Selmer exact descent, and alternating
Cassels–Tate pairing structure for arbitrary rational elliptic curves `W : WeierstrassCurve ℚ`
(`[W.IsElliptic]`), directly on `ellipticTopRep W`, `continuousCohomology 1 (ellipticTopRep W)`,
`ellipticTateShafarevich W`, and `shaCard W` from `TruthMines.StrongBsdAndTamagawa.Defs`:

1. **`VariableChange ℚ` Invariance of Continuous Galois Cohomology and `Ш(W/ℚ)`**:
   Constructs the `G_ℚ`-intertwining isomorphism `ellipticTopRepIso C W : ellipticTopRep (C • W) ≅ ellipticTopRep W`
   for any `C : VariableChange ℚ`, proves functorial compatibility with local restriction across all
   places `v : RatPlace` (`ℝ` and `ℚ_[p]`), and establishes `ellipticTateShafarevichEquiv`,
   `finite_ellipticTateShafarevich_iff_variableChange`, and `shaCard_variableChange`.
2. **Inhomogeneous Continuous `1`-Cocycle Bridge and Torsion of `H¹_cont(G_ℚ, W(ℚ̄))` & `Ш(W/ℚ)`**:
   Establishes an explicit additive equivalence between `continuousCohomology 1 (TopRep.of ρ)` and
   continuous crossed homomorphisms modulo principal crossed homomorphisms for discrete
   representations with open stabilizers, and proves via open-normal-subgroup finite-coset summation
   that every cohomology class in `continuousCohomology 1 (ellipticTopRep W)` (and hence every
   element of `ellipticTateShafarevich W`) has finite additive order (`IsOfFinAddOrder`).
3. **Unconditional `m`-Divisibility and `m`-Torsion Structure `(ℤ/mℤ)² ≃+ W[m](ℚ̄)`**:
   Proves surjectivity of multiplication by `m` (`m > 0`) on `EllipticAlgPoints W` and constructs
   the discrete `m`-torsion representation `ellipticTorsionTopRep W m` of cardinality `m ^ 2`,
   together with the Galois fixed-point equivalence `W.toAffine.Point ≃+ (ellipticContRep W).invariants`.
4. **Kummer Connecting Homomorphism and Global `m`-Selmer Short Exact Descent**:
   Constructs the global and local Kummer connecting homomorphisms `kummerConnectingHom` and
   `localKummerConnectingHom`, proves exactness of the global and local Kummer sequences, defines
   `ellipticSelmer W hm`, proves the fundamental short exact descent sequence
   `0 → W(ℚ) / m W(ℚ) → Sel_m(W/ℚ) → Ш(W/ℚ)[m] → 0`, and derives the exact BSD cardinality law
   `Nat.card (ellipticSelmer W hm) = m ^ r * Nat.card W(ℚ)[m] * Nat.card Ш(W/ℚ)[m]` on any
   Mordell–Weil basis `P : Fin r → W.toAffine.Point` modulo torsion.
5. **Alternating Cassels–Tate Pairing Structure and Exact Squareness of `#Ш(W/ℚ)`**:
   Proves by orthogonal hyperbolic-plane induction that any finite abelian group carrying a
   nondegenerate alternating `ℚ/ℤ`-valued pairing has exact square cardinality `k ^ 2` (`k > 0`)
   and even `p`-adic valuation `Even (padicValNat p (Nat.card A))` at every prime `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: `VariableChange ℚ` Invariance of `continuousCohomology`, `Ш(W/ℚ)`, and `shaCard` -/

section VariableChangeShaInvariance

/-- Additive equivalence `EllipticAlgPoints (C • W) ≃+ EllipticAlgPoints W` induced by
`C : VariableChange ℚ` over `AlgebraicClosure ℚ`. -/
def ellipticAlgPointsVariableChangeEquiv (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    EllipticAlgPoints (C • W) ≃+ EllipticAlgPoints W :=
  baseChangeVariableChangePointEquiv (F := AlgebraicClosure ℚ) C W

/-- `ellipticAlgPointsVariableChangeEquiv C W` commutes with the Galois action of
`Field.absoluteGaloisGroup ℚ`. -/
theorem ellipticAlgPointsVariableChangeEquiv_comm_galois (C : VariableChange ℚ)
    (W : WeierstrassCurve ℚ) (σ : Field.absoluteGaloisGroup ℚ) (P : EllipticAlgPoints (C • W)) :
    ellipticAlgPointsVariableChangeEquiv C W (ellipticGaloisCLM (C • W) σ P) =
      ellipticGaloisCLM W σ (ellipticAlgPointsVariableChangeEquiv C W P) :=
  (map_baseChangeVariableChangePointEquiv (F := AlgebraicClosure ℚ)
    (K := AlgebraicClosure ℚ) C W σ.toAlgHom P).symm

/-- Continuous `ℤ`-intertwining map `ellipticContRep (C • W) → ellipticContRep W` induced by
`C : VariableChange ℚ`. -/
def ellipticVariableChangeIntertwining (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    ContIntertwiningMap (ellipticContRep (C • W)) (ellipticContRep W) where
  toContinuousLinearMap :=
    { toLinearMap := (ellipticAlgPointsVariableChangeEquiv C W).toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  isIntertwining' σ := by
    ext P
    exact ellipticAlgPointsVariableChangeEquiv_comm_galois C W σ P

/-- Inverse continuous `ℤ`-intertwining map `ellipticContRep W → ellipticContRep (C • W)` induced by
`C : VariableChange ℚ`. -/
def ellipticVariableChangeIntertwiningSymm (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    ContIntertwiningMap (ellipticContRep W) (ellipticContRep (C • W)) where
  toContinuousLinearMap :=
    { toLinearMap := (ellipticAlgPointsVariableChangeEquiv C W).symm.toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  isIntertwining' σ := by
    ext P
    apply (ellipticAlgPointsVariableChangeEquiv C W).injective
    change ellipticAlgPointsVariableChangeEquiv C W
        ((ellipticAlgPointsVariableChangeEquiv C W).symm
          (ellipticGaloisCLM W σ P)) =
      ellipticAlgPointsVariableChangeEquiv C W
        (ellipticGaloisCLM (C • W) σ ((ellipticAlgPointsVariableChangeEquiv C W).symm P))
    rw [AddEquiv.apply_symm_apply, ellipticAlgPointsVariableChangeEquiv_comm_galois,
      AddEquiv.apply_symm_apply]

/-- Isomorphism `ellipticTopRep (C • W) ≅ ellipticTopRep W` in
`TopRep ℤ (Field.absoluteGaloisGroup ℚ)` induced by `C : VariableChange ℚ`. -/
def ellipticTopRepIso (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    ellipticTopRep (C • W) ≅ ellipticTopRep W where
  hom := TopRep.ofHom (ellipticVariableChangeIntertwining C W)
  inv := TopRep.ofHom (ellipticVariableChangeIntertwiningSymm C W)
  hom_inv_id := by
    ext P
    exact (ellipticAlgPointsVariableChangeEquiv C W).symm_apply_apply P
  inv_hom_id := by
    ext P
    exact (ellipticAlgPointsVariableChangeEquiv C W).apply_symm_apply P

/-- General functorial isomorphism on `continuousCohomology n` induced by any `TopRep` isomorphism
`e : X ≅ Y` over the same topological group `G`. -/
def continuousCohomologyIsoOfTopRepIso.{u} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X Y : TopRep ℤ G} (e : X ≅ Y) (n : ℕ) :
    continuousCohomology n X ≅ continuousCohomology n Y where
  hom := ContinuousCohomology.map (ContinuousMonoidHom.id G) e.hom n
  inv := ContinuousCohomology.map (ContinuousMonoidHom.id G) e.inv n
  hom_inv_id := by
    let idG := ContinuousMonoidHom.id G
    have hc := (ContinuousCohomology.map_comp idG idG
      (X := X) (Y := Y) (Z := X) e.hom e.inv n).symm
    have hid_f : ((TopRep.resFunctor idG.toMonoidHom).map e.hom) ≫ e.inv = 𝟙 X := e.hom_inv_id
    refine hc.trans ?_
    exact Eq.trans (by
      change ContinuousCohomology.map idG
          (((TopRep.resFunctor idG.toMonoidHom).map e.hom) ≫ e.inv) n =
        ContinuousCohomology.map idG (𝟙 X) n
      rw [hid_f]) (ContinuousCohomology.map_id X n)
  inv_hom_id := by
    let idG := ContinuousMonoidHom.id G
    have hc := (ContinuousCohomology.map_comp idG idG
      (X := Y) (Y := X) (Z := Y) e.inv e.hom n).symm
    have hid_f : ((TopRep.resFunctor idG.toMonoidHom).map e.inv) ≫ e.hom = 𝟙 Y := e.inv_hom_id
    refine hc.trans ?_
    exact Eq.trans (by
      change ContinuousCohomology.map idG
          (((TopRep.resFunctor idG.toMonoidHom).map e.inv) ≫ e.hom) n =
        ContinuousCohomology.map idG (𝟙 Y) n
      rw [hid_f]) (ContinuousCohomology.map_id Y n)

/-- Isomorphism `continuousCohomology n (ellipticTopRep (C • W)) ≅ continuousCohomology n (ellipticTopRep W)`
in `TopModuleCat ℤ` induced by `C : VariableChange ℚ`. -/
def ellipticCohomologyIso (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) (n : ℕ) :
    continuousCohomology n (ellipticTopRep (C • W)) ≅
      continuousCohomology n (ellipticTopRep W) :=
  continuousCohomologyIsoOfTopRepIso (ellipticTopRepIso C W) n

/-- Additive equivalence on continuous Galois cohomology induced by `C : VariableChange ℚ`. -/
def ellipticCohomologyEquiv (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) (n : ℕ) :
    (continuousCohomology n (ellipticTopRep (C • W))) ≃+
      (continuousCohomology n (ellipticTopRep W)) where
  toFun := (ellipticCohomologyIso C W n).hom.hom
  invFun := (ellipticCohomologyIso C W n).inv.hom
  left_inv x := by
    change ((ellipticCohomologyIso C W n).hom ≫ (ellipticCohomologyIso C W n).inv).hom x = x
    rw [(ellipticCohomologyIso C W n).hom_inv_id]
    rfl
  right_inv x := by
    change ((ellipticCohomologyIso C W n).inv ≫ (ellipticCohomologyIso C W n).hom).hom x = x
    rw [(ellipticCohomologyIso C W n).inv_hom_id]
    rfl
  map_add' x y := map_add (ellipticCohomologyIso C W n).hom.hom x y

/-- `continuousCohomologyIsoOfTopRepIso` commutes with restriction along any continuous group
homomorphism `φ : H →ₜ* G`. -/
theorem continuousCohomologyIsoOfTopRepIso_comm_res.{u}
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep ℤ G} (e : X ≅ Y) (φ : H →ₜ* G) (n : ℕ) :
    (continuousCohomologyIsoOfTopRepIso e n).hom ≫
        ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom Y)) n =
      ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom X)) n ≫
        (continuousCohomologyIsoOfTopRepIso ((TopRep.resFunctor φ.toMonoidHom).mapIso e) n).hom := by
  let idG := ContinuousMonoidHom.id G
  let idH := ContinuousMonoidHom.id H
  have h1 := (ContinuousCohomology.map_comp idG φ
    (X := X) (Y := Y) (Z := TopRep.res φ.toMonoidHom Y)
    e.hom (𝟙 (TopRep.res φ.toMonoidHom Y)) n).symm
  have h2 := ContinuousCohomology.map_comp φ idH
    (X := X) (Y := TopRep.res φ.toMonoidHom X) (Z := TopRep.res φ.toMonoidHom Y)
    (𝟙 (TopRep.res φ.toMonoidHom X)) ((TopRep.resFunctor φ.toMonoidHom).map e.hom) n
  refine h1.trans (Eq.trans ?_ h2)
  have hf :
      (((TopRep.resFunctor φ.toMonoidHom).map e.hom) ≫ 𝟙 (TopRep.res φ.toMonoidHom Y) :
        TopRep.res φ.toMonoidHom X ⟶ TopRep.res φ.toMonoidHom Y) =
      𝟙 (TopRep.res φ.toMonoidHom X) ≫ ((TopRep.resFunctor φ.toMonoidHom).map e.hom) := by
    rw [Category.comp_id, Category.id_comp]
  change ContinuousCohomology.map φ
      (((TopRep.resFunctor φ.toMonoidHom).map e.hom) ≫ 𝟙 (TopRep.res φ.toMonoidHom Y)) n =
    ContinuousCohomology.map φ
      (𝟙 (TopRep.res φ.toMonoidHom X) ≫ ((TopRep.resFunctor φ.toMonoidHom).map e.hom)) n
  rw [hf]

/-- Local restriction of `(ellipticCohomologyIso C W n).hom` preserves membership in the kernel of
restriction at every place `v : RatPlace`. -/
theorem ellipticCohomologyEquiv_mem_tateShafarevich_iff (C : VariableChange ℚ)
    (W : WeierstrassCurve ℚ) (x : continuousCohomology 1 (ellipticTopRep (C • W))) :
    ellipticCohomologyEquiv C W 1 x ∈ ellipticTateShafarevich W ↔
      x ∈ ellipticTateShafarevich (C • W) := by
  change ellipticCohomologyEquiv C W 1 x ∈
      ContinuousCohomology.tateShafarevich ratCompletion (ellipticTopRep W) 1 ↔
    x ∈ ContinuousCohomology.tateShafarevich ratCompletion (ellipticTopRep (C • W)) 1
  rw [ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich]
  refine forall_congr' fun v ↦ ?_
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))
  let e_loc := continuousCohomologyIsoOfTopRepIso
    ((TopRep.resFunctor φ_v.toMonoidHom).mapIso (ellipticTopRepIso C W)) 1
  have hcomm := congrArg (fun g ↦ TopModuleCat.Hom.hom g x)
    (continuousCohomologyIsoOfTopRepIso_comm_res (ellipticTopRepIso C W) φ_v 1)
  have hcomp_lhs :
      (ContinuousCohomology.map φ_v (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTopRep W))) 1).hom
          ((ellipticCohomologyIso C W 1).hom.hom x) =
        ((continuousCohomologyIsoOfTopRepIso (ellipticTopRepIso C W) 1).hom ≫
          ContinuousCohomology.map φ_v
            (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTopRep W))) 1).hom x := rfl
  change (ContinuousCohomology.map φ_v
        (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTopRep W))) 1).hom
      ((ellipticCohomologyIso C W 1).hom.hom x) = 0 ↔
    (ContinuousCohomology.map φ_v
        (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTopRep (C • W)))) 1).hom x = 0
  rw [hcomp_lhs, hcomm]
  set y := (ContinuousCohomology.map φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTopRep (C • W)))) 1).hom x
  change e_loc.hom.hom y = 0 ↔ y = 0
  constructor
  · intro hy0
    have h0 := congrArg e_loc.inv.hom hy0
    rw [map_zero] at h0
    have hid : e_loc.inv.hom (e_loc.hom.hom y) = y := by
      change (e_loc.hom ≫ e_loc.inv).hom y = y
      rw [e_loc.hom_inv_id]; rfl
    exact hid.symm.trans h0
  · intro hy0
    rw [hy0, map_zero]

/-- **`VariableChange ℚ` Additive Equivalence on the Tate–Shafarevich Group `Ш(W/ℚ)`**. -/
def ellipticTateShafarevichEquiv (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    ellipticTateShafarevich (C • W) ≃+ ellipticTateShafarevich W where
  toFun x := ⟨ellipticCohomologyEquiv C W 1 x.1,
    (ellipticCohomologyEquiv_mem_tateShafarevich_iff C W x.1).mpr x.2⟩
  invFun y := ⟨(ellipticCohomologyEquiv C W 1).symm y.1,
    (ellipticCohomologyEquiv_mem_tateShafarevich_iff C W
      ((ellipticCohomologyEquiv C W 1).symm y.1)).mp
      (by simp)⟩
  left_inv x := Subtype.ext ((ellipticCohomologyEquiv C W 1).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((ellipticCohomologyEquiv C W 1).apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (map_add (ellipticCohomologyEquiv C W 1) x₁.1 x₂.1)

/-- Finiteness of `ellipticTateShafarevich W` is invariant under any `C : VariableChange ℚ`. -/
theorem finite_ellipticTateShafarevich_iff_variableChange (C : VariableChange ℚ)
    (W : WeierstrassCurve ℚ) :
    Finite (ellipticTateShafarevich (C • W)) ↔ Finite (ellipticTateShafarevich W) :=
  (ellipticTateShafarevichEquiv C W).toEquiv.finite_iff

/-- **`VariableChange ℚ` Invariance of `shaCard W = #Ш(W/ℚ)`**. -/
theorem shaCard_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    shaCard (C • W) = shaCard W :=
  Nat.card_congr (ellipticTateShafarevichEquiv C W).toEquiv

end VariableChangeShaInvariance

/-! ## Section 2: Inhomogeneous Continuous `1`-Cocycle Bridge and Torsion of `H¹_cont` & `Ш(W/ℚ)` -/

section InhomogeneousOneCocyclesAndTorsion

/-- Explicit left homology data on `TopModuleCat R` realizing `S.homology` as the quotient of
`TopModuleCat.ker S.g` by the image of `S.f`. -/
def topModuleShortComplexLeftHomologyData {R : Type*} [Ring R] [TopologicalSpace R]
    (S : ShortComplex (TopModuleCat R)) : S.LeftHomologyData where
  K := TopModuleCat.ker S.g
  H := TopModuleCat.coker ((TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero))
  i := TopModuleCat.kerι S.g
  π := TopModuleCat.cokerπ ((TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero))
  wi := TopModuleCat.kerι_comp S.g
  hi := TopModuleCat.isLimitKer S.g
  wπ := TopModuleCat.comp_cokerπ _
  hπ := TopModuleCat.isColimitCoker _

/-- A continuous `ℤ`-representation `ρ : ContRepresentation ℤ G V` on a topological abelian group `V`
has **open stabilizers** if `{g : G | ρ g v = v}` is an open subset of `G` for every `v : V`. -/
def HasOpenStabilizers {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) : Prop :=
  ∀ v : V, IsOpen {g : G | ρ g v = v}

/-- Stabilizer subgroup `{g : G | ρ g v = v}` of `v : V` under `ρ : ContRepresentation ℤ G V`. -/
def repStabilizerSubgroup {G V : Type*} [Group G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) (v : V) : Subgroup G where
  carrier := {g : G | ρ g v = v}
  one_mem' := by change (ρ 1) v = v; rw [map_one]; rfl
  mul_mem' {a b} ha hb := by
    change (ρ (a * b)) v = v
    rw [map_mul]
    change (ρ a) ((ρ b) v) = v
    rw [hb, ha]
  inv_mem' {a} ha := by
    change (ρ a⁻¹) v = v
    have h1 : (ρ (a⁻¹ * a)) v = v := by rw [inv_mul_cancel, map_one]; rfl
    rw [map_mul] at h1
    change (ρ a⁻¹) ((ρ a) v) = v at h1
    rwa [ha] at h1

/-- When `V` is discrete and `ρ` has open stabilizers, every orbit map `g ↦ ρ g v` is continuous. -/
theorem continuous_orbit_of_hasOpenStabilizers {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ) (v : V) :
    Continuous (fun g : G ↦ ρ g v) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, nhds_discrete V, tendsto_pure]
  have hU_mem : {u : G | ρ u v = v} ∈ 𝓝 (1 : G) :=
    (hρ v).mem_nhds (repStabilizerSubgroup ρ v).one_mem
  have hmul : ContinuousAt (fun g : G ↦ g₀⁻¹ * g) g₀ :=
    (continuous_const.mul continuous_id).continuousAt
  have hnhds : (fun g : G ↦ g₀⁻¹ * g) ⁻¹' {u : G | ρ u v = v} ∈ 𝓝 g₀ := by
    apply hmul.preimage_mem_nhds
    simpa [inv_mul_cancel] using hU_mem
  filter_upwards [hnhds] with g hg
  have hu : ρ (g₀⁻¹ * g) v = v := hg
  calc ρ g v = ρ (g₀ * (g₀⁻¹ * g)) v := by rw [mul_inv_cancel_left]
    _ = ρ g₀ (ρ (g₀⁻¹ * g) v) := by rw [map_mul]; rfl
    _ = ρ g₀ v := by rw [hu]

/-- `HasOpenStabilizers` is preserved under restriction along any continuous group homomorphism
`φ : H →ₜ* G`. -/
theorem hasOpenStabilizers_of_res.{u} {G H V : Type u}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} (hρ : HasOpenStabilizers ρ) (φ : H →ₜ* G) :
    HasOpenStabilizers (TopRep.res φ.toMonoidHom (TopRep.of ρ)).ρ := by
  intro v
  exact IsOpen.preimage φ.continuous (hρ v)

/-- Additive subgroup of inhomogeneous continuous `1`-cocycles (continuous crossed homomorphisms)
`c : C(G, V)` satisfying `c (g * h) = c g + ρ g (c h)` for all `g, h : G`. -/
def ContinuousOneCocycle {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) : AddSubgroup C(G, V) where
  carrier := {c : C(G, V) | ∀ g h : G, c (g * h) = c g + ρ g (c h)}
  zero_mem' g h := by simp
  add_mem' {c₁ c₂} hc₁ hc₂ g h := by
    change c₁ (g * h) + c₂ (g * h) = (c₁ g + c₂ g) + ρ g (c₁ h + c₂ h)
    rw [hc₁ g h, hc₂ g h, map_add]
    abel
  neg_mem' {c} hc g h := by
    change -(c (g * h)) = -(c g) + ρ g (-(c h))
    rw [hc g h, map_neg]
    abel

@[simp]
theorem oneCocycle_apply_one {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} (c : ContinuousOneCocycle ρ) :
    c.1 1 = 0 := by
  have h := c.2 1 1
  have h1 : (ρ 1) (c.1 1) = c.1 1 := by
    change (ρ.toMonoidHom 1) (c.1 1) = c.1 1
    rw [map_one]; rfl
  rw [mul_one, h1] at h
  exact add_left_cancel (a := c.1 1) (by rw [add_zero]; exact h.symm)

/-- Principal continuous `1`-cocycle (coboundary) `g ↦ ρ g v - v` attached to `v : V`. -/
def principalOneCocycleHom {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ) : V →+ ContinuousOneCocycle ρ where
  toFun v :=
    ⟨⟨fun g ↦ ρ g v - v, (continuous_orbit_of_hasOpenStabilizers hρ v).sub continuous_const⟩,
      fun g h ↦ by
        change ρ (g * h) v - v = (ρ g v - v) + ρ g (ρ h v - v)
        rw [map_sub, map_mul]
        change (ρ g) ((ρ h) v) - v = (ρ g v - v) + ((ρ g) ((ρ h) v) - ρ g v)
        abel⟩
  map_zero' := by
    apply Subtype.ext; ext g
    change ρ g 0 - 0 = 0
    simp
  map_add' v₁ v₂ := by
    apply Subtype.ext; ext g
    change ρ g (v₁ + v₂) - (v₁ + v₂) = (ρ g v₁ - v₁) + (ρ g v₂ - v₂)
    rw [map_add]; abel

/-- Additive subgroup of continuous `1`-coboundaries inside `ContinuousOneCocycle ρ`. -/
def OneCoboundarySubgroup {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ) : AddSubgroup (ContinuousOneCocycle ρ) :=
  (principalOneCocycleHom hρ).range

/-- Explicit formula for `((TopRep.of ρ).d 1).hom f` on `f : C(G, V)`. -/
theorem topRep_d_one_apply.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) (f : C(G, V)) (g₁ g₂ : G) :
    (((TopRep.of ρ).d 1).hom f g₁) g₂ = f g₂ - f g₁ := by
  let A := TopRep.of ρ
  have hd1 := TopRep.hom_d_succ A 0
  have hd0 : ((A.d 0).hom) = ρ.coind₁ι := by
    rw [TopRep.d_zero]; rfl
  change (((A.d 1).hom f) g₁) g₂ = f g₂ - f g₁
  rw [hd1, hd0]
  rfl

/-- Explicit formula for `((TopRep.of ρ).d 2).hom F` on `F : C(G, C(G, V))`. -/
theorem topRep_d_two_apply.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) (F : C(G, C(G, V))) (g₀ g₁ g₂ : G) :
    ((((TopRep.of ρ).d 2).hom F g₀) g₁) g₂ = F g₁ g₂ - (F g₀ g₂ - F g₀ g₁) := by
  let A := TopRep.of ρ
  have hd2 := TopRep.hom_d_succ A 1
  change ((((A.d 2).hom F) g₀) g₁) g₂ = F g₁ g₂ - (F g₀ g₂ - F g₀ g₁)
  rw [hd2]
  change F g₁ g₂ - (((A.d 1).hom (F g₀)) g₁) g₂ = _
  rw [topRep_d_one_apply ρ (F g₀) g₁ g₂]

/-- Construct a homogeneous `1`-cocycle `(TopRep.of ρ).homogeneousCochains.X 1` from an
inhomogeneous continuous `1`-cocycle `c : ContinuousOneCocycle ρ` via `F g₁ g₂ = c g₂ - c g₁`. -/
def toHomogeneousOneCochain.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} (c : ContinuousOneCocycle ρ) :
    ((TopRep.of ρ).homogeneousCochains.X 1) :=
  let F_fun : G → C(G, V) := (fun y : V ↦ c.1 - ContinuousMap.const G y) ∘ c.1
  have hF_cont : Continuous F_fun := continuous_of_discreteTopology.comp c.1.continuous
  ⟨⟨F_fun, hF_cont⟩, by
    intro h
    ext g₁ g₂
    change ρ h (c.1 (h⁻¹ * g₂) - c.1 (h⁻¹ * g₁)) = c.1 g₂ - c.1 g₁
    have hc₂ : c.1 g₂ = c.1 h + ρ h (c.1 (h⁻¹ * g₂)) := by
      have h2 := c.2 h (h⁻¹ * g₂)
      rwa [mul_inv_cancel_left] at h2
    have hc₁ : c.1 g₁ = c.1 h + ρ h (c.1 (h⁻¹ * g₁)) := by
      have h1 := c.2 h (h⁻¹ * g₁)
      rwa [mul_inv_cancel_left] at h1
    rw [map_sub]
    have e₂ : ρ h (c.1 (h⁻¹ * g₂)) = c.1 g₂ - c.1 h := eq_sub_of_add_eq' hc₂.symm
    have e₁ : ρ h (c.1 (h⁻¹ * g₁)) = c.1 g₁ - c.1 h := eq_sub_of_add_eq' hc₁.symm
    rw [e₂, e₁]; abel⟩

theorem toHomogeneousOneCochain_mem_ker.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V} (c : ContinuousOneCocycle ρ) :
    toHomogeneousOneCochain c ∈
      LinearMap.ker (((TopRep.of ρ).homogeneousCochains.sc 1).g.hom.toLinearMap) := by
  let A := TopRep.of ρ
  let K := A.homogeneousCochains
  have hdFrom : (K.sc 1).g = K.d 1 2 ≫ (K.xNextIso (by rfl : (ComplexShape.up ℕ).Rel 1 2)).inv :=
    K.dFrom_eq (by rfl : (ComplexShape.up ℕ).Rel 1 2)
  change ((K.sc 1).g.hom) (toHomogeneousOneCochain c) = 0
  rw [hdFrom]
  suffices hd0 : (K.d 1 2).hom (toHomogeneousOneCochain c) = 0 by
    change ((K.xNextIso (by rfl : (ComplexShape.up ℕ).Rel 1 2)).inv.hom)
      (((K.d 1 2).hom) (toHomogeneousOneCochain c)) = 0
    rw [hd0, map_zero]
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply A 1 (toHomogeneousOneCochain c)]
  ext g₀ g₁ g₂
  rw [topRep_d_two_apply]
  change (c.1 g₂ - c.1 g₁) - ((c.1 g₂ - c.1 g₀) - (c.1 g₁ - c.1 g₀)) = 0
  abel

/-- Additive homomorphism from `ContinuousOneCocycle ρ` to `D.K = ker (sc 1).g`. -/
def toHomogeneousCyclesHom.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) :
    ContinuousOneCocycle ρ →+
      (topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)).K where
  toFun c := ⟨toHomogeneousOneCochain c, toHomogeneousOneCochain_mem_ker c⟩
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext; ext g₁ g₂
    change (0 : V) - 0 = 0; simp
  map_add' c₁ c₂ := by
    apply Subtype.ext; apply Subtype.ext; ext g₁ g₂
    change (c₁.1 g₂ + c₂.1 g₂) - (c₁.1 g₁ + c₂.1 g₁) =
      (c₁.1 g₂ - c₁.1 g₁) + (c₂.1 g₂ - c₂.1 g₁)
    abel

/-- Extract the inhomogeneous continuous `1`-cocycle `g ↦ z(1, g)` from any homogeneous `1`-cocycle
`z ∈ D.K = ker (sc 1).g`. -/
def fromHomogeneousCyclesHom.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) :
    (topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)).K →+
      ContinuousOneCocycle ρ where
  toFun z :=
    ⟨z.1.1 1, by
      let A := TopRep.of ρ
      let K := A.homogeneousCochains
      let r12 : (ComplexShape.up ℕ).Rel 1 2 := rfl
      let x : K.X 1 := z.1
      have hz0 : ((K.sc 1).g.hom) x = 0 := z.2
      have hdFrom : ∀ w : K.X 1,
          ((K.sc 1).g.hom) w = ((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) w :=
        fun w ↦ congrArg (fun φ ↦ TopModuleCat.Hom.hom φ w) (K.dFrom_eq r12)
      have hz_d : (K.d 1 2).hom x = 0 := by
        rw [hdFrom x] at hz0
        have hinj : ((K.xNextIso r12).hom.hom) (((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) x) = 0 := by
          rw [hz0]; exact map_zero ((K.xNextIso r12).hom.hom)
        have hcomp :
            ((K.xNextIso r12).hom.hom) (((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) x) =
            ((K.d 1 2).hom) x := by
          change ((K.d 1 2 ≫ (K.xNextIso r12).inv ≫ (K.xNextIso r12).hom).hom) x = _
          rw [Iso.inv_hom_id, Category.comp_id]
        exact hcomp.symm.trans hinj
      have hd_val : ((A.d 2).hom) x.1 = 0 := by
        have h1 := congrArg Subtype.val hz_d
        rwa [TopRep.homogeneousCochains.d_apply A 1 x] at h1
      intro g h
      have hcoc := congrArg (fun Φ : C(G, C(G, C(G, V))) ↦ ((Φ 1) g) (g * h)) hd_val
      dsimp at hcoc
      rw [topRep_d_two_apply] at hcoc
      have hinv : ρ g (x.1 1 h) = x.1 g (g * h) := by
        have hi := x.2 g
        have hpt := congrArg (fun F : C(G, C(G, V)) ↦ (F g) (g * h)) hi
        change ρ g (x.1 (g⁻¹ * g) (g⁻¹ * (g * h))) = x.1 g (g * h) at hpt
        rwa [inv_mul_cancel, inv_mul_cancel_left] at hpt
      rw [← hinv] at hcoc
      exact eq_of_sub_eq_zero (by
        have : x.1 1 (g * h) - (x.1 1 g + ρ g (x.1 1 h)) =
            -((ρ g (x.1 1 h)) - (x.1 1 (g * h) - x.1 1 g)) := by abel
        rw [this, hcoc, neg_zero])⟩
  map_zero' := by apply Subtype.ext; rfl
  map_add' z₁ z₂ := by apply Subtype.ext; rfl

theorem fromHomogeneous_toHomogeneous.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V} (c : ContinuousOneCocycle ρ) :
    fromHomogeneousCyclesHom ρ (toHomogeneousCyclesHom ρ c) = c := by
  apply Subtype.ext; ext g
  change c.1 g - c.1 1 = c.1 g
  rw [oneCocycle_apply_one, sub_zero]

theorem toHomogeneous_fromHomogeneous.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (z : (topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)).K) :
    toHomogeneousCyclesHom ρ (fromHomogeneousCyclesHom ρ z) = z := by
  let A := TopRep.of ρ
  let K := A.homogeneousCochains
  let r12 : (ComplexShape.up ℕ).Rel 1 2 := rfl
  let x : K.X 1 := z.1
  have hz0 : ((K.sc 1).g.hom) x = 0 := z.2
  have hdFrom : ∀ w : K.X 1,
      ((K.sc 1).g.hom) w = ((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) w :=
    fun w ↦ congrArg (fun φ ↦ TopModuleCat.Hom.hom φ w) (K.dFrom_eq r12)
  have hz_d : (K.d 1 2).hom x = 0 := by
    rw [hdFrom x] at hz0
    have hinj : ((K.xNextIso r12).hom.hom) (((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) x) = 0 := by
      rw [hz0]; exact map_zero ((K.xNextIso r12).hom.hom)
    have hcomp :
        ((K.xNextIso r12).hom.hom) (((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) x) =
        ((K.d 1 2).hom) x := by
      change ((K.d 1 2 ≫ (K.xNextIso r12).inv ≫ (K.xNextIso r12).hom).hom) x = _
      rw [Iso.inv_hom_id, Category.comp_id]
    exact hcomp.symm.trans hinj
  have hd_val : ((A.d 2).hom) x.1 = 0 := by
    have h1 := congrArg Subtype.val hz_d
    rwa [TopRep.homogeneousCochains.d_apply A 1 x] at h1
  apply Subtype.ext; apply Subtype.ext; ext g₁ g₂
  have hcoc := congrArg (fun Φ : C(G, C(G, C(G, V))) ↦ ((Φ 1) g₁) g₂) hd_val
  dsimp at hcoc
  rw [topRep_d_two_apply] at hcoc
  change x.1 1 g₂ - x.1 1 g₁ = x.1 g₁ g₂
  exact (sub_eq_zero.mp hcoc).symm

theorem mem_coboundary_iff_mem_range_f'.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ)
    (z : (topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)).K) :
    fromHomogeneousCyclesHom ρ z ∈ OneCoboundarySubgroup hρ ↔
      z ∈ LinearMap.range
        ((TopModuleCat.isLimitKer ((TopRep.of ρ).homogeneousCochains.sc 1).g).lift
          (KernelFork.ofι ((TopRep.of ρ).homogeneousCochains.sc 1).f
            ((TopRep.of ρ).homogeneousCochains.sc 1).zero)).hom.toLinearMap := by
  let A := TopRep.of ρ
  let K := A.homogeneousCochains
  let S := K.sc 1
  let r01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let f' := (TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero)
  have hf'_ι : ∀ y, ((f' ≫ TopModuleCat.kerι S.g).hom) y = (S.f.hom) y :=
    fun y ↦ congrArg (fun φ ↦ TopModuleCat.Hom.hom φ y)
      ((TopModuleCat.isLimitKer S.g).fac (KernelFork.ofι S.f S.zero) WalkingParallelPair.zero)
  have hdTo : ∀ y, (S.f.hom) y = (((K.xPrevIso r01).hom ≫ K.d 0 1).hom) y :=
    fun y ↦ congrArg (fun φ ↦ TopModuleCat.Hom.hom φ y) (K.dTo_eq r01)
  constructor
  · rintro ⟨v, hv⟩
    let f₀ : K.X 0 :=
      ⟨⟨fun g ↦ ρ g v, continuous_orbit_of_hasOpenStabilizers hρ v⟩, by
        intro h; ext g
        change (ρ h) ((ρ (h⁻¹ * g)) v) = (ρ g) v
        have hm : ρ (h * (h⁻¹ * g)) = ρ h * ρ (h⁻¹ * g) :=
          map_mul ρ.toMonoidHom h (h⁻¹ * g)
        have hm_v := congrArg (fun L : V →L[ℤ] V ↦ L v) hm
        rw [mul_inv_cancel_left] at hm_v
        exact hm_v.symm⟩
    let y₀ := (K.xPrevIso r01).inv.hom f₀
    refine ⟨y₀, ?_⟩
    apply Subtype.ext
    have hval : (f'.hom y₀).1 = (K.d 0 1).hom f₀ := by
      have h1 : (f'.hom y₀).1 = ((f' ≫ TopModuleCat.kerι S.g).hom) y₀ := rfl
      rw [h1, hf'_ι y₀, hdTo y₀]
      change (((K.xPrevIso r01).inv ≫ (K.xPrevIso r01).hom ≫ K.d 0 1).hom) f₀ = _
      rw [Iso.inv_hom_id_assoc]
    change (f'.hom y₀).1 = z.1
    rw [hval]
    have hz_eq := (toHomogeneous_fromHomogeneous z).symm
    have h1 := congrArg (fun w ↦ w.1.1) hz_eq
    apply Subtype.ext
    rw [TopRep.homogeneousCochains.d_apply A 0 f₀, h1]
    ext g₁ g₂
    rw [topRep_d_one_apply]
    have hv₁ : (fromHomogeneousCyclesHom ρ z).1 g₁ = ρ g₁ v - v := by
      have := congrArg (fun c : ContinuousOneCocycle ρ ↦ c.1 g₁) hv
      exact this.symm
    have hv₂ : (fromHomogeneousCyclesHom ρ z).1 g₂ = ρ g₂ v - v := by
      have := congrArg (fun c : ContinuousOneCocycle ρ ↦ c.1 g₂) hv
      exact this.symm
    change ρ g₂ v - ρ g₁ v = (fromHomogeneousCyclesHom ρ z).1 g₂ - (fromHomogeneousCyclesHom ρ z).1 g₁
    rw [hv₁, hv₂]; abel
  · rintro ⟨x₀, hx₀⟩
    let f₀ : K.X 0 := (K.xPrevIso r01).hom.hom x₀
    refine ⟨f₀.1 1, ?_⟩
    apply Subtype.ext; ext g
    have hf₀_orb : f₀.1 g = ρ g (f₀.1 1) := by
      have hi := f₀.2 g
      have hpt := congrArg (fun φ : C(G, V) ↦ φ g) hi
      change ρ g (f₀.1 (g⁻¹ * g)) = f₀.1 g at hpt
      rw [inv_mul_cancel] at hpt
      exact hpt.symm
    have hz_val : z.1 = (K.d 0 1).hom f₀ := by
      have h1 : z.1 = (f'.hom x₀).1 := congrArg Subtype.val hx₀.symm
      rw [h1]
      have h2 : (f'.hom x₀).1 = ((f' ≫ TopModuleCat.kerι S.g).hom) x₀ := rfl
      rw [h2, hf'_ι x₀, hdTo x₀]; rfl
    have hpt := congrArg (fun F : K.X 1 ↦ F.1 1 g) hz_val
    have hd_pt : ((K.d 0 1).hom f₀).1 1 g = f₀.1 g - f₀.1 1 := by
      rw [TopRep.homogeneousCochains.d_apply A 0 f₀, topRep_d_one_apply]
    change ρ g (f₀.1 1) - f₀.1 1 = z.1.1 1 g
    rw [hpt, hd_pt, hf₀_orb]

/-- **Inhomogeneous Continuous `1`-Cocycle Equivalence**:
For any discrete `G`-representation `ρ : ContRepresentation ℤ G V` with open stabilizers,
`continuousCohomology 1 (TopRep.of ρ)` is canonically isomorphic to continuous `1`-cocycles
modulo continuous `1`-coboundaries. -/
def continuousCohomologyOneEquiv.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ) :
    (continuousCohomology 1 (TopRep.of ρ)) ≃+
      (ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ) :=
  let S := (TopRep.of ρ).homogeneousCochains.sc 1
  let D := topModuleShortComplexLeftHomologyData S
  let f' := (TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero)
  let hIso : continuousCohomology 1 (TopRep.of ρ) ≃+ D.H :=
    { toFun := D.homologyIso.hom.hom
      invFun := D.homologyIso.inv.hom
      left_inv := fun x ↦ by
        change (D.homologyIso.hom ≫ D.homologyIso.inv).hom x = x
        rw [D.homologyIso.hom_inv_id]; rfl
      right_inv := fun y ↦ by
        change (D.homologyIso.inv ≫ D.homologyIso.hom).hom y = y
        rw [D.homologyIso.inv_hom_id]; rfl
      map_add' := fun x y ↦ map_add D.homologyIso.hom.hom x y }
  let qInv : (ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ) →+ D.H :=
    QuotientAddGroup.lift (OneCoboundarySubgroup hρ)
      (D.π.hom.toLinearMap.toAddMonoidHom.comp (toHomogeneousCyclesHom ρ))
      (by
        intro c hc
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
        have hmem : toHomogeneousCyclesHom ρ c ∈ LinearMap.range f'.hom.toLinearMap := by
          apply (mem_coboundary_iff_mem_range_f' hρ (toHomogeneousCyclesHom ρ c)).mp
          rwa [fromHomogeneous_toHomogeneous]
        obtain ⟨x₀, hx₀⟩ := hmem
        change (TopModuleCat.cokerπ f').hom (toHomogeneousCyclesHom ρ c) = 0
        rw [← hx₀]
        change ((f' ≫ TopModuleCat.cokerπ f').hom) x₀ = 0
        rw [TopModuleCat.comp_cokerπ]; rfl)
  have hqInv_bij : Function.Bijective qInv := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq0
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [QuotientAddGroup.eq_zero_iff]
      have hπ0 : (TopModuleCat.cokerπ f').hom (toHomogeneousCyclesHom ρ c) = 0 := hq0
      have hmem : toHomogeneousCyclesHom ρ c ∈ LinearMap.range f'.hom.toLinearMap :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range f'.hom.toLinearMap)).mp hπ0
      have hcob := (mem_coboundary_iff_mem_range_f' hρ (toHomogeneousCyclesHom ρ c)).mpr hmem
      rwa [fromHomogeneous_toHomogeneous] at hcob
    · intro y
      obtain ⟨z, rfl⟩ := TopModuleCat.cokerπ_surjective f' y
      let z' : D.K := z
      refine ⟨QuotientAddGroup.mk (fromHomogeneousCyclesHom ρ z'), ?_⟩
      exact congrArg D.π.hom (toHomogeneous_fromHomogeneous z')
  hIso.trans (AddEquiv.ofBijective qInv hqInv_bij).symm

/-- Pushforward/pullback homomorphism on continuous `1`-cocycles induced by `(φ : H →ₜ* G)` and
`(f : TopRep.res φ.toMonoidHom (TopRep.of ρ) ⟶ TopRep.of σ)`, sending `c` to `h ↦ f (c (φ h))`. -/
def mapContinuousOneCocycleHom.{u} {G H V W' : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W'] [TopologicalSpace W'] [IsTopologicalAddGroup W']
    {ρ : ContRepresentation ℤ G V} {σ : ContRepresentation ℤ H W'}
    (φ : H →ₜ* G) (f : TopRep.res φ.toMonoidHom (TopRep.of ρ) ⟶ TopRep.of σ) :
    ContinuousOneCocycle ρ →+ ContinuousOneCocycle σ where
  toFun c :=
    ⟨⟨fun h ↦ f.hom (c.1 (φ h)), f.hom.cont.comp (c.1.continuous.comp φ.continuous)⟩, by
      intro h₁ h₂
      change f.hom (c.1 (φ (h₁ * h₂))) =
        f.hom (c.1 (φ h₁)) + σ h₁ (f.hom (c.1 (φ h₂)))
      rw [map_mul φ, c.2 (φ h₁) (φ h₂), map_add]
      congr 1
      have hint := f.hom.isIntertwining' h₁
      exact congrArg (fun L : V →L[ℤ] W' ↦ L (c.1 (φ h₂))) hint⟩
  map_zero' := by
    apply Subtype.ext; ext h
    change f.hom 0 = 0
    exact map_zero f.hom
  map_add' c₁ c₂ := by
    apply Subtype.ext; ext h
    change f.hom (c₁.1 (φ h) + c₂.1 (φ h)) = f.hom (c₁.1 (φ h)) + f.hom (c₂.1 (φ h))
    exact map_add f.hom _ _

/-- Induced homomorphism on continuous `1`-cocycle quotients under `(φ, f)`. -/
def mapOneCocycleQuotientHom.{u} {G H V W' : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup W'] [TopologicalSpace W'] [DiscreteTopology W'] [IsTopologicalAddGroup W']
    {ρ : ContRepresentation ℤ G V} {σ : ContRepresentation ℤ H W'}
    (hρ : HasOpenStabilizers ρ) (hσ : HasOpenStabilizers σ)
    (φ : H →ₜ* G) (f : TopRep.res φ.toMonoidHom (TopRep.of ρ) ⟶ TopRep.of σ) :
    (ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ) →+
      (ContinuousOneCocycle σ ⧸ OneCoboundarySubgroup hσ) :=
  QuotientAddGroup.map (OneCoboundarySubgroup hρ) (OneCoboundarySubgroup hσ)
    (mapContinuousOneCocycleHom φ f)
    (by
      rintro _ ⟨v, rfl⟩
      refine ⟨f.hom v, ?_⟩
      apply Subtype.ext; ext h
      change σ h (f.hom v) - f.hom v = f.hom (ρ (φ h) v - v)
      rw [map_sub]
      congr 1
      exact (congrArg (fun L : V →L[ℤ] W' ↦ L v) (f.hom.isIntertwining' h)).symm)

theorem continuousCohomologyOneEquiv_symm_mk.{u} {G V : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} (hρ : HasOpenStabilizers ρ)
    (c : ContinuousOneCocycle ρ) :
    (continuousCohomologyOneEquiv hρ).symm (QuotientAddGroup.mk c) =
      let D := topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)
      D.homologyIso.inv.hom (D.π.hom (toHomogeneousCyclesHom ρ c)) :=
  rfl

/-- **Naturality of `continuousCohomologyOneEquiv` under `ContinuousCohomology.map`**:
`ContinuousCohomology.map φ f 1` transports under `continuousCohomologyOneEquiv` to
`mapOneCocycleQuotientHom hρ hσ φ f` (`[c] ↦ [h ↦ f (c (φ h))]`). -/
theorem continuousCohomologyOneEquiv_map.{u} {G H V W' : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup W'] [TopologicalSpace W'] [DiscreteTopology W'] [IsTopologicalAddGroup W']
    {ρ : ContRepresentation ℤ G V} {σ : ContRepresentation ℤ H W'}
    (hρ : HasOpenStabilizers ρ) (hσ : HasOpenStabilizers σ)
    (φ : H →ₜ* G) (f : TopRep.res φ.toMonoidHom (TopRep.of ρ) ⟶ TopRep.of σ)
    (x : continuousCohomology 1 (TopRep.of ρ)) :
    continuousCohomologyOneEquiv hσ ((ContinuousCohomology.map φ f 1).hom x) =
      mapOneCocycleQuotientHom hρ hσ φ f (continuousCohomologyOneEquiv hρ x) := by
  obtain ⟨q, rfl⟩ := (continuousCohomologyOneEquiv hρ).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  apply (continuousCohomologyOneEquiv hσ).symm.injective
  rw [AddEquiv.symm_apply_apply]
  change (ContinuousCohomology.map φ f 1).hom
      ((continuousCohomologyOneEquiv hρ).symm (QuotientAddGroup.mk c)) =
    (continuousCohomologyOneEquiv hσ).symm
      (QuotientAddGroup.mk (mapContinuousOneCocycleHom φ f c))
  rw [continuousCohomologyOneEquiv_symm_mk hρ c,
    continuousCohomologyOneEquiv_symm_mk hσ (mapContinuousOneCocycleHom φ f c)]
  let X := TopRep.of ρ
  let Y := TopRep.of σ
  let S₁ := X.homogeneousCochains.sc 1
  let S₂ := Y.homogeneousCochains.sc 1
  let D₁ := topModuleShortComplexLeftHomologyData S₁
  let D₂ := topModuleShortComplexLeftHomologyData S₂
  let m_sc : S₁.homology ⟶ S₂.homology := ContinuousCohomology.map φ f 1
  have hlhs_step :
      (ContinuousCohomology.map φ f 1).hom
          (D₁.homologyIso.inv.hom (D₁.π.hom (toHomogeneousCyclesHom ρ c))) =
        ((D₁.π ≫ D₁.homologyIso.inv ≫ m_sc).hom) (toHomogeneousCyclesHom ρ c) := rfl
  have hrhs_step :
      D₂.homologyIso.inv.hom
          (D₂.π.hom (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c))) =
        ((D₂.π ≫ D₂.homologyIso.inv).hom)
          (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c)) := rfl
  rw [hlhs_step, hrhs_step, D₁.π_comp_homologyIso_inv_assoc, D₂.π_comp_homologyIso_inv]
  have hπ_map :
      ((D₁.cyclesIso.inv ≫ S₁.homologyπ ≫ m_sc).hom) (toHomogeneousCyclesHom ρ c) =
        (S₂.homologyπ.hom)
          (((D₁.cyclesIso.inv ≫ ContinuousCohomology.cocyclesMap φ f 1).hom)
            (toHomogeneousCyclesHom ρ c)) := by
    have hpm := congrArg
      (fun u : ContinuousCohomology.cocycles X 1 ⟶ continuousCohomology 1 Y ↦
        TopModuleCat.Hom.hom u ((D₁.cyclesIso.inv.hom) (toHomogeneousCyclesHom ρ c)))
      (ContinuousCohomology.π_map φ f 1)
    exact hpm
  rw [hπ_map]
  suffices hcyc :
      (D₁.cyclesIso.inv ≫ ContinuousCohomology.cocyclesMap φ f 1).hom
          (toHomogeneousCyclesHom ρ c) =
        D₂.cyclesIso.inv.hom
          (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c)) by
    change (S₂.homologyπ.hom)
        (((D₁.cyclesIso.inv ≫ ContinuousCohomology.cocyclesMap φ f 1).hom)
          (toHomogeneousCyclesHom ρ c)) =
      (S₂.homologyπ.hom)
        (D₂.cyclesIso.inv.hom
          (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c)))
    rw [hcyc]
  -- Apply the monomorphism `S₂.iCycles = Y.homogeneousCochains.iCycles 1`
  have hinj : Function.Injective S₂.iCycles.hom := by
    have hEq : S₂.iCycles = D₂.cyclesIso.hom ≫ D₂.i :=
      (D₂.cyclesIso_hom_comp_i).symm
    intro a b hab
    have h1 : (D₂.cyclesIso.hom ≫ D₂.i).hom a = (D₂.cyclesIso.hom ≫ D₂.i).hom b := by
      rwa [← hEq]
    have h2 : D₂.cyclesIso.hom.hom a = D₂.cyclesIso.hom.hom b :=
      Subtype.ext h1
    have h3 := congrArg D₂.cyclesIso.inv.hom h2
    simpa [show ∀ u, D₂.cyclesIso.inv.hom (D₂.cyclesIso.hom.hom u) = u from fun u ↦ by
      change (D₂.cyclesIso.hom ≫ D₂.cyclesIso.inv).hom u = u
      rw [D₂.cyclesIso.hom_inv_id]; rfl] using h3
  apply hinj
  have hrhs : S₂.iCycles.hom
      (D₂.cyclesIso.inv.hom
        (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c))) =
      (toHomogeneousOneCochain (mapContinuousOneCocycleHom φ f c)) := by
    change (D₂.cyclesIso.inv ≫ S₂.iCycles).hom
        (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c)) = _
    rw [D₂.cyclesIso_inv_comp_iCycles]
    rfl
  have hlhs : S₂.iCycles.hom
      (((D₁.cyclesIso.inv ≫ ContinuousCohomology.cocyclesMap φ f 1).hom)
        (toHomogeneousCyclesHom ρ c)) =
      (((ContinuousCohomology.cochainsMap φ f).f 1).hom) (toHomogeneousOneCochain c) := by
    have hcm : ContinuousCohomology.cocyclesMap φ f 1 ≫ S₂.iCycles =
        S₁.iCycles ≫ (ContinuousCohomology.cochainsMap φ f).f 1 :=
      ShortComplex.cyclesMap_i ((HomologicalComplex.shortComplexFunctor _ _ 1).map
        (ContinuousCohomology.cochainsMap φ f))
    have hcm_pt := congrArg
      (fun u : ContinuousCohomology.cocycles X 1 ⟶ Y.homogeneousCochains.X 1 ↦
        TopModuleCat.Hom.hom u ((D₁.cyclesIso.inv.hom) (toHomogeneousCyclesHom ρ c))) hcm
    refine hcm_pt.trans ?_
    change ((D₁.cyclesIso.inv ≫ S₁.iCycles) ≫ (ContinuousCohomology.cochainsMap φ f).f 1).hom
        (toHomogeneousCyclesHom ρ c) = _
    rw [D₁.cyclesIso_inv_comp_iCycles]
    rfl
  rw [hlhs, hrhs]
  apply Subtype.ext
  rw [ContinuousCohomology.cochainsMap_f_hom φ f 1, ContinuousCohomology.resolutionMap_succ,
    ContinuousCohomology.resolutionMap_succ, ContinuousCohomology.resolutionMap_zero]
  ext h₁ h₂
  change f.hom (c.1 (φ h₂) - c.1 (φ h₁)) = f.hom (c.1 (φ h₂)) - f.hom (c.1 (φ h₁))
  exact map_sub f.hom _ _

/-- Every open subgroup `U` of a compact topological group `G` has finite left-coset quotient
`Finite (G ⧸ U)`. -/
theorem finite_quotient_of_isOpen_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    Finite (G ⧸ U) := by
  let cosetSet : G ⧸ U → Set G := fun q ↦ {g : G | (g : G ⧸ U) = q}
  have hopen : ∀ q : G ⧸ U, IsOpen (cosetSet q) := by
    intro q
    let r := Quotient.out q
    have heq : cosetSet q = (fun g : G ↦ r⁻¹ * g) ⁻¹' (U : Set G) := by
      ext g
      change (g : G ⧸ U) = q ↔ r⁻¹ * g ∈ U
      conv_lhs => rw [← Quotient.out_eq q, eq_comm]
      exact QuotientGroup.eq
    rw [heq]
    exact hU.preimage (continuous_const.mul continuous_id)
  have hcov : (Set.univ : Set G) ⊆ ⋃ q : G ⧸ U, cosetSet q := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨(g : G ⧸ U), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover cosetSet hopen hcov
  have huniv : (s : Set (G ⧸ U)) = Set.univ := by
    ext q
    simp only [Set.mem_univ, iff_true]
    have hmem := hs (Set.mem_univ (Quotient.out q))
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨q', hq's, hq'_eq⟩ := hmem
    have hout : ((Quotient.out q : G) : G ⧸ U) = q := Quotient.out_eq q
    have hqq' : q = q' := hout.symm.trans hq'_eq
    rwa [hqq']
  exact Finite.of_finite_univ (huniv ▸ s.finite_toSet)

/-- Conjugate subgroup `g U g⁻¹ = {x : G | g⁻¹ * x * g ∈ U}`. -/
def conjSubgroup {G : Type*} [Group G] (U : Subgroup G) (g : G) : Subgroup G where
  carrier := {x : G | g⁻¹ * x * g ∈ U}
  one_mem' := by simp [U.one_mem]
  mul_mem' {a b} ha hb := by
    have hcalc : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
    change g⁻¹ * (a * b) * g ∈ U
    rw [hcalc]
    exact U.mul_mem ha hb
  inv_mem' {a} ha := by
    have hcalc : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
    change g⁻¹ * a⁻¹ * g ∈ U
    rw [hcalc]
    exact U.inv_mem ha

/-- Normal core `⨅ g : G, conjSubgroup U g` of a subgroup `U ≤ G`. -/
def normalCoreSubgroup {G : Type*} [Group G] (U : Subgroup G) : Subgroup G :=
  ⨅ g : G, conjSubgroup U g

instance instNormalCoreSubgroupNormal {G : Type*} [Group G] (U : Subgroup G) :
    (normalCoreSubgroup U).Normal where
  conj_mem n hn h := by
    rw [normalCoreSubgroup, Subgroup.mem_iInf] at hn ⊢
    intro g
    have hmem := hn (h⁻¹ * g)
    change (h⁻¹ * g)⁻¹ * n * (h⁻¹ * g) ∈ U at hmem
    change g⁻¹ * (h * n * h⁻¹) * g ∈ U
    have hcalc : g⁻¹ * (h * n * h⁻¹) * g = (h⁻¹ * g)⁻¹ * n * (h⁻¹ * g) := by group
    rwa [hcalc]

theorem normalCoreSubgroup_le {G : Type*} [Group G] (U : Subgroup G) :
    normalCoreSubgroup U ≤ U := by
  intro x hx
  rw [normalCoreSubgroup, Subgroup.mem_iInf] at hx
  have h1 := hx 1
  change (1 : G)⁻¹ * x * 1 ∈ U at h1
  simpa using h1

/-- In a compact topological group `G`, the normal core of any open subgroup `U` is open. -/
theorem isOpen_normalCoreSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    IsOpen ((normalCoreSubgroup U : Subgroup G) : Set G) := by
  have _ : Finite (G ⧸ U) := finite_quotient_of_isOpen_subgroup U hU
  have hEq : ((normalCoreSubgroup U : Subgroup G) : Set G) =
      ⋂ q : G ⧸ U, ((conjSubgroup U (Quotient.out q) : Subgroup G) : Set G) := by
    ext x
    simp only [SetLike.mem_coe, normalCoreSubgroup, Subgroup.mem_iInf, Set.mem_iInter]
    constructor
    · intro hx q; exact hx (Quotient.out q)
    · intro hx g
      let q : G ⧸ U := (g : G ⧸ U)
      let r : G := Quotient.out q
      have hr_eq : (r : G ⧸ U) = (g : G ⧸ U) := Quotient.out_eq q
      have hu : r⁻¹ * g ∈ U := QuotientGroup.eq.mp hr_eq
      have hxr : r⁻¹ * x * r ∈ U := hx q
      change g⁻¹ * x * g ∈ U
      have hcalc : g⁻¹ * x * g = (r⁻¹ * g)⁻¹ * (r⁻¹ * x * r) * (r⁻¹ * g) := by group
      rw [hcalc]
      exact U.mul_mem (U.mul_mem (U.inv_mem hu) hxr) hu
  rw [hEq]
  refine isOpen_iInter_of_finite fun q ↦ ?_
  let r := Quotient.out q
  exact hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- For any field `K` and any `x : AlgebraicClosure K`, the stabilizer
`{σ : Field.absoluteGaloisGroup K | σ.toAlgHom x = x}` is open in Krull topology. -/
theorem isOpen_galois_fix_singleton {K : Type*} [Field K] (x : AlgebraicClosure K) :
    IsOpen {σ : Field.absoluteGaloisGroup K | σ.toAlgHom x = x} := by
  let S : Subgroup Gal(AlgebraicClosure K / K) :=
    { carrier := {σ : Gal(AlgebraicClosure K / K) | σ x = x}
      one_mem' := rfl
      mul_mem' := fun {σ τ} hσ hτ ↦ by change σ (τ x) = x; rw [hτ, hσ]
      inv_mem' := fun {σ} hσ ↦ by
        change σ.symm x = x
        exact (AlgEquiv.symm_apply_eq σ).mpr hσ.symm }
  let E := IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K))
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have _ : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx_int
  have hnhds : (S : Set Gal(AlgebraicClosure K / K)) ∈ 𝓝 (1 : Gal(AlgebraicClosure K / K)) := by
    rw [krullTopology_mem_nhds_one_iff K (AlgebraicClosure K)]
    refine ⟨E, inferInstance, ?_⟩
    intro σ hσ
    have hfix := hσ ⟨x, IntermediateField.subset_adjoin K ({x} : Set (AlgebraicClosure K)) rfl⟩
    exact hfix
  exact Subgroup.isOpen_of_mem_nhds S hnhds

/-- `ellipticContRep W` has open stabilizers for every `W : WeierstrassCurve ℚ`. -/
theorem hasOpenStabilizers_ellipticContRep (W : WeierstrassCurve ℚ) :
    HasOpenStabilizers (ellipticContRep W) := by
  intro P
  rcases P with _ | ⟨x, y, h⟩
  · change IsOpen {σ : Field.absoluteGaloisGroup ℚ | ellipticContRep W σ 0 = 0}
    have huniv : {σ : Field.absoluteGaloisGroup ℚ | ellipticContRep W σ 0 = 0} = Set.univ := by
      ext σ; simp
    rw [huniv]; exact isOpen_univ
  · change IsOpen
      {σ : Field.absoluteGaloisGroup ℚ | ellipticContRep W σ (Point.some x y h) = Point.some x y h}
    have hinter :
        {σ : Field.absoluteGaloisGroup ℚ | ellipticContRep W σ (Point.some x y h) = Point.some x y h} =
        {σ : Field.absoluteGaloisGroup ℚ | σ.toAlgHom x = x} ∩
          {σ : Field.absoluteGaloisGroup ℚ | σ.toAlgHom y = y} := by
      ext σ
      change Point.map σ.toAlgHom (Point.some x y h) = Point.some x y h ↔ _
      rw [Point.map_some, Point.some.injEq]
      rfl
    rw [hinter]
    exact (isOpen_galois_fix_singleton x).inter (isOpen_galois_fix_singleton y)

/-- **Profinite Galois Cohomology Torsion Theorem**:
For any characteristic-zero field `K` and any discrete continuous representation
`ρ : ContRepresentation ℤ (Field.absoluteGaloisGroup K) V` with open stabilizers, every cohomology
class `x : continuousCohomology 1 (TopRep.of ρ)` has finite additive order (`IsOfFinAddOrder x`). -/
theorem isOfFinAddOrder_continuousCohomology_one_galois.{u} {K V : Type u} [Field K] [CharZero K]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ (Field.absoluteGaloisGroup K) V}
    (hρ : HasOpenStabilizers ρ)
    (x : continuousCohomology 1 (TopRep.of ρ)) :
    IsOfFinAddOrder x := by
  let _ : CompactSpace (Field.absoluteGaloisGroup K) := by
    change CompactSpace Gal(AlgebraicClosure K / K)
    infer_instance
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  let q := continuousCohomologyOneEquiv hρ x
  obtain ⟨c, hcq⟩ := QuotientAddGroup.mk_surjective q
  have hc0_open : IsOpen (c.1 ⁻¹' ({0} : Set V)) :=
    (isOpen_discrete ({0} : Set V)).preimage c.1.continuous
  have hc0_nhds : (c.1 ⁻¹' ({0} : Set V) : Set Gal(AlgebraicClosure K / K)) ∈
      𝓝 (1 : Gal(AlgebraicClosure K / K)) :=
    hc0_open.mem_nhds (oneCocycle_apply_one c)
  obtain ⟨E, hE_fd, hE_sub⟩ :=
    (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K)
      (c.1 ⁻¹' ({0} : Set V) : Set Gal(AlgebraicClosure K / K))).mp hc0_nhds
  have hU₁_nhds : ((E.fixingSubgroup : Subgroup Gal(AlgebraicClosure K / K)) :
      Set Gal(AlgebraicClosure K / K)) ∈ 𝓝 (1 : Gal(AlgebraicClosure K / K)) :=
    (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) _).mpr ⟨E, hE_fd, Set.Subset.rfl⟩
  let U₁ : Subgroup (Field.absoluteGaloisGroup K) := E.fixingSubgroup
  have hU₁_open : IsOpen (U₁ : Set (Field.absoluteGaloisGroup K)) :=
    Subgroup.isOpen_of_mem_nhds U₁ hU₁_nhds
  let M : Subgroup (Field.absoluteGaloisGroup K) := normalCoreSubgroup U₁
  have hM_open : IsOpen (M : Set (Field.absoluteGaloisGroup K)) :=
    isOpen_normalCoreSubgroup U₁ hU₁_open
  have _ : Finite (Field.absoluteGaloisGroup K ⧸ M) :=
    finite_quotient_of_isOpen_subgroup M hM_open
  let _ : Fintype (Field.absoluteGaloisGroup K ⧸ M) := Fintype.ofFinite _
  have hc_zero_on_M : ∀ u : Field.absoluteGaloisGroup K, u ∈ M → c.1 u = 0 := by
    intro u hu
    exact hE_sub (normalCoreSubgroup_le U₁ hu)
  have hc_right_M : ∀ (g u : Field.absoluteGaloisGroup K), u ∈ M → c.1 (g * u) = c.1 g := by
    intro g u hu
    rw [c.2 g u, hc_zero_on_M u hu, map_zero, add_zero]
  let cBar : (Field.absoluteGaloisGroup K ⧸ M) → V := fun τ ↦ c.1 (Quotient.out τ)
  have hcBar_mk : ∀ g : Field.absoluteGaloisGroup K,
      cBar (g : Field.absoluteGaloisGroup K ⧸ M) = c.1 g := by
    intro g
    dsimp [cBar]
    let r := Quotient.out (g : Field.absoluteGaloisGroup K ⧸ M)
    have hr_eq : (r : Field.absoluteGaloisGroup K ⧸ M) = (g : Field.absoluteGaloisGroup K ⧸ M) :=
      Quotient.out_eq _
    have hu : r⁻¹ * g ∈ M := QuotientGroup.eq.mp hr_eq
    have hmul : g = r * (r⁻¹ * g) := (mul_inv_cancel_left r g).symm
    conv_rhs => rw [hmul]
    exact (hc_right_M r (r⁻¹ * g) hu).symm
  let m : ℕ := Fintype.card (Field.absoluteGaloisGroup K ⧸ M)
  have hm_pos : 0 < m := Fintype.card_pos
  let S : V := ∑ τ : Field.absoluteGaloisGroup K ⧸ M, cBar τ
  have hcob_m : m • c = principalOneCocycleHom hρ (-S) := by
    apply Subtype.ext; ext g
    have hsum_left :
        (∑ τ : Field.absoluteGaloisGroup K ⧸ M,
          cBar ((g : Field.absoluteGaloisGroup K ⧸ M) * τ)) = S :=
      Fintype.sum_equiv (Equiv.mulLeft (g : Field.absoluteGaloisGroup K ⧸ M)) _ _ (fun _ ↦ rfl)
    have hterm : ∀ τ : Field.absoluteGaloisGroup K ⧸ M,
        cBar ((g : Field.absoluteGaloisGroup K ⧸ M) * τ) = c.1 g + ρ g (cBar τ) := by
      intro τ
      let t := Quotient.out τ
      have hqt : ((g * t : Field.absoluteGaloisGroup K) : Field.absoluteGaloisGroup K ⧸ M) =
          (g : Field.absoluteGaloisGroup K ⧸ M) * τ := by
        have ht : (t : Field.absoluteGaloisGroup K ⧸ M) = τ := Quotient.out_eq τ
        change (g : Field.absoluteGaloisGroup K ⧸ M) * (t : Field.absoluteGaloisGroup K ⧸ M) = _
        rw [ht]
      rw [← hqt, hcBar_mk (g * t), c.2 g t]
    have hsum_eq : S = m • c.1 g + ρ g S := by
      calc S = ∑ τ : Field.absoluteGaloisGroup K ⧸ M,
            cBar ((g : Field.absoluteGaloisGroup K ⧸ M) * τ) := hsum_left.symm
        _ = ∑ τ : Field.absoluteGaloisGroup K ⧸ M, (c.1 g + ρ g (cBar τ)) := by
            simp_rw [hterm]
        _ = m • c.1 g + ρ g S := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum]
    change m • c.1 g = ρ g (-S) - (-S)
    rw [map_neg]
    exact eq_of_sub_eq_zero (by
      have h1 : m • c.1 g - (-(ρ g S) - (-S)) = (m • c.1 g + ρ g S) - S := by abel
      rw [h1, ← hsum_eq, sub_self])
  refine ⟨m, hm_pos, ?_⟩
  apply (continuousCohomologyOneEquiv hρ).injective
  rw [map_nsmul, map_zero]
  change m • q = 0
  rw [← hcq, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact ⟨-S, hcob_m.symm⟩

/-- Every cohomology class in `continuousCohomology 1 (ellipticTopRep W)` is torsion. -/
theorem isOfFinAddOrder_ellipticCohomology_one (W : WeierstrassCurve ℚ)
    (x : continuousCohomology 1 (ellipticTopRep W)) :
    IsOfFinAddOrder x :=
  isOfFinAddOrder_continuousCohomology_one_galois (hasOpenStabilizers_ellipticContRep W) x

/-- **Torsion Theorem for `Ш(W/ℚ)`**:
Every element of `ellipticTateShafarevich W` has finite additive order (`IsOfFinAddOrder`). -/
theorem isOfFinAddOrder_ellipticTateShafarevich (W : WeierstrassCurve ℚ)
    (x : ellipticTateShafarevich W) :
    IsOfFinAddOrder x := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  obtain ⟨m, hm_pos, hm0⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_ellipticCohomology_one W x.1)
  exact ⟨m, hm_pos, Subtype.ext (by simpa using hm0)⟩

end InhomogeneousOneCocyclesAndTorsion



/-! ## Section 3: Galois Fixed Points, Unconditional `m`-Divisibility, and `m`-Torsion `W[m](ℚ̄)` -/

section GaloisFixedPointsAndAlgebraicDivision

/-- Every element of `AlgebraicClosure K` (`[CharZero K]`) fixed by `Field.absoluteGaloisGroup K`
lies in the image of `algebraMap K (AlgebraicClosure K)`. -/
theorem mem_range_algebraMap_of_galois_fixed {K : Type*} [Field K] [CharZero K]
    (x : AlgebraicClosure K)
    (hx : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom x = x) :
    ∃ q : K, algebraMap K (AlgebraicClosure K) q = x := by
  let E₀ := IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K))
  have _ : FiniteDimensional K E₀ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let F := IntermediateField.normalClosure K E₀ (AlgebraicClosure K)
  have _ : FiniteDimensional K F :=
    normalClosure.is_finiteDimensional K E₀ (AlgebraicClosure K)
  have _ : Normal K F := normalClosure.normal K E₀ (AlgebraicClosure K)
  have _ : IsGalois K F := IsGalois.mk
  have hxE₀ : x ∈ E₀ := IntermediateField.subset_adjoin K ({x} : Set (AlgebraicClosure K)) rfl
  have hxF : x ∈ F := IntermediateField.le_normalClosure E₀ hxE₀
  have hmem_fix : (⟨x, hxF⟩ : F) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(F / K)) := by
    intro ⟨τ, _⟩
    let σ : Gal(AlgebraicClosure K / K) := τ.liftNormal (AlgebraicClosure K)
    have hlift : σ (algebraMap F (AlgebraicClosure K) ⟨x, hxF⟩) =
        algebraMap F (AlgebraicClosure K) (τ ⟨x, hxF⟩) :=
      AlgEquiv.liftNormal_commutes τ (AlgebraicClosure K) ⟨x, hxF⟩
    apply Subtype.ext
    change algebraMap F (AlgebraicClosure K) (τ ⟨x, hxF⟩) = x
    rw [← hlift]
    exact hx σ
  rw [IsGalois.fixedField_top] at hmem_fix
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem_fix
  exact ⟨q, congrArg Subtype.val hq⟩

/-- `AddMonoidHom` wrapper for `Point.map (W' := W.toAffine) f` with domain `EllipticAlgPoints W`. -/
def ellipticAlgPointsMap {L : Type*} [Field L] [Algebra ℚ L]
    (W : WeierstrassCurve ℚ) (f : AlgebraicClosure ℚ →ₐ[ℚ] L) :
    EllipticAlgPoints W →+ (W.toAffine.baseChange L).Point :=
  Point.map (W' := W.toAffine) f

theorem ellipticAlgPointsMap_injective {L : Type*} [Field L] [Algebra ℚ L]
    (W : WeierstrassCurve ℚ) (f : AlgebraicClosure ℚ →ₐ[ℚ] L) :
    Function.Injective (ellipticAlgPointsMap W f) :=
  Point.map_injective f

theorem ellipticAlgPointsMap_comp {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    [Algebra ℚ L₁] [Algebra ℚ L₂] (W : WeierstrassCurve ℚ)
    (g : L₁ →ₐ[ℚ] L₂) (f : AlgebraicClosure ℚ →ₐ[ℚ] L₁) (Q : EllipticAlgPoints W) :
    Point.map (W' := W.toAffine) g (ellipticAlgPointsMap W f Q) =
      ellipticAlgPointsMap W (g.comp f) Q := by
  let Q' : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point := Q
  change Point.map (W' := W.toAffine) g (Point.map (W' := W.toAffine) f Q') =
    Point.map (W' := W.toAffine) (g.comp f) Q'
  rcases Q' with _ | ⟨x, y, h⟩
  · rfl
  · simp only [Point.map_some]
    rfl

/-- Inclusion of `(W.toAffine.baseChange ℚ).Point` into `(ellipticContRep W).invariants`. -/
theorem point_map_ofId_mem_invariants (W : WeierstrassCurve ℚ)
    (P : (W.toAffine.baseChange ℚ).Point) :
    Point.map (W' := W.toAffine) (Algebra.ofId ℚ (AlgebraicClosure ℚ)) P ∈
      (ellipticContRep W).invariants := by
  intro σ
  let τ : Gal(AlgebraicClosure ℚ / ℚ) := σ
  change Point.map (W' := W.toAffine) τ.toAlgHom
    (Point.map (W' := W.toAffine) (Algebra.ofId ℚ (AlgebraicClosure ℚ)) P) =
    Point.map (W' := W.toAffine) (Algebra.ofId ℚ (AlgebraicClosure ℚ)) P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [Point.map_some, Point.map_some, Point.some.injEq]
    exact ⟨τ.commutes x, τ.commutes y⟩

/-- Auxiliary additive equivalence `W.toAffine.Point ≃+ (W.toAffine.baseChange ℚ).Point`. -/
def ratBaseChangePointEquiv (W : WeierstrassCurve ℚ) :
    W.toAffine.Point ≃+ (W.toAffine.baseChange ℚ).Point := by
  have hEq : W.toAffine = W.toAffine.baseChange ℚ := by
    ext <;> simp
  exact hEq ▸ AddEquiv.refl _

/-- Additive equivalence `W.toAffine.Point ≃+ (ellipticContRep W).invariants` identifying rational
points `W(ℚ)` with the `G_ℚ`-invariants `W(ℚ̄)^{G_ℚ}`. -/
def ellipticAlgInvariantsEquiv (W : WeierstrassCurve ℚ) :
    W.toAffine.Point ≃+ (ellipticContRep W).invariants := by
  let ι : ℚ →ₐ[ℚ] AlgebraicClosure ℚ := Algebra.ofId ℚ (AlgebraicClosure ℚ)
  let toInv : (W.toAffine.baseChange ℚ).Point →+ (ellipticContRep W).invariants :=
    { toFun := fun P ↦ ⟨Point.map (W' := W.toAffine) ι P, point_map_ofId_mem_invariants W P⟩
      map_zero' := Subtype.ext (map_zero (Point.map (W' := W.toAffine) ι))
      map_add' := fun P Q ↦ Subtype.ext (map_add (Point.map (W' := W.toAffine) ι) P Q) }
  refine (ratBaseChangePointEquiv W).trans (AddEquiv.ofBijective toInv ⟨?_, ?_⟩)
  · intro P Q hPQ
    exact Point.map_injective ι (congrArg Subtype.val hPQ)
  · rintro ⟨P, hP⟩
    rcases P with _ | ⟨x, y, h⟩
    · refine ⟨0, ?_⟩
      apply Subtype.ext
      exact map_zero (Point.map (W' := W.toAffine) ι)
    · have hx_fix : ∀ σ : Field.absoluteGaloisGroup ℚ, σ.toAlgHom x = x := by
        intro σ
        let τ : Gal(AlgebraicClosure ℚ / ℚ) := σ
        have hσ : Point.map (W' := W.toAffine) τ.toAlgHom (Point.some x y h) =
            Point.some x y h := hP σ
        rw [Point.map_some, Point.some.injEq] at hσ
        exact hσ.1
      have hy_fix : ∀ σ : Field.absoluteGaloisGroup ℚ, σ.toAlgHom y = y := by
        intro σ
        let τ : Gal(AlgebraicClosure ℚ / ℚ) := σ
        have hσ : Point.map (W' := W.toAffine) τ.toAlgHom (Point.some x y h) =
            Point.some x y h := hP σ
        rw [Point.map_some, Point.some.injEq] at hσ
        exact hσ.2
      obtain ⟨qx, hqx⟩ := mem_range_algebraMap_of_galois_fixed x hx_fix
      obtain ⟨qy, hqy⟩ := mem_range_algebraMap_of_galois_fixed y hy_fix
      have hιx : ι qx = x := hqx
      have hιy : ι qy = y := hqy
      have hns_q : (W.toAffine.baseChange ℚ).Nonsingular qx qy := by
        refine (W.toAffine.baseChange_nonsingular ι.injective qx qy).mp ?_
        rw [hιx, hιy]
        exact h
      refine ⟨Point.some qx qy hns_q, ?_⟩
      apply Subtype.ext
      change Point.map (W' := W.toAffine) ι (Point.some qx qy hns_q) = Point.some x y h
      rw [Point.map_some, Point.some.injEq]
      exact ⟨hιx, hιy⟩

/-- Non-archimedean-free embedding `AlgebraicClosure ℚ →ₐ[ℚ] ℂ` via `IsAlgClosed.lift`. -/
def algClosureRatToComplex : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

/-- Restriction of `algClosureRatToComplex` onto its `IntermediateField` image. -/
def algClosureRatToFieldRange :
    AlgebraicClosure ℚ →ₐ[ℚ] algClosureRatToComplex.fieldRange :=
  RingHom.toRatAlgHom
    { toFun := fun a ↦ ⟨algClosureRatToComplex a, ⟨a, rfl⟩⟩
      map_one' := Subtype.ext (map_one algClosureRatToComplex)
      map_mul' := fun a b ↦ Subtype.ext (map_mul algClosureRatToComplex a b)
      map_zero' := Subtype.ext (map_zero algClosureRatToComplex)
      map_add' := fun a b ↦ Subtype.ext (map_add algClosureRatToComplex a b) }

/-- Algebraicity invariance under any field `R`-algebra homomorphism. -/
theorem isAlgebraic_algHom_iff {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (j : K →ₐ[R] L) (u : K) :
    IsAlgebraic R u ↔ IsAlgebraic R (j u) := by
  constructor
  · exact fun h ↦ h.algHom j
  · rintro ⟨p, hp_ne, hp0⟩
    refine ⟨p, hp_ne, j.injective ?_⟩
    change j (Polynomial.aeval u p) = j 0
    rw [← Polynomial.aeval_algHom_apply, hp0, map_zero]

/-- A complex number `z : ℂ` lies in `Set.range algClosureRatToComplex` if and only if
`IsAlgebraic ℚ z`. -/
theorem mem_range_algClosureRatToComplex_iff (z : ℂ) :
    z ∈ Set.range algClosureRatToComplex ↔ IsAlgebraic ℚ z := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic a).algHom algClosureRatToComplex
  · intro hz
    let p : Polynomial ℚ := minpoly ℚ z
    have hp_int : IsIntegral ℚ z := hz.isIntegral
    have hp_monic : p.Monic := minpoly.monic hp_int
    let p_bar : Polynomial (AlgebraicClosure ℚ) := p.map (algebraMap ℚ (AlgebraicClosure ℚ))
    have hp_bar_splits : p_bar.Splits := IsAlgClosed.splits p_bar
    have hp_bar_monic : p_bar.Monic := hp_monic.map _
    have hprod_bar : p_bar = (p_bar.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      hp_bar_splits.eq_prod_roots_of_monic hp_bar_monic
    have hp_C : p_bar.map algClosureRatToComplex.toRingHom = p.map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
      ext q
      exact algClosureRatToComplex.commutes q
    have heval0 : (p.map (algebraMap ℚ ℂ)).eval z = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval ℚ z
    rw [← hp_C, hprod_bar, Polynomial.map_multiset_prod, Multiset.map_map,
      Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at heval0
    obtain ⟨a, _, ha_ev⟩ := heval0
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha_ev
    exact ⟨a, ha_ev.symm⟩

/-- Surjectivity of `ellipticParamPoint hω₁ τ hA hB` onto all complex affine points of
`shortWeierstrassCurve A B`. -/
theorem shortComplexParam_surjective {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    [(shortWeierstrassCurve A B).IsElliptic]
    (hA : scaleLam ω₁ ^ 4 * tateShortA (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) = B)
    (P : (shortWeierstrassCurve A B).toAffine.Point) :
    ∃ z : ℂ, ellipticParamPoint hω₁ τ hA hB z = P := by
  cases P with
  | zero =>
    exact ⟨0, (ellipticParamPoint_eq_zero_iff hω₁ τ hA hB 0).mpr (zero_mem_periodLattice _ _)⟩
  | some x₀ y₀ hns₀ =>
    set q := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
    set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
    have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    obtain ⟨z, hz_not, hXz⟩ := exists_XE_eq_of_not_mem hω₁ τ x₀
    have hYz_sq : YE ω₁ q z ^ 2 = y₀ ^ 2 := by
      rw [YE_sq_eq_cubic hω₁ τ hA hB hz_not, hXz, shortCurve_eq_of_affine hns₀.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYz_sq with hY | hYneg
    · refine ⟨z, ?_⟩
      obtain ⟨_, hpt⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA hB hz_not
      rw [hpt]
      dsimp [q] at hY
      simp [hXz, hY]
    · have hnz_not : -z ∉ Λ := fun hmem ↦ hz_not (by simpa using neg_mem_periodLattice hmem)
      refine ⟨-z, ?_⟩
      obtain ⟨_, hpt⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA hB hnz_not
      rw [hpt]
      have hXn : XE ω₁ (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) (-z) = x₀ := by
        rw [XE_neg, hXz]
      have hYn : YE ω₁ (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) (-z) = y₀ := by
        dsimp [q] at hq1 hYneg
        rw [YE_neg ω₁ hq1 z, hYneg, neg_neg]
      simp [hXn, hYn]

/-- Real linear independence of the period basis `(ω₁, ω₁ · τ)` in `ℂ`. -/
theorem periodBasis_real_eq_zero_iff {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (r₁ r₂ : ℝ) :
    (r₁ : ℂ) * (ω₁ : ℂ) + (r₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) = 0 ↔ r₁ = 0 ∧ r₂ = 0 := by
  constructor
  · intro h
    have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
    have hfac : ((r₁ : ℂ) + (r₂ : ℂ) * (τ : ℂ)) * (ω₁ : ℂ) = 0 := by
      linear_combination h
    have h0 : (r₁ : ℂ) + (r₂ : ℂ) * (τ : ℂ) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right hω₁_ne
    have him : r₂ * (τ : ℂ).im = 0 := by
      have him0 := congrArg Complex.im h0
      simpa using him0
    have hr₂ : r₂ = 0 := (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    rw [hr₂] at h0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_eq_zero] at h0
    exact ⟨h0, hr₂⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Auxiliary additive equivalence of affine points over a field induced by curve equality. -/
def affinePointEquivOfEq {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve.Affine K}
    (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h
  exact AddEquiv.refl _

/-- The `m`-torsion `AddSubgroup` `{x : G | m • x = 0}` of any `AddCommGroup G`. -/
def nsmulTorsionSubgroup (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {x : G | m • x = 0}
  zero_mem' := smul_zero m
  add_mem' := fun {a b} ha hb ↦ by show m • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha ↦ by show m • (-a) = 0; rw [smul_neg, ha, neg_zero]

/-- Complex uniformization yields surjectivity of `[m]` and `(Fin 2 → ZMod m)` `m`-torsion structure
on `((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point` whenever
`4 * A ^ 3 + 27 * B ^ 2 ≠ 0`. -/
theorem shortBaseChangeComplex_nsmul_and_torsion (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {m : ℕ} (hm : 0 < m) :
    Function.Surjective
      (fun P : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point ↦ m • P) ∧
    Nonempty ((Fin 2 → ZMod m) ≃+
      nsmulTorsionSubgroup
        ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point m) := by
  have _ : NeZero m := ⟨hm.ne'⟩
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_real_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hE_C_ell : (shortWeierstrassCurve (A : ℂ) (B : ℂ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, shortWeierstrassCurve_Δ]
    refine isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) ?_)
    exact_mod_cast hΔ
  let _ : (shortWeierstrassCurve (A : ℂ) (B : ℂ)).IsElliptic := hE_C_ell
  obtain ⟨τ, q_r, ω₁, _, _, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
    exists_real_tate_uniformization_params_all A B hΔ
  have hA : scaleLam ω₁ ^ 4 * tateShortA (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) =
      (A : ℂ) := by
    unfold scaleLam
    rw [hq_eq]
    exact hA_qr
  have hB : scaleLam ω₁ ^ 6 * tateShortB (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) =
      (B : ℂ) := by
    unfold scaleLam
    rw [hq_eq]
    exact hB_qr
  let Φ := ellipticParamAddHom hω₁ τ hA hB
  have hΦ_apply : ∀ z : ℂ, Φ z = ellipticParamPoint hω₁ τ hA hB z := fun _ ↦ rfl
  have hEq_aff :
      (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ =
        (shortWeierstrassCurve (A : ℂ) (B : ℂ)).toAffine := by
    ext <;> simp [shortWeierstrassCurve]
  let E_equiv := affinePointEquivOfEq hEq_aff
  refine ⟨?_, ?_⟩
  · intro Q
    obtain ⟨w, hw⟩ := shortComplexParam_surjective hω₁ τ hA hB (E_equiv Q)
    refine ⟨E_equiv.symm (Φ (w / (m : ℂ))), ?_⟩
    apply E_equiv.injective
    dsimp only
    rw [map_nsmul, E_equiv.apply_symm_apply, ← map_nsmul, hΦ_apply]
    have hmw : m • (w / (m : ℂ)) = w := by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hm_ne]
    rw [hmw, hw]
  · let zOf : (Fin 2 → ZMod m) → ℂ := fun v ↦
      ((v 0).val : ℂ) / (m : ℂ) * (ω₁ : ℂ) +
        ((v 1).val : ℂ) / (m : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
    have hz_tors : ∀ v : Fin 2 → ZMod m,
        E_equiv.symm (Φ (zOf v)) ∈
          nsmulTorsionSubgroup
            ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point m := by
      intro v
      show m • E_equiv.symm (Φ (zOf v)) = 0
      rw [← map_nsmul, ← map_nsmul]
      suffices h0 : Φ (m • zOf v) = 0 by rw [h0, map_zero]
      rw [hΦ_apply, ellipticParamPoint_eq_zero_iff]
      refine ⟨((v 0).val : ℤ), ((v 1).val : ℤ), ?_⟩
      dsimp [zOf]
      rw [nsmul_eq_mul]
      push_cast
      field_simp [hm_ne]
    let ψ : (Fin 2 → ZMod m) →+
        nsmulTorsionSubgroup
          ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point m :=
      { toFun := fun v ↦ ⟨E_equiv.symm (Φ (zOf v)), hz_tors v⟩
        map_zero' := by
          apply Subtype.ext
          have hz0 : zOf 0 = 0 := by simp [zOf]
          change E_equiv.symm (Φ (zOf 0)) = 0
          rw [hz0, map_zero, map_zero]
        map_add' := fun v w ↦ by
          apply Subtype.ext
          change E_equiv.symm (Φ (zOf (v + w))) =
            E_equiv.symm (Φ (zOf v)) + E_equiv.symm (Φ (zOf w))
          rw [← map_add, ← map_add]
          apply congrArg E_equiv.symm
          rw [← sub_eq_zero, ← map_sub, hΦ_apply, ellipticParamPoint_eq_zero_iff]
          let n₀ : ℕ := ((v 0).val + (w 0).val) / m
          let n₁ : ℕ := ((v 1).val + (w 1).val) / m
          let q₀ : ℤ := (n₀ : ℤ)
          let q₁ : ℤ := (n₁ : ℤ)
          refine ⟨-q₀, -q₁, ?_⟩
          have hmod0 : (((v 0 + w 0).val : ℕ) : ℂ) =
              ((v 0).val : ℂ) + ((w 0).val : ℂ) - (m : ℂ) * (q₀ : ℂ) := by
            rw [ZMod.val_add]
            have hcast :
                ((m * n₀ + ((v 0).val + (w 0).val) % m : ℕ) : ℂ) =
                (((v 0).val + (w 0).val : ℕ) : ℂ) :=
              congrArg Nat.cast (Nat.div_add_mod ((v 0).val + (w 0).val) m)
            have hq₀_c : (q₀ : ℂ) = (n₀ : ℂ) := Int.cast_natCast n₀
            rw [hq₀_c]
            push_cast at hcast
            linear_combination hcast
          have hmod1 : (((v 1 + w 1).val : ℕ) : ℂ) =
              ((v 1).val : ℂ) + ((w 1).val : ℂ) - (m : ℂ) * (q₁ : ℂ) := by
            rw [ZMod.val_add]
            have hcast :
                ((m * n₁ + ((v 1).val + (w 1).val) % m : ℕ) : ℂ) =
                (((v 1).val + (w 1).val : ℕ) : ℂ) :=
              congrArg Nat.cast (Nat.div_add_mod ((v 1).val + (w 1).val) m)
            have hq₁_c : (q₁ : ℂ) = (n₁ : ℂ) := Int.cast_natCast n₁
            rw [hq₁_c]
            push_cast at hcast
            linear_combination hcast
          dsimp [zOf]
          rw [hmod0, hmod1]
          push_cast
          field_simp [hm_ne]
          ring }
    refine ⟨AddEquiv.ofBijective ψ ⟨?_, ?_⟩⟩
    · intro v w hvw
      rw [← sub_eq_zero] at hvw ⊢
      rw [← map_sub] at hvw
      set u := v - w
      have hu_val : E_equiv.symm (Φ (zOf u)) = 0 := congrArg Subtype.val hvw
      have hu0 : Φ (zOf u) = 0 :=
        E_equiv.symm.injective (hu_val.trans (map_zero E_equiv.symm).symm)
      rw [hΦ_apply, ellipticParamPoint_eq_zero_iff] at hu0
      obtain ⟨m₁, m₂, hm_eq⟩ := hu0
      have hdiff :
          ((((u 0).val : ℝ) / (m : ℝ) - (m₁ : ℝ) : ℝ) : ℂ) * (ω₁ : ℂ) +
            ((((u 1).val : ℝ) / (m : ℝ) - (m₂ : ℝ) : ℝ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) = 0 := by
        dsimp [zOf] at hm_eq
        push_cast
        linear_combination hm_eq
      obtain ⟨hr₀, hr₁⟩ := (periodBasis_real_eq_zero_iff hω₁ τ _ _).mp hdiff
      have hval_zero : ∀ i : Fin 2, u i = 0 := by
        intro i
        fin_cases i
        · have hi : ((u 0).val : ℤ) = (m : ℤ) * m₁ := by
            have hr' : ((u 0).val : ℝ) = (m : ℝ) * (m₁ : ℝ) := by
              have h1 : ((u 0).val : ℝ) / (m : ℝ) = (m₁ : ℝ) := sub_eq_zero.mp hr₀
              rw [← h1, mul_div_cancel₀ _ hm_real_ne]
            exact_mod_cast hr'
          have hlt : ((u 0).val : ℤ) < (m : ℤ) := by exact_mod_cast (u 0).val_lt
          have hnn : (0 : ℤ) ≤ ((u 0).val : ℤ) := Nat.cast_nonneg _
          have hm₁_zero : m₁ = 0 := by
            by_contra hm₁_ne
            rcases lt_or_gt_of_ne hm₁_ne with hneg | hpos
            · have hle : (m : ℤ) * m₁ < 0 :=
                mul_neg_of_pos_of_neg (by exact_mod_cast hm) hneg
              omega
            · have hge : (m : ℤ) ≤ (m : ℤ) * m₁ :=
                le_mul_of_one_le_right (by omega) hpos
              omega
          rw [hm₁_zero, mul_zero] at hi
          exact (ZMod.val_eq_zero (u 0)).mp (by exact_mod_cast hi)
        · have hi : ((u 1).val : ℤ) = (m : ℤ) * m₂ := by
            have hr' : ((u 1).val : ℝ) = (m : ℝ) * (m₂ : ℝ) := by
              have h1 : ((u 1).val : ℝ) / (m : ℝ) = (m₂ : ℝ) := sub_eq_zero.mp hr₁
              rw [← h1, mul_div_cancel₀ _ hm_real_ne]
            exact_mod_cast hr'
          have hlt : ((u 1).val : ℤ) < (m : ℤ) := by exact_mod_cast (u 1).val_lt
          have hnn : (0 : ℤ) ≤ ((u 1).val : ℤ) := Nat.cast_nonneg _
          have hm₂_zero : m₂ = 0 := by
            by_contra hm₂_ne
            rcases lt_or_gt_of_ne hm₂_ne with hneg | hpos
            · have hle : (m : ℤ) * m₂ < 0 :=
                mul_neg_of_pos_of_neg (by exact_mod_cast hm) hneg
              omega
            · have hge : (m : ℤ) ≤ (m : ℤ) * m₂ :=
                le_mul_of_one_le_right (by omega) hpos
              omega
          rw [hm₂_zero, mul_zero] at hi
          exact (ZMod.val_eq_zero (u 1)).mp (by exact_mod_cast hi)
      ext i
      exact hval_zero i
    · rintro ⟨P, hP⟩
      have hP' : m • P = 0 := hP
      obtain ⟨z, hz⟩ := shortComplexParam_surjective hω₁ τ hA hB (E_equiv P)
      have hmz : Φ (m • z) = 0 := by
        rw [map_nsmul, hΦ_apply, hz, ← map_nsmul, hP', map_zero]
      rw [hΦ_apply, ellipticParamPoint_eq_zero_iff] at hmz
      obtain ⟨k₁, k₂, hk⟩ := hmz
      let v : Fin 2 → ZMod m := ![(k₁ : ZMod m), (k₂ : ZMod m)]
      have hdvd0 : (m : ℤ) ∣ k₁ - ((v 0).val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        push_cast
        rw [ZMod.natCast_zmod_val]
        rfl
      have hdvd1 : (m : ℤ) ∣ k₂ - ((v 1).val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        push_cast
        rw [ZMod.natCast_zmod_val]
        rfl
      obtain ⟨q₁, hq₁⟩ := hdvd0
      obtain ⟨q₂, hq₂⟩ := hdvd1
      refine ⟨v, Subtype.ext ?_⟩
      change E_equiv.symm (Φ (zOf v)) = P
      apply E_equiv.injective
      rw [E_equiv.apply_symm_apply, ← hz, ← hΦ_apply, ← sub_eq_zero, ← map_sub, hΦ_apply,
        ellipticParamPoint_eq_zero_iff]
      refine ⟨-q₁, -q₂, ?_⟩
      have hm_diff :
          (m : ℂ) * (zOf v - z) =
            (m : ℂ) * (((-q₁ : ℤ) : ℂ) * (ω₁ : ℂ) + ((-q₂ : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) := by
        have hk' : (m : ℂ) * z = (k₁ : ℂ) * (ω₁ : ℂ) + (k₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
          simpa [nsmul_eq_mul] using hk
        have hq₁' : ((v 0).val : ℂ) - (k₁ : ℂ) = (m : ℂ) * ((-q₁ : ℤ) : ℂ) := by
          have h2 : ((v 0).val : ℤ) - k₁ = (m : ℤ) * (-q₁) := by linear_combination -hq₁
          exact_mod_cast h2
        have hq₂' : ((v 1).val : ℂ) - (k₂ : ℂ) = (m : ℂ) * ((-q₂ : ℤ) : ℂ) := by
          have h2 : ((v 1).val : ℤ) - k₂ = (m : ℤ) * (-q₂) := by linear_combination -hq₂
          exact_mod_cast h2
        dsimp [zOf]
        have hmul_z :
            (m : ℂ) * (((v 0).val : ℂ) / (m : ℂ) * (ω₁ : ℂ) +
              ((v 1).val : ℂ) / (m : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) - z) =
            (((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) -
              (m : ℂ) * z := by
          field_simp [hm_ne]
        rw [hmul_z, hk']
        linear_combination (ω₁ : ℂ) * hq₁' + ((ω₁ : ℂ) * (τ : ℂ)) * hq₂'
      exact mul_left_cancel₀ hm_ne hm_diff

/-- Finiteness of every `[m]`-division fiber on
`((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point` (`m > 0`). -/
theorem finite_shortBaseChangeComplex_nsmul_fiber (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {m : ℕ} (hm : 0 < m)
    (Q_C : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point) :
    ({P : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point |
      m • P = Q_C}).Finite := by
  have _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hsurj, ⟨eTors⟩⟩ := shortBaseChangeComplex_nsmul_and_torsion A B hΔ hm
  obtain ⟨P₀, hP₀⟩ := hsurj Q_C
  dsimp only at hP₀
  let f :
      {P : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point |
        m • P = Q_C} →
      (Fin 2 → ZMod m) := fun P ↦
    eTors.symm ⟨P.1 - P₀, by
      show m • (P.1 - P₀) = 0
      have hP1 : m • P.1 = Q_C := P.2
      rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hP1, hP₀, sub_self]⟩
  have hf_inj : Function.Injective f := by
    intro P₁ P₂ h12
    have hsub : P₁.1 - P₀ = P₂.1 - P₀ := congrArg Subtype.val (eTors.symm.injective h12)
    exact Subtype.ext (sub_left_inj.mp hsub)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

/-- Abstract Steinitz shift-homomorphism generator over an opaque algebraic intermediate field
`K : IntermediateField ℚ ℂ` (`[Algebra.IsAlgebraic ℚ K]`): if `x ∉ K̄` (`¬ IsAlgebraic ℚ x`) and
`y ^ 2 = x ^ 3 + A x + B`, then there exists a field `E` over `ℚ` embedding into `ℂ` and containing
`K`, `x`, and `y` together with a family `ψ : ℕ → (E →ₐ[ℚ] ℂ)` fixing `K` pointwise and mapping
`x ↦ x + n`. -/
theorem exists_steinitz_shift_family (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K]
    (A B : ℤ) {x y : ℂ} (hx_not_alg : ¬ IsAlgebraic ℚ x)
    (hy_sq_eq : y ^ 2 = x ^ 3 + (A : ℂ) * x + (B : ℂ)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E)
      (ιE : E →ₐ[ℚ] ℂ) (jK : K →ₐ[ℚ] E) (xE yE : E)
      (ψ : ℕ → (E →ₐ[ℚ] ℂ)),
      ιE xE = x ∧ ιE yE = y ∧ ιE.comp jK = K.val ∧
      (∀ n : ℕ, ψ n xE = x + (n : ℂ)) ∧
      (∀ n : ℕ, (ψ n).comp jK = K.val) := by
  have htrans : ∀ n : ℕ, Transcendental K (x + (n : ℂ)) := by
    intro n
    rw [transcendental_iff]
    intro p hp0
    by_contra hp_ne
    have halg_n : IsAlgebraic K (x + (n : ℂ)) := ⟨p, hp_ne, hp0⟩
    let L : IntermediateField K ℂ := IntermediateField.adjoin K ({x + (n : ℂ)} : Set ℂ)
    have _ : FiniteDimensional K L :=
      IntermediateField.adjoin.finiteDimensional halg_n.isIntegral
    have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have _ : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
    have hxn_mem : x + (n : ℂ) ∈ L :=
      IntermediateField.subset_adjoin K ({x + (n : ℂ)} : Set ℂ) rfl
    have hx_mem : x ∈ L := by
      have hsub : (x + (n : ℂ)) - (n : ℂ) ∈ L := sub_mem hxn_mem (natCast_mem L n)
      simpa using hsub
    let L_to_C : L →ₐ[ℚ] ℂ := RingHom.toRatAlgHom (algebraMap L ℂ)
    have hx_alg_Q : IsAlgebraic ℚ (L_to_C ⟨x, hx_mem⟩) :=
      (isAlgebraic_algHom_iff L_to_C ⟨x, hx_mem⟩).mp (Algebra.IsAlgebraic.isAlgebraic _)
    exact hx_not_alg hx_alg_Q
  let K₁ := FractionRing (Polynomial K)
  have hinj : ∀ n : ℕ,
      Function.Injective (Polynomial.aeval (x + (n : ℂ)) : Polynomial K →ₐ[K] ℂ) := by
    intro n
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro p hp
    exact (transcendental_iff.mp (htrans n)) p (RingHom.mem_ker.mp hp)
  let φ : ℕ → (K₁ →ₐ[K] ℂ) := fun n ↦
    IsFractionRing.liftAlgHom (K := K₁) (g := Polynomial.aeval (x + (n : ℂ))) (hinj n)
  have hφX : ∀ n : ℕ, φ n (algebraMap (Polynomial K) K₁ Polynomial.X) = x + (n : ℂ) := by
    intro n
    simp [φ]
  obtain ⟨S₁, hS₁_mem, α, hα_X, hα_K⟩ :
      ∃ (S₁ : IntermediateField ℚ ℂ) (hS₁_mem : x ∈ S₁ ∧ K ≤ S₁)
        (α : ℕ → (S₁ →+* ℂ)),
        (∀ n : ℕ, α n ⟨x, hS₁_mem.1⟩ = x + (n : ℂ)) ∧
        (∀ (n : ℕ) (z : K), α n ⟨(z : ℂ), hS₁_mem.2 z.2⟩ = (z : ℂ)) := by
    let S₁ : IntermediateField ℚ ℂ := (φ 0).fieldRange.restrictScalars ℚ
    have hx_S₁ : x ∈ S₁ := ⟨algebraMap (Polynomial K) K₁ Polynomial.X, by simpa using hφX 0⟩
    have hK_S₁ : K ≤ S₁ := fun w hw ↦
      ⟨algebraMap K K₁ ⟨w, hw⟩, (φ 0).commutes ⟨w, hw⟩⟩
    let f0 : K₁ →+* S₁ := (φ 0).toRingHom.rangeRestrict
    have hf0_bij : Function.Bijective f0 :=
      ⟨fun a b hab ↦ (φ 0).injective (congrArg Subtype.val hab),
       fun u ↦ ⟨Classical.choose u.2, Subtype.ext (Classical.choose_spec u.2)⟩⟩
    let e0 : S₁ ≃+* K₁ := (RingEquiv.ofBijective f0 hf0_bij).symm
    have he0_apply : ∀ u : S₁, φ 0 (e0 u) = (u : ℂ) :=
      fun u ↦ congrArg Subtype.val ((RingEquiv.ofBijective f0 hf0_bij).apply_symm_apply u)
    refine ⟨S₁, ⟨hx_S₁, hK_S₁⟩, fun n ↦ (φ n).toRingHom.comp e0.toRingHom, ?_, ?_⟩
    · intro n
      have he0_x : e0 ⟨x, hx_S₁⟩ = algebraMap (Polynomial K) K₁ Polynomial.X := by
        apply (φ 0).injective
        change φ 0 (e0 ⟨x, hx_S₁⟩) = φ 0 (algebraMap (Polynomial K) K₁ Polynomial.X)
        rw [he0_apply, hφX 0, Nat.cast_zero, add_zero]
      change φ n (e0 ⟨x, hx_S₁⟩) = x + (n : ℂ)
      rw [he0_x, hφX n]
    · intro n z
      have he0_z : e0 ⟨(z : ℂ), hK_S₁ z.2⟩ = algebraMap K K₁ z := by
        apply (φ 0).injective
        change φ 0 (e0 ⟨(z : ℂ), hK_S₁ z.2⟩) = φ 0 (algebraMap K K₁ z)
        rw [he0_apply, (φ 0).commutes]
        rfl
      change φ n (e0 ⟨(z : ℂ), hK_S₁ z.2⟩) = (z : ℂ)
      rw [he0_z, (φ n).commutes]
      rfl
  have hy_sq_S₁ : y ^ 2 ∈ S₁ := by
    rw [hy_sq_eq]
    exact add_mem
      (add_mem (pow_mem hS₁_mem.1 3) (mul_mem (intCast_mem S₁ A) hS₁_mem.1))
      (intCast_mem S₁ B)
  let F₂ : IntermediateField S₁ ℂ := IntermediateField.adjoin S₁ ({y} : Set ℂ)
  have hy_int : IsIntegral S₁ y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨y ^ 2, hy_sq_S₁⟩, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · simp
  have _ : FiniteDimensional S₁ F₂ := IntermediateField.adjoin.finiteDimensional hy_int
  have _ : Algebra.IsAlgebraic S₁ F₂ := Algebra.IsAlgebraic.of_finite S₁ F₂
  let mkShiftHom : ℕ → (F₂ →ₐ[ℚ] ℂ) := fun n ↦
    let alg_n : Algebra S₁ ℂ := (α n).toAlgebra
    have _ : @Module.IsTorsionFree S₁ ℂ _ _ alg_n.toModule := by
      let _ : Algebra S₁ ℂ := alg_n
      infer_instance
    let _ : Algebra S₁ F₂ := inferInstance
    let ψ_n : @AlgHom S₁ F₂ ℂ _ _ _ _ alg_n :=
      @IsAlgClosed.lift ℂ _ _ S₁ _ _ F₂ _ _ _ alg_n _ _ _
    RingHom.toRatAlgHom ψ_n.toRingHom
  have hmkShift_S₁ : ∀ (n : ℕ) (u : S₁),
      mkShiftHom n (algebraMap S₁ F₂ u) = α n u := by
    intro n u
    let alg_n : Algebra S₁ ℂ := (α n).toAlgebra
    have _ : @Module.IsTorsionFree S₁ ℂ _ _ alg_n.toModule := by
      let _ : Algebra S₁ ℂ := alg_n
      infer_instance
    let _ : Algebra S₁ F₂ := inferInstance
    let ψ_n : @AlgHom S₁ F₂ ℂ _ _ _ _ alg_n :=
      @IsAlgClosed.lift ℂ _ _ S₁ _ _ F₂ _ _ _ alg_n _ _ _
    exact ψ_n.commutes u
  let x_F₂ : F₂ := algebraMap S₁ F₂ ⟨x, hS₁_mem.1⟩
  let y_F₂ : F₂ := ⟨y, IntermediateField.subset_adjoin S₁ ({y} : Set ℂ) rfl⟩
  let ι_F₂ : F₂ →ₐ[ℚ] ℂ := RingHom.toRatAlgHom (algebraMap F₂ ℂ)
  let j_K : K →ₐ[ℚ] F₂ :=
    RingHom.toRatAlgHom ((algebraMap S₁ F₂).comp (IntermediateField.inclusion hS₁_mem.2).toRingHom)
  refine ⟨F₂, inferInstance, inferInstance, ι_F₂, j_K, x_F₂, y_F₂, mkShiftHom, rfl, rfl, ?_, ?_, ?_⟩
  · ext z
    rfl
  · intro n
    dsimp [x_F₂]
    rw [hmkShift_S₁ n ⟨x, hS₁_mem.1⟩, hα_X n]
  · intro n
    ext z
    change mkShiftHom n (algebraMap S₁ F₂ ⟨(z : ℂ), hS₁_mem.2 z.2⟩) = (z : ℂ)
    rw [hmkShift_S₁ n ⟨(z : ℂ), hS₁_mem.2 z.2⟩, hα_K n z]

/-- Steinitz transcendence-shift lemma: every complex `[m]`-division preimage (`m > 0`) of an
algebraic point on `shortWeierstrassCurve (A : ℚ) (B : ℚ)` has coordinates algebraic over `ℚ`,
and therefore lifts to `EllipticAlgPoints (shortWeierstrassCurve (A : ℚ) (B : ℚ))`. -/
theorem exists_algPoint_lift_of_shortBaseChangeComplex_nsmul (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {m : ℕ} (hm : 0 < m)
    (Q : EllipticAlgPoints (shortWeierstrassCurve (A : ℚ) (B : ℚ)))
    (P_C : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange ℂ).Point)
    (hP_C : m • P_C =
      ellipticAlgPointsMap (shortWeierstrassCurve (A : ℚ) (B : ℚ)) algClosureRatToComplex Q) :
    ∃ P : EllipticAlgPoints (shortWeierstrassCurve (A : ℚ) (B : ℚ)),
      ellipticAlgPointsMap (shortWeierstrassCurve (A : ℚ) (B : ℚ)) algClosureRatToComplex P =
        P_C ∧ m • P = Q := by
  let E_Q := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  cases P_C with
  | zero =>
    refine ⟨0, map_zero _, ?_⟩
    apply ellipticAlgPointsMap_injective E_Q algClosureRatToComplex
    rw [map_nsmul, ← hP_C, map_zero]
    rfl
  | some x y hns =>
    have hy_sq_eq : y ^ 2 = x ^ 3 + (A : ℂ) * x + (B : ℂ) := by
      have heq := ((E_Q.toAffine.baseChange ℂ).equation_iff x y).mp hns.1
      simp only [Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
        Affine.baseChange_a₄, Affine.baseChange_a₆] at heq
      dsimp [E_Q, shortWeierstrassCurve] at heq
      simp only [map_zero, map_intCast] at heq
      linear_combination heq
    have hx_alg : IsAlgebraic ℚ x := by
      by_contra hx_not_alg
      let Kbar : IntermediateField ℚ ℂ := algClosureRatToComplex.fieldRange
      have _ : Algebra.IsAlgebraic ℚ Kbar := by
        refine ⟨fun z ↦ (isAlgebraic_algHom_iff Kbar.val z).mpr ?_⟩
        obtain ⟨a, ha⟩ := z.2
        change IsAlgebraic ℚ z.1
        rw [← ha]
        exact (Algebra.IsAlgebraic.isAlgebraic a).algHom algClosureRatToComplex
      obtain ⟨E, hFieldE, hAlgQE, ιE, jK, xE, yE, ψ, hιx, hιy, hι_jK, hψx, hψ_jK⟩ :=
        exists_steinitz_shift_family Kbar A B hx_not_alg hy_sq_eq
      let _ : Field E := hFieldE
      let _ : Algebra ℚ E := hAlgQE
      let j_bar : AlgebraicClosure ℚ →ₐ[ℚ] E := jK.comp algClosureRatToFieldRange
      have hι_comp_jbar : ιE.comp j_bar = algClosureRatToComplex := by
        ext a
        exact AlgHom.congr_fun hι_jK (algClosureRatToFieldRange a)
      have hψ_comp_jbar : ∀ n : ℕ, (ψ n).comp j_bar = algClosureRatToComplex := by
        intro n
        ext a
        exact AlgHom.congr_fun (hψ_jK n) (algClosureRatToFieldRange a)
      have hns_E : (E_Q.toAffine.baseChange E).Nonsingular xE yE := by
        refine (E_Q.toAffine.baseChange_nonsingular ιE.injective xE yE).mp ?_
        rw [hιx, hιy]
        exact hns
      let P_E : (E_Q.toAffine.baseChange E).Point := Point.some xE yE hns_E
      let Q_E : (E_Q.toAffine.baseChange E).Point := ellipticAlgPointsMap E_Q j_bar Q
      have hP_E_eq : m • P_E = Q_E := by
        apply Point.map_injective ιE
        have hmap_P : Point.map (W' := E_Q.toAffine) ιE P_E = Point.some x y hns := by
          dsimp [P_E]
          rw [Point.map_some, Point.some.injEq]
          exact ⟨hιx, hιy⟩
        have hmap_Q : Point.map (W' := E_Q.toAffine) ιE Q_E =
            ellipticAlgPointsMap E_Q algClosureRatToComplex Q := by
          dsimp [Q_E]
          rw [ellipticAlgPointsMap_comp, hι_comp_jbar]
        rw [map_nsmul, hmap_P, hmap_Q, hP_C]
      let S_fib : Set (E_Q.toAffine.baseChange ℂ).Point :=
        {P | m • P = ellipticAlgPointsMap E_Q algClosureRatToComplex Q}
      have hS_fin : S_fib.Finite :=
        finite_shortBaseChangeComplex_nsmul_fiber A B hΔ hm _
      let seq : ℕ → S_fib := fun n ↦
        ⟨Point.map (W' := E_Q.toAffine) (ψ n) P_E, by
          show m • Point.map (W' := E_Q.toAffine) (ψ n) P_E =
            ellipticAlgPointsMap E_Q algClosureRatToComplex Q
          rw [← map_nsmul, hP_E_eq]
          dsimp [Q_E]
          rw [ellipticAlgPointsMap_comp, hψ_comp_jbar n]⟩
      have hseq_inj : Function.Injective seq := by
        intro n₁ n₂ h12
        have hpt := congrArg Subtype.val h12
        dsimp [seq, P_E] at hpt
        rw [Point.map_some, Point.map_some, Point.some.injEq] at hpt
        have hx12 := hpt.1
        rw [hψx n₁, hψx n₂, add_right_inj] at hx12
        exact Nat.cast_injective hx12
      have _ : Finite S_fib := hS_fin.to_subtype
      have _ : Finite ℕ := Finite.of_injective seq hseq_inj
      exact not_finite ℕ
    have hy_alg : IsAlgebraic ℚ y := by
      let Fx : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({x} : Set ℂ)
      have _ : FiniteDimensional ℚ Fx :=
        IntermediateField.adjoin.finiteDimensional hx_alg.isIntegral
      have _ : Algebra.IsAlgebraic ℚ Fx := Algebra.IsAlgebraic.of_finite ℚ Fx
      have hx_Fx : x ∈ Fx := IntermediateField.subset_adjoin ℚ ({x} : Set ℂ) rfl
      have hysq_Fx : y ^ 2 ∈ Fx := by
        rw [hy_sq_eq]
        exact add_mem
          (add_mem (pow_mem hx_Fx 3) (mul_mem (intCast_mem Fx A) hx_Fx))
          (intCast_mem Fx B)
      let Fxy : IntermediateField Fx ℂ := IntermediateField.adjoin Fx ({y} : Set ℂ)
      have hy_int_Fx : IsIntegral Fx y := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨y ^ 2, hysq_Fx⟩, ?_, ?_⟩
        · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
        · simp
      have _ : FiniteDimensional Fx Fxy :=
        IntermediateField.adjoin.finiteDimensional hy_int_Fx
      have _ : Algebra.IsAlgebraic Fx Fxy := Algebra.IsAlgebraic.of_finite Fx Fxy
      have _ : Algebra.IsAlgebraic ℚ Fxy := Algebra.IsAlgebraic.trans ℚ Fx Fxy
      have hy_Fxy : y ∈ Fxy := IntermediateField.subset_adjoin Fx ({y} : Set ℂ) rfl
      let Fxy_to_C : Fxy →ₐ[ℚ] ℂ := RingHom.toRatAlgHom (algebraMap Fxy ℂ)
      exact (isAlgebraic_algHom_iff Fxy_to_C ⟨y, hy_Fxy⟩).mp (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨x_bar, hx_bar⟩ := (mem_range_algClosureRatToComplex_iff x).mpr hx_alg
    obtain ⟨y_bar, hy_bar⟩ := (mem_range_algClosureRatToComplex_iff y).mpr hy_alg
    have hns_bar : (E_Q.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x_bar y_bar := by
      refine (E_Q.toAffine.baseChange_nonsingular
        algClosureRatToComplex.injective x_bar y_bar).mp ?_
      rw [hx_bar, hy_bar]
      exact hns
    let P : EllipticAlgPoints E_Q := Point.some x_bar y_bar hns_bar
    have hmap_P :
        ellipticAlgPointsMap E_Q algClosureRatToComplex P = Point.some x y hns := by
      change Point.map (W' := E_Q.toAffine) algClosureRatToComplex (Point.some x_bar y_bar hns_bar) =
        Point.some x y hns
      rw [Point.map_some, Point.some.injEq]
      exact ⟨hx_bar, hy_bar⟩
    refine ⟨P, hmap_P, ?_⟩
    apply ellipticAlgPointsMap_injective E_Q algClosureRatToComplex
    rw [map_nsmul, hmap_P, hP_C]

/-- **Unconditional `[m]`-Divisibility of `W(ℚ̄)`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every `m > 0`,
multiplication by `m` on `EllipticAlgPoints W` is surjective. -/
theorem nsmul_surjective_ellipticAlgPoints (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun P : EllipticAlgPoints W ↦ m • P) := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  have hE_ell : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hunit : IsUnit E.Δ := (WeierstrassCurve.isElliptic_iff E).mp hE_ell
    have hne : E.Δ ≠ 0 := hunit.ne_zero
    rw [shortWeierstrassCurve_Δ] at hne
    have hne_Q : (4 : ℚ) * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, mul_zero])
    exact_mod_cast hne_Q
  let e_alg : EllipticAlgPoints E ≃+ EllipticAlgPoints W :=
    (hEq ▸ ellipticAlgPointsVariableChangeEquiv C W)
  intro Q
  obtain ⟨hsurj_C, _⟩ := shortBaseChangeComplex_nsmul_and_torsion A B hΔ hm
  obtain ⟨P_C, hP_C⟩ :=
    hsurj_C (ellipticAlgPointsMap E algClosureRatToComplex (e_alg.symm Q))
  obtain ⟨P_E, _, hP_E⟩ :=
    exists_algPoint_lift_of_shortBaseChangeComplex_nsmul A B hΔ hm (e_alg.symm Q) P_C hP_C
  refine ⟨e_alg P_E, ?_⟩
  dsimp only
  rw [← map_nsmul, hP_E, e_alg.apply_symm_apply]

/-- The discrete `m`-torsion subgroup `W[m](ℚ̄) ≤ EllipticAlgPoints W`. -/
abbrev ellipticTorsionAddSubgroup (W : WeierstrassCurve ℚ) (m : ℕ) :
    AddSubgroup (EllipticAlgPoints W) :=
  nsmulTorsionSubgroup (EllipticAlgPoints W) m

/-- **`m`-Torsion Structure `W[m](ℚ̄) ≃+ (Fin 2 → ZMod m)`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every `m > 0`, the
`m`-torsion subgroup `ellipticTorsionAddSubgroup W m` is additively isomorphic to `(ℤ / mℤ)²`. -/
theorem ellipticTorsionAlgEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    Nonempty ((Fin 2 → ZMod m) ≃+ ellipticTorsionAddSubgroup W m) := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  have hE_ell : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hunit : IsUnit E.Δ := (WeierstrassCurve.isElliptic_iff E).mp hE_ell
    have hne : E.Δ ≠ 0 := hunit.ne_zero
    rw [shortWeierstrassCurve_Δ] at hne
    have hne_Q : (4 : ℚ) * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, mul_zero])
    exact_mod_cast hne_Q
  let e_alg : EllipticAlgPoints E ≃+ EllipticAlgPoints W :=
    (hEq ▸ ellipticAlgPointsVariableChangeEquiv C W)
  obtain ⟨_, ⟨eTors_C⟩⟩ := shortBaseChangeComplex_nsmul_and_torsion A B hΔ hm
  let mapTors :
      ellipticTorsionAddSubgroup E m →+
      nsmulTorsionSubgroup ((E.toAffine.baseChange ℂ).Point) m :=
    { toFun := fun P ↦
        ⟨ellipticAlgPointsMap E algClosureRatToComplex P.1, by
          show m • ellipticAlgPointsMap E algClosureRatToComplex P.1 = 0
          have hP2 : m • P.1 = 0 := P.2
          rw [← map_nsmul, hP2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P₁ P₂ ↦ Subtype.ext (map_add _ P₁.1 P₂.1) }
  have hmapTors_bij : Function.Bijective mapTors := by
    refine ⟨?_, ?_⟩
    · intro P₁ P₂ h12
      exact Subtype.ext
        (ellipticAlgPointsMap_injective E algClosureRatToComplex (congrArg Subtype.val h12))
    · rintro ⟨P_C, hP_C⟩
      have hP_C0 : m • P_C = 0 := hP_C
      have hP_C' : m • P_C = ellipticAlgPointsMap E algClosureRatToComplex 0 := by
        rw [hP_C0, map_zero]
      obtain ⟨P_E, hmap_PE, hPE_tors⟩ :=
        exists_algPoint_lift_of_shortBaseChangeComplex_nsmul A B hΔ hm 0 P_C hP_C'
      exact ⟨⟨P_E, hPE_tors⟩, Subtype.ext hmap_PE⟩
  let eTors_E :
      ellipticTorsionAddSubgroup E m ≃+
      nsmulTorsionSubgroup ((E.toAffine.baseChange ℂ).Point) m :=
    AddEquiv.ofBijective mapTors hmapTors_bij
  let eTors_EW : ellipticTorsionAddSubgroup E m ≃+ ellipticTorsionAddSubgroup W m :=
    { toFun := fun P ↦
        ⟨e_alg P.1, by
          show m • e_alg P.1 = 0
          have hP2 : m • P.1 = 0 := P.2
          rw [← map_nsmul, hP2, map_zero]⟩
      invFun := fun P ↦
        ⟨e_alg.symm P.1, by
          show m • e_alg.symm P.1 = 0
          have hP2 : m • P.1 = 0 := P.2
          rw [← map_nsmul, hP2, map_zero]⟩
      left_inv := fun P ↦ Subtype.ext (e_alg.symm_apply_apply P.1)
      right_inv := fun P ↦ Subtype.ext (e_alg.apply_symm_apply P.1)
      map_add' := fun P₁ P₂ ↦ Subtype.ext (map_add e_alg P₁.1 P₂.1) }
  exact ⟨eTors_C.trans (eTors_E.symm.trans eTors_EW)⟩

/-- `Nat.card` of the algebraic `m`-torsion subgroup `W[m](ℚ̄)` equals `m ^ 2` for `m > 0`. -/
theorem card_ellipticTorsionAlgPoints (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    Nat.card (ellipticTorsionAddSubgroup W m) = m ^ 2 := by
  have _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨e⟩ := ellipticTorsionAlgEquiv W hm
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- Carrier type of `W[m](ℚ̄)` equipped with the discrete topology. -/
def EllipticTorsionAlgPoints (W : WeierstrassCurve ℚ) (m : ℕ) : Type :=
  ellipticTorsionAddSubgroup W m

instance instAddCommGroupEllipticTorsionAlgPoints (W : WeierstrassCurve ℚ) (m : ℕ) :
    AddCommGroup (EllipticTorsionAlgPoints W m) := by
  dsimp [EllipticTorsionAlgPoints]; infer_instance

instance instTopologicalSpaceEllipticTorsionAlgPoints (W : WeierstrassCurve ℚ) (m : ℕ) :
    TopologicalSpace (EllipticTorsionAlgPoints W m) := ⊥

instance instDiscreteTopologyEllipticTorsionAlgPoints (W : WeierstrassCurve ℚ) (m : ℕ) :
    DiscreteTopology (EllipticTorsionAlgPoints W m) := ⟨rfl⟩

instance instIsTopologicalAddGroupEllipticTorsionAlgPoints (W : WeierstrassCurve ℚ) (m : ℕ) :
    IsTopologicalAddGroup (EllipticTorsionAlgPoints W m) := by
  have : DiscreteTopology (EllipticTorsionAlgPoints W m × EllipticTorsionAlgPoints W m) :=
    inferInstance
  exact
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }

/-- Action of `σ : Field.absoluteGaloisGroup ℚ` on `EllipticTorsionAlgPoints W m`. -/
def ellipticTorsionGaloisCLM (W : WeierstrassCurve ℚ) (m : ℕ)
    (σ : Field.absoluteGaloisGroup ℚ) :
    EllipticTorsionAlgPoints W m →L[ℤ] EllipticTorsionAlgPoints W m where
  toLinearMap :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun P ↦
          ⟨ellipticContRep W σ P.1, by
            show m • ellipticContRep W σ P.1 = 0
            have hP2 : m • P.1 = 0 := P.2
            rw [← map_nsmul, hP2, map_zero]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
  cont := continuous_of_discreteTopology

/-- Continuous `ℤ`-representation of `Field.absoluteGaloisGroup ℚ` on `W[m](ℚ̄)`. -/
def ellipticTorsionContRep (W : WeierstrassCurve ℚ) (m : ℕ) :
    ContRepresentation ℤ (Field.absoluteGaloisGroup ℚ) (EllipticTorsionAlgPoints W m) where
  toMonoidHom :=
    { toFun := ellipticTorsionGaloisCLM W m
      map_one' := by
        ext P
        apply Subtype.ext
        change ellipticContRep W 1 P.1 = P.1
        rw [map_one]
        rfl
      map_mul' := fun σ τ ↦ by
        ext P
        apply Subtype.ext
        change ellipticContRep W (σ * τ) P.1 = ellipticContRep W σ (ellipticContRep W τ P.1)
        rw [map_mul]
        rfl }

/-- `TopRep ℤ (Field.absoluteGaloisGroup ℚ)` object for `W[m](ℚ̄)`. -/
abbrev ellipticTorsionTopRep (W : WeierstrassCurve ℚ) (m : ℕ) :
    TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  TopRep.of (ellipticTorsionContRep W m)

/-- `ellipticTorsionContRep W m` has open point stabilizers in `Field.absoluteGaloisGroup ℚ`. -/
theorem hasOpenStabilizers_ellipticTorsionContRep (W : WeierstrassCurve ℚ) (m : ℕ) :
    HasOpenStabilizers (ellipticTorsionContRep W m) := by
  intro P
  have hEq : (repStabilizerSubgroup (ellipticTorsionContRep W m) P :
      Set (Field.absoluteGaloisGroup ℚ)) =
      (repStabilizerSubgroup (ellipticContRep W) P.1 : Set (Field.absoluteGaloisGroup ℚ)) := by
    ext σ
    exact Subtype.ext_iff
  change IsOpen (repStabilizerSubgroup (ellipticTorsionContRep W m) P :
    Set (Field.absoluteGaloisGroup ℚ))
  rw [hEq]
  exact hasOpenStabilizers_ellipticContRep W P.1

/-- Continuous `G_ℚ`-equivariant inclusion `W[m](ℚ̄) → W(ℚ̄)`. -/
def torsionInclIntertwining (W : WeierstrassCurve ℚ) (m : ℕ) :
    ContIntertwiningMap (ellipticTorsionContRep W m) (ellipticContRep W) where
  toContinuousLinearMap :=
    { toLinearMap := (ellipticTorsionAddSubgroup W m).subtype.toIntLinearMap
      cont := continuous_of_discreteTopology }
  isIntertwining' _ := by
    ext _
    rfl

/-- Natural `TopRep` inclusion morphism `W[m](ℚ̄) ⟶ W(ℚ̄)`. -/
def torsionInclTopRep (W : WeierstrassCurve ℚ) (m : ℕ) :
    ellipticTorsionTopRep W m ⟶ ellipticTopRep W :=
  TopRep.ofHom (torsionInclIntertwining W m)

end GaloisFixedPointsAndAlgebraicDivision


/-! ## Section 4: Global and Local Kummer Exact Sequences and `m`-Selmer Descent -/

section KummerExactSequenceAndSelmerDescent

/-- The subgroup `m • G = {y : G | ∃ x : G, m • x = y}` of `m`-multiples in an `AddCommGroup G`. -/
def nsmulImageSubgroup (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := Set.range (fun x : G ↦ m • x)
  zero_mem' := ⟨0, smul_zero m⟩
  add_mem' := by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    refine ⟨x₁ + x₂, ?_⟩
    dsimp only
    rw [← natCast_zsmul, zsmul_add, natCast_zsmul, natCast_zsmul]
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨-x, ?_⟩
    dsimp only
    rw [← natCast_zsmul, zsmul_neg, natCast_zsmul]

/-- Continuity criterion into a discrete space via an injective map into another discrete space. -/
theorem continuous_into_discrete_of_injective_comp {X A B : Type*}
    [TopologicalSpace X] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    {j : A → B} (hj : Function.Injective j) {f : X → A}
    (hf : Continuous (j ∘ f)) : Continuous f := by
  rw [continuous_def]
  intro S _
  have hpre : f ⁻¹' S = (j ∘ f) ⁻¹' (j '' S) := by
    rw [Set.preimage_comp, Set.preimage_image_eq S hj]
  rw [hpre]
  exact hf.isOpen_preimage _ (isOpen_discrete _)

/-- Given a short exact inclusion `ι_rep : V_m ↪ V` identifying `V_m` with `V[m]` and an element
`y : V` such that `m • (ρ g y - y) = 0` for all `g : G`, constructs the associated continuous
`1`-cocycle `g ↦ ι_rep⁻¹(ρ g y - y)` in `ContinuousOneCocycle ρ_m`. -/
def abstractKummerCocycleOfDiv.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (y : V) (hy : ∀ g : G, m • (ρ g y - y) = 0) :
    ContinuousOneCocycle ρ_m := by
  let fn : G → V_m := fun g ↦ Classical.choose ((hι_range (ρ g y - y)).mpr (hy g))
  have hfn : ∀ g : G, ι_rep.hom (fn g) = ρ g y - y :=
    fun g ↦ Classical.choose_spec ((hι_range (ρ g y - y)).mpr (hy g))
  have hcont_comp : Continuous ((ι_rep.hom : V_m → V) ∘ fn) := by
    have hEq : ((ι_rep.hom : V_m → V) ∘ fn) = fun g : G ↦ ρ g y - y := by
      ext g; exact hfn g
    rw [hEq]
    exact (continuous_orbit_of_hasOpenStabilizers hρ y).sub continuous_const
  have hcont : Continuous fn := continuous_into_discrete_of_injective_comp hι_inj hcont_comp
  refine ⟨⟨fn, hcont⟩, ?_⟩
  intro g₁ g₂
  apply hι_inj
  change ι_rep.hom (fn (g₁ * g₂)) = ι_rep.hom (fn g₁ + ρ_m g₁ (fn g₂))
  have hcomm : ι_rep.hom (ρ_m g₁ (fn g₂)) = ρ g₁ (ι_rep.hom (fn g₂)) :=
    congrArg (fun L : V_m →L[ℤ] V ↦ L (fn g₂)) (ι_rep.hom.isIntertwining' g₁)
  rw [map_add, hcomm, hfn (g₁ * g₂), hfn g₁, hfn g₂]
  have hmul : ρ (g₁ * g₂) y = ρ g₁ (ρ g₂ y) := by
    rw [map_mul]; rfl
  rw [hmul, map_sub]
  abel

theorem abstractKummerCocycleOfDiv_spec.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (y : V) (hy : ∀ g : G, m • (ρ g y - y) = 0) (g : G) :
    ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y hy).1 g) = ρ g y - y :=
  Classical.choose_spec ((hι_range (ρ g y - y)).mpr (hy g))

/-- For any `x ∈ ρ.invariants` and any `y : V` with `m • y = x.1`, every `g : G` satisfies
`m • (ρ g y - y) = 0`. -/
theorem nsmul_orbit_sub_eq_zero_of_invariant.{u} {G V : Type u}
    [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} {m : ℕ}
    (x : ρ.invariants) {y : V} (hy : m • y = x.1) (g : G) :
    m • (ρ g y - y) = 0 := by
  have hgy : m • (ρ g y) = ρ g (m • y) := (map_nsmul (ρ g) m y).symm
  rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hgy, hy, x.2 g, sub_self]

/-- Two `[m]`-preimages `y₁, y₂` of the same `x ∈ ρ.invariants` yield cohomologous `1`-cocycles in
`ContinuousOneCocycle ρ_m ⧸ OneCoboundarySubgroup hρ_m`. -/
theorem abstractKummerCocycleOfDiv_eq_mod_coboundary.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (x : ρ.invariants) {y₁ y₂ : V} (hy₁ : m • y₁ = x.1) (hy₂ : m • y₂ = x.1) :
    (QuotientAddGroup.mk
        (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₁
          (nsmul_orbit_sub_eq_zero_of_invariant x hy₁)) :
        ContinuousOneCocycle ρ_m ⧸ OneCoboundarySubgroup hρ_m) =
      QuotientAddGroup.mk
        (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₂
          (nsmul_orbit_sub_eq_zero_of_invariant x hy₂)) := by
  rw [QuotientAddGroup.eq]
  have hdiff0 : m • (y₂ - y₁) = 0 := by
    rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hy₂, hy₁, sub_self]
  obtain ⟨t, ht⟩ := (hι_range (y₂ - y₁)).mpr hdiff0
  refine ⟨t, ?_⟩
  apply Subtype.ext; ext g
  apply hι_inj
  have hcomm : ι_rep.hom (ρ_m g t) = ρ g (ι_rep.hom t) :=
    congrArg (fun L : V_m →L[ℤ] V ↦ L t) (ι_rep.hom.isIntertwining' g)
  change ι_rep.hom (ρ_m g t - t) =
    ι_rep.hom (-((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₁ _).1 g) +
      (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₂ _).1 g)
  rw [map_sub, hcomm, ht, map_add, map_neg,
    abstractKummerCocycleOfDiv_spec, abstractKummerCocycleOfDiv_spec, map_sub]
  abel

/-- **Abstract Kummer Connecting Homomorphism**
`δ_m : V^G →+ H¹_cont(G, V[m])` associated to a `[m]`-divisible discrete `G`-representation `V`. -/
def abstractKummerHom.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v) :
    ρ.invariants →+ continuousCohomology 1 (TopRep.of ρ_m) :=
  (continuousCohomologyOneEquiv hρ_m).symm.toAddMonoidHom.comp
    { toFun := fun x ↦
        QuotientAddGroup.mk
          (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range
            (Classical.choose (hdiv x.1))
            (nsmul_orbit_sub_eq_zero_of_invariant x (Classical.choose_spec (hdiv x.1))))
      map_zero' := by
        have h0 : m • (0 : V) = ((0 : ρ.invariants) : V) := smul_zero m
        rw [abstractKummerCocycleOfDiv_eq_mod_coboundary hρ hρ_m ι_rep hι_inj hι_range 0
          (Classical.choose_spec (hdiv (0 : ρ.invariants).1)) h0]
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨0, ?_⟩
        apply Subtype.ext; ext g
        apply hι_inj
        change ι_rep.hom (ρ_m g 0 - 0) =
          ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range 0 _).1 g)
        rw [abstractKummerCocycleOfDiv_spec, map_zero, map_zero, sub_self, sub_self, map_zero]
      map_add' := fun x₁ x₂ ↦ by
        let y₁ := Classical.choose (hdiv x₁.1)
        have hy₁ : m • y₁ = x₁.1 := Classical.choose_spec (hdiv x₁.1)
        let y₂ := Classical.choose (hdiv x₂.1)
        have hy₂ : m • y₂ = x₂.1 := Classical.choose_spec (hdiv x₂.1)
        have hy12 : m • (y₁ + y₂) = (x₁ + x₂).1 := by
          change m • (y₁ + y₂) = x₁.1 + x₂.1
          rw [← natCast_zsmul, zsmul_add, natCast_zsmul, natCast_zsmul, hy₁, hy₂]
        rw [abstractKummerCocycleOfDiv_eq_mod_coboundary hρ hρ_m ι_rep hι_inj hι_range (x₁ + x₂)
          (Classical.choose_spec (hdiv (x₁ + x₂).1)) hy12]
        rw [← QuotientAddGroup.mk_add]
        congr 1
        apply Subtype.ext; ext g
        apply hι_inj
        change ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range (y₁ + y₂) _).1 g) =
          ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₁ _).1 g +
            (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₂ _).1 g)
        rw [map_add, abstractKummerCocycleOfDiv_spec, abstractKummerCocycleOfDiv_spec,
          abstractKummerCocycleOfDiv_spec, map_add]
        abel }

theorem abstractKummerHom_apply_of_nsmul.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (x : ρ.invariants) {y : V} (hy : m • y = x.1) :
    continuousCohomologyOneEquiv hρ_m
        (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x) =
      QuotientAddGroup.mk
        (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y
          (nsmul_orbit_sub_eq_zero_of_invariant x hy)) := by
  dsimp [abstractKummerHom]
  rw [AddEquiv.apply_symm_apply]
  exact abstractKummerCocycleOfDiv_eq_mod_coboundary hρ hρ_m ι_rep hι_inj hι_range x
    (Classical.choose_spec (hdiv x.1)) hy

/-- **Kummer Exactness I**: `ker(δ_m) = m • V^G`. -/
theorem abstractKummerHom_eq_zero_iff.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (x : ρ.invariants) :
    abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x = 0 ↔
      x ∈ nsmulImageSubgroup ρ.invariants m := by
  constructor
  · intro hx0
    let y := Classical.choose (hdiv x.1)
    have hy : m • y = x.1 := Classical.choose_spec (hdiv x.1)
    have hq0 :
        QuotientAddGroup.mk
          (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y
            (nsmul_orbit_sub_eq_zero_of_invariant x hy)) =
          (0 : ContinuousOneCocycle ρ_m ⧸ OneCoboundarySubgroup hρ_m) := by
      rw [← abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv x hy, hx0,
        map_zero]
    rw [QuotientAddGroup.eq_zero_iff] at hq0
    obtain ⟨t, ht⟩ := hq0
    have ht_tors : m • (ι_rep.hom t) = 0 := (hι_range (ι_rep.hom t)).mp ⟨t, rfl⟩
    have hz_inv : y - ι_rep.hom t ∈ ρ.invariants := by
      intro g
      have hg := congrArg (fun c : ContinuousOneCocycle ρ_m ↦ ι_rep.hom (c.1 g)) ht
      dsimp [principalOneCocycleHom] at hg
      have hcomm : ι_rep.hom (ρ_m g t) = ρ g (ι_rep.hom t) :=
        congrArg (fun L : V_m →L[ℤ] V ↦ L t) (ι_rep.hom.isIntertwining' g)
      rw [map_sub, hcomm, abstractKummerCocycleOfDiv_spec] at hg
      change ρ g (y - ι_rep.hom t) = y - ι_rep.hom t
      rw [map_sub]
      have hsub0 : (ρ g y - ρ g (ι_rep.hom t)) - (y - ι_rep.hom t) =
          (ρ g y - y) - (ρ g (ι_rep.hom t) - ι_rep.hom t) := by abel
      exact sub_eq_zero.mp (by rw [hsub0, ← hg, sub_self])
    refine ⟨⟨y - ι_rep.hom t, hz_inv⟩, Subtype.ext ?_⟩
    change m • (y - ι_rep.hom t) = x.1
    rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hy, ht_tors, sub_zero]
  · rintro ⟨z, rfl⟩
    have hz : m • z.1 = ((m • z : ρ.invariants) : V) := rfl
    apply (continuousCohomologyOneEquiv hρ_m).injective
    rw [map_zero, abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv (m • z) hz,
      QuotientAddGroup.eq_zero_iff]
    refine ⟨0, ?_⟩
    apply Subtype.ext; ext g
    apply hι_inj
    change ι_rep.hom (ρ_m g 0 - 0) =
      ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range z.1 _).1 g)
    rw [abstractKummerCocycleOfDiv_spec, z.2 g, sub_self, map_zero, sub_self, map_zero]

/-- **Kummer Exactness II**: `range(δ_m) = ker(H¹(G, V[m]) → H¹(G, V))`. -/
theorem mem_range_abstractKummerHom_iff.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (s : continuousCohomology 1 (TopRep.of ρ_m)) :
    let idG := ContinuousMonoidHom.id G
    let ι_res : TopRep.res idG.toMonoidHom (TopRep.of ρ_m) ⟶ TopRep.of ρ := ι_rep
    s ∈ Set.range (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv) ↔
      (ContinuousCohomology.map idG ι_res 1).hom s = 0 := by
  intro idG ι_res
  constructor
  · rintro ⟨x, rfl⟩
    let y := Classical.choose (hdiv x.1)
    have hy : m • y = x.1 := Classical.choose_spec (hdiv x.1)
    apply (continuousCohomologyOneEquiv hρ).injective
    rw [map_zero]
    have hnat := continuousCohomologyOneEquiv_map hρ_m hρ idG ι_res
      (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x)
    change continuousCohomologyOneEquiv hρ
      ((ContinuousCohomology.map idG ι_res 1).hom _) = 0
    rw [hnat, abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv x hy]
    change QuotientAddGroup.mk
        (mapContinuousOneCocycleHom idG ι_res
          (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y _)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨y, ?_⟩
    apply Subtype.ext; ext g
    change ρ g y - y = ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y _).1 g)
    exact (abstractKummerCocycleOfDiv_spec hρ ι_rep hι_inj hι_range y _ g).symm
  · intro hs0
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (continuousCohomologyOneEquiv hρ_m s)
    have hnat := continuousCohomologyOneEquiv_map hρ_m hρ idG ι_res s
    have h0 : mapOneCocycleQuotientHom hρ_m hρ idG ι_res
        (continuousCohomologyOneEquiv hρ_m s) = 0 := by
      rw [← hnat, hs0, map_zero]
    rw [← hc] at h0
    change QuotientAddGroup.mk (mapContinuousOneCocycleHom idG ι_res c) = 0 at h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨y, hy⟩ := h0
    have hcy : ∀ g : G, ι_rep.hom (c.1 g) = ρ g y - y := by
      intro g
      have hg := congrArg (fun u : ContinuousOneCocycle ρ ↦ u.1 g) hy
      exact hg.symm
    have hmy_inv : m • y ∈ ρ.invariants := by
      intro g
      have hct : m • ι_rep.hom (c.1 g) = 0 :=
        (hι_range (ι_rep.hom (c.1 g))).mp ⟨c.1 g, rfl⟩
      rw [hcy g, ← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul,
        ← map_nsmul (ρ g) m y] at hct
      exact sub_eq_zero.mp hct
    let x : ρ.invariants := ⟨m • y, hmy_inv⟩
    refine ⟨x, ?_⟩
    apply (continuousCohomologyOneEquiv hρ_m).injective
    rw [abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv x
      (show m • y = x.1 from rfl), ← hc]
    congr 1
    apply Subtype.ext; ext g
    apply hι_inj
    rw [abstractKummerCocycleOfDiv_spec, hcy g]

/-- **Kummer Exactness III**: `range(H¹(G, V[m]) → H¹(G, V)) = H¹(G, V)[m]`. -/
theorem mem_range_torsionInclCohomology_iff.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (u : continuousCohomology 1 (TopRep.of ρ)) :
    let idG := ContinuousMonoidHom.id G
    let ι_res : TopRep.res idG.toMonoidHom (TopRep.of ρ_m) ⟶ TopRep.of ρ := ι_rep
    u ∈ Set.range (ContinuousCohomology.map idG ι_res 1).hom ↔
      m • u = 0 := by
  intro idG ι_res
  constructor
  · rintro ⟨s, rfl⟩
    have hms0 : m • s = 0 := by
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (continuousCohomologyOneEquiv hρ_m s)
      apply (continuousCohomologyOneEquiv hρ_m).injective
      rw [map_nsmul, map_zero, ← hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      refine ⟨0, ?_⟩
      apply Subtype.ext; ext g
      apply hι_inj
      change ι_rep.hom (ρ_m g 0 - 0) = ι_rep.hom (m • (c.1 g))
      rw [map_zero, sub_self, map_zero, map_nsmul]
      exact ((hι_range (ι_rep.hom (c.1 g))).mp ⟨c.1 g, rfl⟩).symm
    change m • ((ContinuousCohomology.map idG ι_res 1).hom.toAddMonoidHom s) = 0
    rw [← map_nsmul, hms0, map_zero]
  · intro hmu0
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (continuousCohomologyOneEquiv hρ u)
    have hmc0 : QuotientAddGroup.mk (m • c) =
        (0 : ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ) := by
      rw [QuotientAddGroup.mk_nsmul, hc, ← map_nsmul, hmu0, map_zero]
    rw [QuotientAddGroup.eq_zero_iff] at hmc0
    obtain ⟨v₀, hv₀⟩ := hmc0
    obtain ⟨y, hy⟩ := hdiv v₀
    dsimp only at hy
    have hc'_tors : ∀ g : G, m • (c.1 g - (ρ g y - y)) = 0 := by
      intro g
      have hg := congrArg (fun w : ContinuousOneCocycle ρ ↦ w.1 g) hv₀
      change ρ g v₀ - v₀ = m • c.1 g at hg
      have hgy : m • (ρ g y - y) = ρ g v₀ - v₀ := by
        rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul,
          ← map_nsmul (ρ g) m y, hy]
      rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hgy, hg, sub_self]
    let fn : G → V_m := fun g ↦ Classical.choose ((hι_range (c.1 g - (ρ g y - y))).mpr (hc'_tors g))
    have hfn : ∀ g : G, ι_rep.hom (fn g) = c.1 g - (ρ g y - y) :=
      fun g ↦ Classical.choose_spec ((hι_range (c.1 g - (ρ g y - y))).mpr (hc'_tors g))
    have hcont : Continuous fn := by
      refine continuous_into_discrete_of_injective_comp hι_inj ?_
      have hEq : ((ι_rep.hom : V_m → V) ∘ fn) = fun g : G ↦ c.1 g - (ρ g y - y) := by
        ext g; exact hfn g
      rw [hEq]
      exact c.1.continuous.sub ((continuous_orbit_of_hasOpenStabilizers hρ y).sub continuous_const)
    let c_m : ContinuousOneCocycle ρ_m :=
      ⟨⟨fn, hcont⟩, by
        intro g₁ g₂
        apply hι_inj
        have hcomm : ι_rep.hom (ρ_m g₁ (fn g₂)) = ρ g₁ (ι_rep.hom (fn g₂)) :=
          congrArg (fun L : V_m →L[ℤ] V ↦ L (fn g₂)) (ι_rep.hom.isIntertwining' g₁)
        change ι_rep.hom (fn (g₁ * g₂)) = ι_rep.hom (fn g₁ + ρ_m g₁ (fn g₂))
        rw [map_add, hcomm, hfn (g₁ * g₂), hfn g₁, hfn g₂, c.2 g₁ g₂]
        have hmul : ρ (g₁ * g₂) y = ρ g₁ (ρ g₂ y) := by rw [map_mul]; rfl
        rw [hmul, map_sub, map_sub]
        abel⟩
    let s : continuousCohomology 1 (TopRep.of ρ_m) :=
      (continuousCohomologyOneEquiv hρ_m).symm (QuotientAddGroup.mk c_m)
    refine ⟨s, ?_⟩
    apply (continuousCohomologyOneEquiv hρ).injective
    have hnat := continuousCohomologyOneEquiv_map hρ_m hρ idG ι_res s
    change continuousCohomologyOneEquiv hρ ((ContinuousCohomology.map idG ι_res 1).hom s) =
      continuousCohomologyOneEquiv hρ u
    rw [hnat, ← hc]
    dsimp [s]
    rw [AddEquiv.apply_symm_apply]
    change QuotientAddGroup.mk (mapContinuousOneCocycleHom idG ι_res c_m) = QuotientAddGroup.mk c
    rw [QuotientAddGroup.eq]
    refine ⟨y, ?_⟩
    apply Subtype.ext; ext g
    change ρ g y - y = -(ι_rep.hom (fn g)) + c.1 g
    rw [hfn g]
    abel

/-- **Naturality of `abstractKummerHom` Under Group Restriction `φ : H →ₜ* G`**. -/
theorem abstractKummerHom_res.{u} {G H V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (φ : H →ₜ* G) (x : ρ.invariants) :
    let ρ_H := (TopRep.res φ.toMonoidHom (TopRep.of ρ)).ρ
    let ρ_mH := (TopRep.res φ.toMonoidHom (TopRep.of ρ_m)).ρ
    let ι_H : TopRep.of ρ_mH ⟶ TopRep.of ρ_H :=
      (TopRep.resFunctor φ.toMonoidHom).map ι_rep
    let x_H : ρ_H.invariants := ⟨x.1, fun h ↦ x.2 (φ h)⟩
    (ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom (TopRep.of ρ_m))) 1).hom
        (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x) =
      abstractKummerHom (hasOpenStabilizers_of_res hρ φ) (hasOpenStabilizers_of_res hρ_m φ)
        ι_H hι_inj hι_range hdiv x_H := by
  intro ρ_H ρ_mH ι_H x_H
  let hρ_H := hasOpenStabilizers_of_res hρ φ
  let hρ_mH := hasOpenStabilizers_of_res hρ_m φ
  let y := Classical.choose (hdiv x.1)
  have hy : m • y = x.1 := Classical.choose_spec (hdiv x.1)
  have hy_H : m • y = x_H.1 := hy
  apply (continuousCohomologyOneEquiv hρ_mH).injective
  have hnat := continuousCohomologyOneEquiv_map hρ_m hρ_mH φ
    (𝟙 (TopRep.res φ.toMonoidHom (TopRep.of ρ_m)))
    (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x)
  change continuousCohomologyOneEquiv hρ_mH
      ((ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom (TopRep.of ρ_m))) 1).hom _) = _
  rw [hnat, abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv x hy,
    abstractKummerHom_apply_of_nsmul hρ_H hρ_mH ι_H hι_inj hι_range hdiv x_H hy_H]
  refine congrArg QuotientAddGroup.mk ?_
  apply Subtype.ext; ext h
  apply hι_inj
  have hlhs :
      ι_rep.hom
        ((mapContinuousOneCocycleHom φ (𝟙 (TopRep.res φ.toMonoidHom (TopRep.of ρ_m)))
          (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y
            (nsmul_orbit_sub_eq_zero_of_invariant x hy))).1 h) =
      ρ (φ h) y - y :=
    abstractKummerCocycleOfDiv_spec hρ ι_rep hι_inj hι_range y
      (nsmul_orbit_sub_eq_zero_of_invariant x hy) (φ h)
  have hrhs :
      ι_rep.hom
        ((abstractKummerCocycleOfDiv hρ_H ι_H hι_inj hι_range y
          (nsmul_orbit_sub_eq_zero_of_invariant x_H hy_H)).1 h) =
      ρ (φ h) y - y :=
    abstractKummerCocycleOfDiv_spec hρ_H ι_H hι_inj hι_range y
      (nsmul_orbit_sub_eq_zero_of_invariant x_H hy_H) h
  exact hlhs.trans hrhs.symm

/-- Global torsion-inclusion characterization for `torsionInclTopRep W m`. -/
theorem torsionInclTopRep_inj (W : WeierstrassCurve ℚ) (m : ℕ) :
    Function.Injective (torsionInclTopRep W m).hom :=
  fun _ _ h ↦ Subtype.ext h

theorem torsionInclTopRep_range_iff (W : WeierstrassCurve ℚ) (m : ℕ) (v : EllipticAlgPoints W) :
    (∃ t : EllipticTorsionAlgPoints W m, (torsionInclTopRep W m).hom t = v) ↔ m • v = 0 :=
  ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

/-- Global Kummer connecting homomorphism `W(ℚ) →+ H¹_cont(G_ℚ, W[m](ℚ̄))` for `m > 0`. -/
def globalKummerHom (W : WeierstrassCurve ℚ) [W.IsElliptic] {m : ℕ} (hm : 0 < m) :
    W.toAffine.Point →+ continuousCohomology 1 (ellipticTorsionTopRep W m) :=
  (abstractKummerHom
    (hasOpenStabilizers_ellipticContRep W)
    (hasOpenStabilizers_ellipticTorsionContRep W m)
    (torsionInclTopRep W m)
    (torsionInclTopRep_inj W m)
    (torsionInclTopRep_range_iff W m)
    (nsmul_surjective_ellipticAlgPoints W hm)).comp
    (ellipticAlgInvariantsEquiv W).toAddMonoidHom

/-- Induced cohomology map `H¹_cont(G_ℚ, W[m](ℚ̄)) →+ H¹_cont(G_ℚ, W(ℚ̄))`. -/
def globalTorsionInclCohomologyHom (W : WeierstrassCurve ℚ) (m : ℕ) :
    continuousCohomology 1 (ellipticTorsionTopRep W m) →+
      continuousCohomology 1 (ellipticTopRep W) :=
  let idQ := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let ι_res : TopRep.res idQ.toMonoidHom (ellipticTorsionTopRep W m) ⟶ ellipticTopRep W :=
    torsionInclTopRep W m
  (ContinuousCohomology.map idQ ι_res 1).hom.toAddMonoidHom

/-- Local restriction map `H¹_cont(G_ℚ, W[m](ℚ̄)) →+ H¹_cont(G_{ℚ_v}, W[m](ℚ̄))` at `v : RatPlace`. -/
def resTorsionCohomologyHom (W : WeierstrassCurve ℚ) (m : ℕ) (v : RatPlace) :
    continuousCohomology 1 (ellipticTorsionTopRep W m) →+
      continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
          (ellipticTorsionTopRep W m)) :=
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))
  (ContinuousCohomology.map φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m))) 1).hom.toAddMonoidHom

/-- Local restriction map `H¹_cont(G_ℚ, W(ℚ̄)) →+ H¹_cont(G_{ℚ_v}, W(ℚ̄))` at `v : RatPlace`. -/
def resEllipticCohomologyHom (W : WeierstrassCurve ℚ) (v : RatPlace) :
    continuousCohomology 1 (ellipticTopRep W) →+
      continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
          (ellipticTopRep W)) :=
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))
  (ContinuousCohomology.map φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTopRep W))) 1).hom.toAddMonoidHom

/-- Local torsion-inclusion cohomology map `H¹_cont(G_{ℚ_v}, W[m](ℚ̄)) →+ H¹_cont(G_{ℚ_v}, W(ℚ̄))`. -/
def localTorsionInclCohomologyHom (W : WeierstrassCurve ℚ) (m : ℕ) (v : RatPlace) :
    continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTorsionTopRep W m)) →+
    continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTopRep W)) :=
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))
  let idV := ContinuousMonoidHom.id (Field.absoluteGaloisGroup (ratCompletion v))
  let ι_loc :
      TopRep.res idV.toMonoidHom
        (TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m)) ⟶
      TopRep.res φ_v.toMonoidHom (ellipticTopRep W) :=
    (TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m)
  (ContinuousCohomology.map idV ι_loc 1).hom.toAddMonoidHom

/-- Local Kummer connecting homomorphism
`W(ℚ̄)^{G_{ℚ_v}} →+ H¹_cont(G_{ℚ_v}, W[m](ℚ̄))` at `v : RatPlace`. -/
def localKummerHom (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace)
    {m : ℕ} (hm : 0 < m) :
    (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
      (ellipticTopRep W)).ρ.invariants →+
    continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTorsionTopRep W m)) :=
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))
  abstractKummerHom
    (hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticContRep W) φ_v)
    (hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W m) φ_v)
    ((TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m))
    (torsionInclTopRep_inj W m)
    (torsionInclTopRep_range_iff W m)
    (nsmul_surjective_ellipticAlgPoints W hm)

/-- Global Kummer kernel identity: `globalKummerHom W hm P = 0 ↔ P ∈ m • W(ℚ)`. -/
theorem globalKummerHom_eq_zero_iff (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) (P : W.toAffine.Point) :
    globalKummerHom W hm P = 0 ↔ P ∈ nsmulImageSubgroup W.toAffine.Point m := by
  dsimp [globalKummerHom]
  rw [abstractKummerHom_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    dsimp only at hz
    refine ⟨(ellipticAlgInvariantsEquiv W).symm z, ?_⟩
    dsimp only
    apply (ellipticAlgInvariantsEquiv W).injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, hz]
  · rintro ⟨Q, rfl⟩
    refine ⟨ellipticAlgInvariantsEquiv W Q, ?_⟩
    dsimp only
    exact (map_nsmul (ellipticAlgInvariantsEquiv W) m Q).symm

/-- Global Kummer image identity:
`s ∈ Set.range (globalKummerHom W hm) ↔ globalTorsionInclCohomologyHom W m s = 0`. -/
theorem mem_range_globalKummerHom_iff (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) (s : continuousCohomology 1 (ellipticTorsionTopRep W m)) :
    s ∈ Set.range (globalKummerHom W hm) ↔ globalTorsionInclCohomologyHom W m s = 0 := by
  have hrange :
      Set.range (globalKummerHom W hm) =
        Set.range (abstractKummerHom
          (hasOpenStabilizers_ellipticContRep W)
          (hasOpenStabilizers_ellipticTorsionContRep W m)
          (torsionInclTopRep W m)
          (torsionInclTopRep_inj W m)
          (torsionInclTopRep_range_iff W m)
          (nsmul_surjective_ellipticAlgPoints W hm)) := by
    ext t
    simp only [globalKummerHom, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
      Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨P, hP⟩ ↦ ⟨ellipticAlgInvariantsEquiv W P, hP⟩,
      fun ⟨x, hx⟩ ↦ ⟨(ellipticAlgInvariantsEquiv W).symm x, by simpa using hx⟩⟩
  rw [hrange]
  exact mem_range_abstractKummerHom_iff _ _ _ _ _ _ s

/-- Global Kummer torsion-image identity:
`u ∈ Set.range (globalTorsionInclCohomologyHom W m) ↔ m • u = 0`. -/
theorem mem_range_globalTorsionInclCohomologyHom_iff (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) (u : continuousCohomology 1 (ellipticTopRep W)) :
    u ∈ Set.range (globalTorsionInclCohomologyHom W m) ↔ m • u = 0 :=
  mem_range_torsionInclCohomology_iff
    (hasOpenStabilizers_ellipticContRep W)
    (hasOpenStabilizers_ellipticTorsionContRep W m)
    (torsionInclTopRep W m)
    (torsionInclTopRep_inj W m)
    (torsionInclTopRep_range_iff W m)
    (nsmul_surjective_ellipticAlgPoints W hm) u

/-- Local Kummer image identity at `v : RatPlace`:
`s_v ∈ Set.range (localKummerHom W v hm) ↔ localTorsionInclCohomologyHom W m v s_v = 0`. -/
theorem mem_range_localKummerHom_iff (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : RatPlace) {m : ℕ} (hm : 0 < m)
    (s_v : continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTorsionTopRep W m))) :
    s_v ∈ Set.range (localKummerHom W v hm) ↔ localTorsionInclCohomologyHom W m v s_v = 0 := by
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))
  exact mem_range_abstractKummerHom_iff
    (hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticContRep W) φ_v)
    (hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W m) φ_v)
    ((TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m))
    (torsionInclTopRep_inj W m)
    (torsionInclTopRep_range_iff W m)
    (nsmul_surjective_ellipticAlgPoints W hm) s_v

/-- Commutativity of `torsionInclCohomology` with local restriction at `v : RatPlace`. -/
theorem localTorsionInclCohomologyHom_comp_res (W : WeierstrassCurve ℚ) (m : ℕ) (v : RatPlace)
    (s : continuousCohomology 1 (ellipticTorsionTopRep W m)) :
    localTorsionInclCohomologyHom W m v (resTorsionCohomologyHom W m v s) =
      resEllipticCohomologyHom W v (globalTorsionInclCohomologyHom W m s) := by
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))
  let idQ := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let idV := ContinuousMonoidHom.id (Field.absoluteGaloisGroup (ratCompletion v))
  let ι_res : TopRep.res idQ.toMonoidHom (ellipticTorsionTopRep W m) ⟶ ellipticTopRep W :=
    torsionInclTopRep W m
  let ι_loc :
      TopRep.res idV.toMonoidHom
        (TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m)) ⟶
      TopRep.res φ_v.toMonoidHom (ellipticTopRep W) :=
    (TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m)
  have h1 := (ContinuousCohomology.map_comp φ_v idV
    (X := ellipticTorsionTopRep W m)
    (Y := TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m))
    (Z := TopRep.res φ_v.toMonoidHom (ellipticTopRep W))
    (𝟙 _) ι_loc 1).symm
  have h2 := ContinuousCohomology.map_comp idQ φ_v
    (X := ellipticTorsionTopRep W m)
    (Y := ellipticTopRep W)
    (Z := TopRep.res φ_v.toMonoidHom (ellipticTopRep W))
    ι_res (𝟙 _) 1
  let lhsMor :
      TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m) ⟶
        TopRep.res φ_v.toMonoidHom (ellipticTopRep W) :=
    ((TopRep.resFunctor idV.toMonoidHom).map
        (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m)))) ≫ ι_loc
  let rhsMor :
      TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m) ⟶
        TopRep.res φ_v.toMonoidHom (ellipticTopRep W) :=
    ((TopRep.resFunctor φ_v.toMonoidHom).map ι_res) ≫
      𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTopRep W))
  have hmor : lhsMor = rhsMor := by
    ext P
    rfl
  have heq_mor :
      ContinuousCohomology.map φ_v lhsMor 1 = ContinuousCohomology.map φ_v rhsMor 1 :=
    congrArg (fun k ↦ ContinuousCohomology.map φ_v k 1) hmor
  exact congrArg (fun g ↦ TopModuleCat.Hom.hom g s) (h1.trans (heq_mor.trans h2))

/-- **The Global `m`-Selmer Group `Sel_m(W/ℚ)`**:
Classes `s ∈ H¹_cont(G_ℚ, W[m](ℚ̄))` whose restriction at every place `v : RatPlace` (`∞` and all
primes `p`) lies in the image of the local Kummer homomorphism `localKummerHom W v hm`. -/
def ellipticSelmer (W : WeierstrassCurve ℚ) [W.IsElliptic] {m : ℕ} (hm : 0 < m) :
    AddSubgroup (continuousCohomology 1 (ellipticTorsionTopRep W m)) where
  carrier := {s | ∀ v : RatPlace, resTorsionCohomologyHom W m v s ∈ Set.range (localKummerHom W v hm)}
  zero_mem' v := ⟨0, by rw [map_zero, map_zero]⟩
  add_mem' {s₁ s₂} hs₁ hs₂ v := by
    obtain ⟨x₁, hx₁⟩ := hs₁ v
    obtain ⟨x₂, hx₂⟩ := hs₂ v
    exact ⟨x₁ + x₂, by rw [map_add, map_add, hx₁, hx₂]⟩
  neg_mem' {s} hs v := by
    obtain ⟨x, hx⟩ := hs v
    exact ⟨-x, by rw [map_neg, map_neg, hx]⟩

/-- Fundamental characterization of `Sel_m(W/ℚ)` via `Ш(W/ℚ)`:
`s ∈ ellipticSelmer W hm ↔ globalTorsionInclCohomologyHom W m s ∈ ellipticTateShafarevich W`. -/
theorem mem_ellipticSelmer_iff_mem_tateShafarevich (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) (s : continuousCohomology 1 (ellipticTorsionTopRep W m)) :
    s ∈ ellipticSelmer W hm ↔
      globalTorsionInclCohomologyHom W m s ∈ ellipticTateShafarevich W := by
  change (∀ v : RatPlace, resTorsionCohomologyHom W m v s ∈ Set.range (localKummerHom W v hm)) ↔
    globalTorsionInclCohomologyHom W m s ∈
      ContinuousCohomology.tateShafarevich ratCompletion (ellipticTopRep W) 1
  rw [ContinuousCohomology.mem_tateShafarevich]
  refine forall_congr' fun v ↦ ?_
  rw [mem_range_localKummerHom_iff W v hm, localTorsionInclCohomologyHom_comp_res]
  rfl

/-- `VariableChange ℚ` isomorphism on `ellipticTorsionTopRep W m`. -/
def ellipticTorsionTopRepIso (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) (m : ℕ) :
    ellipticTorsionTopRep (C • W) m ≅ ellipticTorsionTopRep W m where
  hom := TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := AddMonoidHom.toIntLinearMap
            { toFun := fun P ↦
                ⟨ellipticAlgPointsVariableChangeEquiv C W P.1, by
                  show m • ellipticAlgPointsVariableChangeEquiv C W P.1 = 0
                  have hP2 : m • P.1 = 0 := P.2
                  rw [← map_nsmul, hP2, map_zero]⟩
              map_zero' := Subtype.ext (map_zero _)
              map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun σ ↦ by
        ext P
        exact Subtype.ext (ellipticAlgPointsVariableChangeEquiv_comm_galois C W σ P.1) }
  inv := TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := AddMonoidHom.toIntLinearMap
            { toFun := fun P ↦
                ⟨(ellipticAlgPointsVariableChangeEquiv C W).symm P.1, by
                  show m • (ellipticAlgPointsVariableChangeEquiv C W).symm P.1 = 0
                  have hP2 : m • P.1 = 0 := P.2
                  rw [← map_nsmul, hP2, map_zero]⟩
              map_zero' := Subtype.ext (map_zero _)
              map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun σ ↦ by
        ext P
        apply Subtype.ext
        apply (ellipticAlgPointsVariableChangeEquiv C W).injective
        change ellipticAlgPointsVariableChangeEquiv C W
            ((ellipticAlgPointsVariableChangeEquiv C W).symm (ellipticGaloisCLM W σ P.1)) =
          ellipticAlgPointsVariableChangeEquiv C W
            (ellipticGaloisCLM (C • W) σ
              ((ellipticAlgPointsVariableChangeEquiv C W).symm P.1))
        rw [AddEquiv.apply_symm_apply, ellipticAlgPointsVariableChangeEquiv_comm_galois,
          AddEquiv.apply_symm_apply] }
  hom_inv_id := by
    ext P
    exact Subtype.ext ((ellipticAlgPointsVariableChangeEquiv C W).symm_apply_apply P.1)
  inv_hom_id := by
    ext P
    exact Subtype.ext ((ellipticAlgPointsVariableChangeEquiv C W).apply_symm_apply P.1)

/-- **`VariableChange ℚ` Additive Equivalence on the `m`-Selmer Group `Sel_m(W/ℚ)`**. -/
def ellipticSelmerEquiv (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    let _ : (C • W).IsElliptic := inferInstance
    ellipticSelmer (C • W) hm ≃+ ellipticSelmer W hm := by
  let _ : (C • W).IsElliptic := inferInstance
  let e_iso := continuousCohomologyIsoOfTopRepIso (ellipticTorsionTopRepIso C W m) 1
  let e : continuousCohomology 1 (ellipticTorsionTopRep (C • W) m) ≃+
      continuousCohomology 1 (ellipticTorsionTopRep W m) :=
    { toFun := e_iso.hom.hom
      invFun := e_iso.inv.hom
      left_inv := fun s ↦ by
        change (e_iso.hom ≫ e_iso.inv).hom s = s
        rw [e_iso.hom_inv_id]; rfl
      right_inv := fun s ↦ by
        change (e_iso.inv ≫ e_iso.hom).hom s = s
        rw [e_iso.inv_hom_id]; rfl
      map_add' := fun s₁ s₂ ↦ map_add e_iso.hom.hom s₁ s₂ }
  have hcomm_incl : ∀ s : continuousCohomology 1 (ellipticTorsionTopRep (C • W) m),
      globalTorsionInclCohomologyHom W m (e s) =
        ellipticCohomologyEquiv C W 1 (globalTorsionInclCohomologyHom (C • W) m s) := by
    intro s
    let idQ := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
    let eT_res :
        TopRep.res idQ.toMonoidHom (ellipticTorsionTopRep (C • W) m) ⟶
          ellipticTorsionTopRep W m :=
      (ellipticTorsionTopRepIso C W m).hom
    let ιW_res : TopRep.res idQ.toMonoidHom (ellipticTorsionTopRep W m) ⟶ ellipticTopRep W :=
      torsionInclTopRep W m
    let ιCW_res :
        TopRep.res idQ.toMonoidHom (ellipticTorsionTopRep (C • W) m) ⟶ ellipticTopRep (C • W) :=
      torsionInclTopRep (C • W) m
    let eW_res : TopRep.res idQ.toMonoidHom (ellipticTopRep (C • W)) ⟶ ellipticTopRep W :=
      (ellipticTopRepIso C W).hom
    have h1 := (ContinuousCohomology.map_comp idQ idQ
      (X := ellipticTorsionTopRep (C • W) m)
      (Y := ellipticTorsionTopRep W m)
      (Z := ellipticTopRep W)
      eT_res ιW_res 1).symm
    have h2 := ContinuousCohomology.map_comp idQ idQ
      (X := ellipticTorsionTopRep (C • W) m)
      (Y := ellipticTopRep (C • W))
      (Z := ellipticTopRep W)
      ιCW_res eW_res 1
    let lhsMor :
        TopRep.res idQ.toMonoidHom (ellipticTorsionTopRep (C • W) m) ⟶ ellipticTopRep W :=
      ((TopRep.resFunctor idQ.toMonoidHom).map eT_res) ≫ ιW_res
    let rhsMor :
        TopRep.res idQ.toMonoidHom (ellipticTorsionTopRep (C • W) m) ⟶ ellipticTopRep W :=
      ((TopRep.resFunctor idQ.toMonoidHom).map ιCW_res) ≫ eW_res
    have hmor : lhsMor = rhsMor := by
      ext P
      rfl
    have hmap_eq :
        ContinuousCohomology.map idQ lhsMor 1 = ContinuousCohomology.map idQ rhsMor 1 :=
      congrArg (fun k ↦ ContinuousCohomology.map idQ k 1) hmor
    exact congrArg (fun g ↦ TopModuleCat.Hom.hom g s) (h1.trans (hmap_eq.trans h2))
  have hmem : ∀ s : continuousCohomology 1 (ellipticTorsionTopRep (C • W) m),
      e s ∈ ellipticSelmer W hm ↔ s ∈ ellipticSelmer (C • W) hm := by
    intro s
    rw [mem_ellipticSelmer_iff_mem_tateShafarevich, mem_ellipticSelmer_iff_mem_tateShafarevich,
      hcomm_incl s, ellipticCohomologyEquiv_mem_tateShafarevich_iff]
  exact
    { toFun := fun s ↦ ⟨e s.1, (hmem s.1).mpr s.2⟩
      invFun := fun s ↦ ⟨e.symm s.1, (hmem (e.symm s.1)).mp (by simp [s.2])⟩
      left_inv := fun s ↦ Subtype.ext (e.symm_apply_apply s.1)
      right_inv := fun s ↦ Subtype.ext (e.apply_symm_apply s.1)
      map_add' := fun s₁ s₂ ↦ Subtype.ext (map_add e s₁.1 s₂.1) }

/-- Every image class `globalKummerHom W hm P` of a rational point `P ∈ W(ℚ)` lies in
`ellipticSelmer W hm`. -/
theorem globalKummerHom_mem_ellipticSelmer (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) (P : W.toAffine.Point) :
    globalKummerHom W hm P ∈ ellipticSelmer W hm := by
  rw [mem_ellipticSelmer_iff_mem_tateShafarevich]
  have h0 : globalTorsionInclCohomologyHom W m (globalKummerHom W hm P) = 0 :=
    (mem_range_globalKummerHom_iff W hm _).mp ⟨P, rfl⟩
  rw [h0]
  exact (ellipticTateShafarevich W).zero_mem

/-- Injective Kummer descent homomorphism `W(ℚ) / m W(ℚ) →+ Sel_m(W/ℚ)`. -/
def selmerKummerQuotientHom (W : WeierstrassCurve ℚ) [W.IsElliptic] {m : ℕ} (hm : 0 < m) :
    (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point m) →+ ellipticSelmer W hm :=
  QuotientAddGroup.lift (nsmulImageSubgroup W.toAffine.Point m)
    { toFun := fun P ↦ ⟨globalKummerHom W hm P, globalKummerHom_mem_ellipticSelmer W hm P⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P Q) }
    (fun P hP ↦ Subtype.ext ((globalKummerHom_eq_zero_iff W hm P).mpr hP))

theorem selmerKummerQuotientHom_injective (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    Function.Injective (selmerKummerQuotientHom W hm) := by
  intro q₁ q₂ h12
  rw [← sub_eq_zero] at h12 ⊢
  rw [← map_sub] at h12
  obtain ⟨P, hP⟩ := QuotientAddGroup.mk_surjective (q₁ - q₂)
  rw [← hP] at h12 ⊢
  rw [QuotientAddGroup.eq_zero_iff]
  exact (globalKummerHom_eq_zero_iff W hm P).mp (congrArg Subtype.val h12)

/-- Projection `Sel_m(W/ℚ) →+ Ш(W/ℚ)[m]` in the fundamental Kummer–Selmer descent sequence. -/
def selmerToShaTorsionHom (W : WeierstrassCurve ℚ) [W.IsElliptic] {m : ℕ} (hm : 0 < m) :
    ellipticSelmer W hm →+ nsmulTorsionSubgroup (ellipticTateShafarevich W) m where
  toFun s :=
    ⟨⟨globalTorsionInclCohomologyHom W m s.1,
        (mem_ellipticSelmer_iff_mem_tateShafarevich W hm s.1).mp s.2⟩,
      by
        apply Subtype.ext
        show m • globalTorsionInclCohomologyHom W m s.1 = 0
        exact (mem_range_globalTorsionInclCohomologyHom_iff W hm _).mp ⟨s.1, rfl⟩⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero _))
  map_add' s₁ s₂ := Subtype.ext (Subtype.ext (map_add _ s₁.1 s₂.1))

/-- Surjectivity of `selmerToShaTorsionHom W hm : Sel_m(W/ℚ) →+ Ш(W/ℚ)[m]`. -/
theorem selmerToShaTorsionHom_surjective (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    Function.Surjective (selmerToShaTorsionHom W hm) := by
  rintro ⟨⟨u, hu_sha⟩, hu_tors⟩
  have hmu0 : m • u = 0 := congrArg Subtype.val hu_tors
  obtain ⟨s, hs⟩ := (mem_range_globalTorsionInclCohomologyHom_iff W hm u).mpr hmu0
  have hs_sel : s ∈ ellipticSelmer W hm := by
    rw [mem_ellipticSelmer_iff_mem_tateShafarevich, hs]
    exact hu_sha
  refine ⟨⟨s, hs_sel⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  exact hs

/-- Exactness at `Sel_m(W/ℚ)`:
`s ∈ Set.range (selmerKummerQuotientHom W hm) ↔ selmerToShaTorsionHom W hm s = 0`. -/
theorem mem_range_selmerKummerQuotientHom_iff_ker (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) (s : ellipticSelmer W hm) :
    s ∈ Set.range (selmerKummerQuotientHom W hm) ↔ selmerToShaTorsionHom W hm s = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    apply Subtype.ext; apply Subtype.ext
    exact (mem_range_globalKummerHom_iff W hm _).mp ⟨P, rfl⟩
  · intro hs0
    have h0 : globalTorsionInclCohomologyHom W m s.1 = 0 :=
      congrArg (fun x ↦ x.1.1) hs0
    obtain ⟨P, hP⟩ := (mem_range_globalKummerHom_iff W hm s.1).mpr h0
    exact ⟨QuotientAddGroup.mk P, Subtype.ext hP⟩

/-- **Fundamental Descent Isomorphism `(Sel_m(W/ℚ) ⧸ (W(ℚ)/mW(ℚ))) ≃+ Ш(W/ℚ)[m]`**. -/
def ellipticSelmerQuotientEquivShaTorsion (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    (ellipticSelmer W hm ⧸ (selmerKummerQuotientHom W hm).range) ≃+
      nsmulTorsionSubgroup (ellipticTateShafarevich W) m :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift (selmerKummerQuotientHom W hm).range (selmerToShaTorsionHom W hm)
      (fun s hs ↦ (mem_range_selmerKummerQuotientHom_iff_ker W hm s).mp hs))
    ⟨by
      intro q₁ q₂ h12
      rw [← sub_eq_zero] at h12 ⊢
      rw [← map_sub] at h12
      obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (q₁ - q₂)
      rw [← hs] at h12 ⊢
      rw [QuotientAddGroup.eq_zero_iff]
      exact (mem_range_selmerKummerQuotientHom_iff_ker W hm s).mpr h12,
     by
      intro u
      obtain ⟨s, rfl⟩ := selmerToShaTorsionHom_surjective W hm u
      exact ⟨QuotientAddGroup.mk s, rfl⟩⟩

/-- For any finite `AddCommGroup A` and any `m : ℕ`, `Nat.card (A ⧸ m • A) = Nat.card A[m]`. -/
theorem card_quotient_nsmul_eq_card_torsion (A : Type*) [AddCommGroup A] [Finite A] (m : ℕ) :
    Nat.card (A ⧸ nsmulImageSubgroup A m) = Nat.card (nsmulTorsionSubgroup A m) := by
  let μ : A →+ A :=
    { toFun := fun a ↦ m • a
      map_zero' := smul_zero m
      map_add' := fun a b ↦ by rw [← natCast_zsmul, zsmul_add, natCast_zsmul, natCast_zsmul] }
  have hker : μ.ker = nsmulTorsionSubgroup A m := rfl
  have hrange : μ.range = nsmulImageSubgroup A m := rfl
  let e_iso : (A ⧸ μ.ker) ≃+ μ.range := QuotientAddGroup.quotientKerEquivRange μ
  have hcard_A1 : Nat.card (A ⧸ nsmulImageSubgroup A m) * Nat.card (nsmulImageSubgroup A m) =
      Nat.card A :=
    AddSubgroup.index_mul_card (nsmulImageSubgroup A m)
  have hcard_A2 : Nat.card (A ⧸ nsmulTorsionSubgroup A m) * Nat.card (nsmulTorsionSubgroup A m) =
      Nat.card A :=
    AddSubgroup.index_mul_card (nsmulTorsionSubgroup A m)
  have heq_q : Nat.card (A ⧸ nsmulTorsionSubgroup A m) = Nat.card (nsmulImageSubgroup A m) := by
    rw [← hker, ← hrange]
    exact Nat.card_congr e_iso.toEquiv
  rw [heq_q] at hcard_A2
  have hpos : 0 < Nat.card (nsmulImageSubgroup A m) := Nat.card_pos
  exact Nat.mul_left_cancel hpos (by rw [mul_comm, hcard_A1, ← hcard_A2, mul_comm])

/-- Full torsion subgroup `{Q : W(ℚ) | IsOfFinAddOrder Q}` of `W(ℚ)`. -/
def rationalTorsionSubgroup (W : WeierstrassCurve ℚ) : AddSubgroup W.toAffine.Point where
  carrier := {Q : W.toAffine.Point | IsOfFinAddOrder Q}
  zero_mem' := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, one_smul ℕ 0⟩
  add_mem' {_ _} ha hb := ha.add hb
  neg_mem' {_} ha := ha.neg

/-- Mordell–Weil splitting `W(ℚ) ≃+ W(ℚ)_tors × (Fin r → ℤ)` induced by
`IsMordellWeilBasisModTorsion W P`. -/
def mordellWeilSplittingEquiv (W : WeierstrassCurve ℚ) {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P) :
    (rationalTorsionSubgroup W × (Fin r → ℤ)) ≃+ W.toAffine.Point := by
  let φ : (rationalTorsionSubgroup W × (Fin r → ℤ)) →+ W.toAffine.Point :=
    { toFun := fun tc ↦ tc.1.1 + ∑ i : Fin r, tc.2 i • P i
      map_zero' := by
        change (0 : W.toAffine.Point) + ∑ i : Fin r, (0 : ℤ) • P i = 0
        simp only [zero_zsmul, Finset.sum_const_zero, add_zero]
      map_add' := fun tc₁ tc₂ ↦ by
        change (tc₁.1.1 + tc₂.1.1) + ∑ i : Fin r, (tc₁.2 i + tc₂.2 i) • P i =
          (tc₁.1.1 + ∑ i : Fin r, tc₁.2 i • P i) + (tc₂.1.1 + ∑ i : Fin r, tc₂.2 i • P i)
        simp_rw [add_zsmul, Finset.sum_add_distrib]
        abel }
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro tc₁ tc₂ h12
    rw [← sub_eq_zero] at h12 ⊢
    rw [← map_sub] at h12
    set tc := tc₁ - tc₂
    have hT_fin : IsOfFinAddOrder tc.1.1 := tc.1.2
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT_fin
    have hsum_eq : ∑ i : Fin r, tc.2 i • P i = -tc.1.1 :=
      eq_neg_of_add_eq_zero_right h12
    have hksum0 : ∑ i : Fin r, ((k : ℤ) * tc.2 i) • P i = 0 := by
      have h1 : k • (∑ i : Fin r, tc.2 i • P i) = 0 := by
        rw [hsum_eq, ← natCast_zsmul, zsmul_neg, natCast_zsmul, hk0, neg_zero]
      rw [Finset.smul_sum] at h1
      convert h1 using 2 with i
      rw [mul_smul, natCast_zsmul]
    have hlin := (Fintype.linearIndependent_iff.mp hP.1) (fun i ↦ (k : ℤ) * tc.2 i) hksum0
    have hc0 : tc.2 = 0 := by
      ext i
      have hk_ne : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      exact (mul_eq_zero.mp (hlin i)).resolve_left hk_ne
    have hT0 : tc.1 = 0 := by
      apply Subtype.ext
      have h0 : tc.1.1 + ∑ i : Fin r, tc.2 i • P i = 0 := h12
      rw [hc0] at h0
      simpa using h0
    exact Prod.ext hT0 hc0
  · intro Q
    obtain ⟨T, c, hT, hQ⟩ := hP.2 Q
    exact ⟨(⟨T, hT⟩, c), hQ.symm⟩

/-- **Unconditional Mordell–Weil Quotient Cardinality Formula**:
For any `P : Fin r → W.toAffine.Point` forming a `ℤ`-basis of `W(ℚ)` modulo torsion and any `m > 0`,
`Nat.card (W(ℚ) / m W(ℚ)) = m ^ r * Nat.card W(ℚ)[m]`. -/
theorem card_mordellWeilQuotient (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P)
    {m : ℕ} (hm : 0 < m) :
    Nat.card (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point m) =
      m ^ r * Nat.card (nsmulTorsionSubgroup W.toAffine.Point m) := by
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : Finite (rationalTorsionSubgroup W) := finite_torsionSubtype W
  let split := mordellWeilSplittingEquiv W hP
  let proj : (rationalTorsionSubgroup W × (Fin r → ℤ)) →+
      ((rationalTorsionSubgroup W ⧸ nsmulImageSubgroup (rationalTorsionSubgroup W) m) ×
        (Fin r → ZMod m)) :=
    { toFun := fun tc ↦ (QuotientAddGroup.mk tc.1, fun i ↦ (tc.2 i : ZMod m))
      map_zero' := by ext <;> simp
      map_add' := fun tc₁ tc₂ ↦ by
        apply Prod.ext
        · rfl
        · ext i; simp }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨qT, v⟩
    obtain ⟨T, rfl⟩ := QuotientAddGroup.mk_surjective qT
    refine ⟨(T, fun i ↦ ((v i).val : ℤ)), ?_⟩
    apply Prod.ext
    · rfl
    · ext i
      change ((((v i).val : ℕ) : ℤ) : ZMod m) = v i
      push_cast
      exact ZMod.natCast_zmod_val (v i)
  let ψ : W.toAffine.Point →+
      ((rationalTorsionSubgroup W ⧸ nsmulImageSubgroup (rationalTorsionSubgroup W) m) ×
        (Fin r → ZMod m)) :=
    proj.comp split.symm.toAddMonoidHom
  have hψ_ker : ψ.ker = nsmulImageSubgroup W.toAffine.Point m := by
    ext Q
    constructor
    · intro hQ
      obtain ⟨⟨T, c⟩, rfl⟩ := split.surjective Q
      have htc : proj (T, c) = 0 := by
        simpa [ψ] using hQ
      have hqT0 : (QuotientAddGroup.mk T :
          rationalTorsionSubgroup W ⧸ nsmulImageSubgroup (rationalTorsionSubgroup W) m) = 0 :=
        congrArg Prod.fst htc
      rw [QuotientAddGroup.eq_zero_iff] at hqT0
      obtain ⟨T₀, hT₀⟩ := hqT0
      have hc_dvd : ∀ i : Fin r, (m : ℤ) ∣ c i := by
        intro i
        have hi : (c i : ZMod m) = 0 := congrFun (congrArg Prod.snd htc) i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) m).mp hi
      let c₀ : Fin r → ℤ := fun i ↦ Classical.choose (hc_dvd i)
      have hc₀ : ∀ i : Fin r, c i = (m : ℤ) * c₀ i :=
        fun i ↦ Classical.choose_spec (hc_dvd i)
      refine ⟨split (T₀, c₀), ?_⟩
      change m • split (T₀, c₀) = split (T, c)
      rw [← map_nsmul]
      congr 1
      apply Prod.ext
      · exact hT₀
      · ext i
        change m • c₀ i = c i
        rw [hc₀ i, nsmul_eq_mul]
    · rintro ⟨Q₀, rfl⟩
      obtain ⟨⟨T₀, c₀⟩, rfl⟩ := split.surjective Q₀
      change proj (split.symm (m • split (T₀, c₀))) = 0
      rw [← map_nsmul, split.symm_apply_apply, map_nsmul]
      apply Prod.ext
      · change m • (QuotientAddGroup.mk T₀ :
            rationalTorsionSubgroup W ⧸ nsmulImageSubgroup (rationalTorsionSubgroup W) m) = 0
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨T₀, rfl⟩
      · ext i
        change ((m • (c₀ i : ZMod m))) = 0
        simp
  have hψ_surj : Function.Surjective ψ := hproj_surj.comp split.symm.surjective
  let e_quot : (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point m) ≃+
      ((rationalTorsionSubgroup W ⧸ nsmulImageSubgroup (rationalTorsionSubgroup W) m) ×
        (Fin r → ZMod m)) :=
    AddEquiv.ofBijective
      (QuotientAddGroup.lift (nsmulImageSubgroup W.toAffine.Point m) ψ
        (fun Q hQ ↦ by rwa [← hψ_ker] at hQ))
      ⟨by
        intro q₁ q₂ h12
        rw [← sub_eq_zero] at h12 ⊢
        rw [← map_sub] at h12
        obtain ⟨Q, hQ⟩ := QuotientAddGroup.mk_surjective (q₁ - q₂)
        rw [← hQ] at h12 ⊢
        rw [QuotientAddGroup.eq_zero_iff, ← hψ_ker]
        exact h12,
       by
        intro y
        obtain ⟨Q, rfl⟩ := hψ_surj y
        exact ⟨QuotientAddGroup.mk Q, rfl⟩⟩
  rw [Nat.card_congr e_quot.toEquiv, Nat.card_prod,
    card_quotient_nsmul_eq_card_torsion (rationalTorsionSubgroup W) m]
  have hcard_vec : Nat.card (Fin r → ZMod m) = m ^ r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have htors_eq :
      Nat.card (nsmulTorsionSubgroup (rationalTorsionSubgroup W) m) =
        Nat.card (nsmulTorsionSubgroup W.toAffine.Point m) := by
    let e_t : nsmulTorsionSubgroup (rationalTorsionSubgroup W) m ≃+
        nsmulTorsionSubgroup W.toAffine.Point m :=
      { toFun := fun T ↦ ⟨T.1.1, congrArg Subtype.val T.2⟩
        invFun := fun Q ↦
          ⟨⟨Q.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Q.2⟩⟩,
            Subtype.ext Q.2⟩
        left_inv := fun T ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun Q ↦ Subtype.ext rfl
        map_add' := fun T₁ T₂ ↦ Subtype.ext rfl }
    exact Nat.card_congr e_t.toEquiv
  rw [hcard_vec, htors_eq, mul_comm]

/-- **Unconditional `m`-Selmer Cardinality Law**:
For any `P : Fin r → W.toAffine.Point` forming a `ℤ`-basis of `W(ℚ)` modulo torsion and any `m > 0`,
`Nat.card (ellipticSelmer W hm) = m ^ r * Nat.card W(ℚ)[m] * Nat.card Ш(W/ℚ)[m]`. -/
theorem card_ellipticSelmer (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P)
    {m : ℕ} (hm : 0 < m) :
    Nat.card (ellipticSelmer W hm) =
      m ^ r * Nat.card (nsmulTorsionSubgroup W.toAffine.Point m) *
        Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) m) := by
  let K_sub := (selmerKummerQuotientHom W hm).range
  have hlag := (AddSubgroup.index_mul_card K_sub).symm
  change Nat.card (ellipticSelmer W hm) =
    Nat.card (ellipticSelmer W hm ⧸ K_sub) * Nat.card K_sub at hlag
  have hcard_Q :
      Nat.card (ellipticSelmer W hm ⧸ K_sub) =
        Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) m) :=
    Nat.card_congr (ellipticSelmerQuotientEquivShaTorsion W hm).toEquiv
  let e_K : (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point m) ≃+ K_sub :=
    AddEquiv.ofBijective (selmerKummerQuotientHom W hm).rangeRestrict
      ⟨fun a b h ↦ selmerKummerQuotientHom_injective W hm (congrArg Subtype.val h),
       (selmerKummerQuotientHom W hm).rangeRestrict_surjective⟩
  have hcard_K :
      Nat.card K_sub = m ^ r * Nat.card (nsmulTorsionSubgroup W.toAffine.Point m) := by
    rw [← Nat.card_congr e_K.toEquiv, card_mordellWeilQuotient W hP hm]
  rw [hlag, hcard_Q, hcard_K, mul_comm]

end KummerExactSequenceAndSelmerDescent

/-! ## Section 5: Alternating Cassels–Tate Pairing and Squareness of `#Ш(W/ℚ)` -/

section AlternatingCasselsTateSquareness

/-- The Pontryagin-dual torsion target group `ℚ / ℤ`. -/
abbrev RatModInt : Type :=
  ℚ ⧸ (Int.castAddHom ℚ).range

/-- A `ℤ`-bilinear pairing `B : A →+ A →+ RatModInt` is **alternating** if `B a a = 0` for every
`a : A`. -/
def IsAlternatingPairing {A : Type*} [AddCommGroup A] (B : A →+ A →+ RatModInt) : Prop :=
  ∀ a : A, B a a = 0

/-- Every alternating pairing is skew-symmetric: `B b a = - B a b`. -/
theorem IsAlternatingPairing.skew {A : Type*} [AddCommGroup A] {B : A →+ A →+ RatModInt}
    (halt : IsAlternatingPairing B) (a b : A) :
    B b a = - B a b := by
  have hsum : B (a + b) (a + b) = 0 := halt (a + b)
  rw [map_add B a b, AddMonoidHom.add_apply, map_add, map_add, halt a, halt b,
    zero_add, add_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- A `ℤ`-bilinear pairing `B : A →+ A →+ RatModInt` is **left-nondegenerate** if `B a b = 0` for
all `b : A` implies `a = 0`. -/
def IsLeftNondegeneratePairing {A : Type*} [AddCommGroup A] (B : A →+ A →+ RatModInt) : Prop :=
  ∀ a : A, (∀ b : A, B a b = 0) → a = 0

/-- A `ℤ`-bilinear pairing `B : A →+ A →+ RatModInt` is a **nondegenerate alternating pairing** if
it is both alternating (`B a a = 0`) and left-nondegenerate. -/
def IsNondegenerateAlternatingPairing {A : Type*} [AddCommGroup A]
    (B : A →+ A →+ RatModInt) : Prop :=
  IsAlternatingPairing B ∧ IsLeftNondegeneratePairing B

/-- Bézout lifting to prime powers in `ℤ`: if `u₁ * a + v₁ * b = 1`, then for every `e : ℕ` there
exist `u v : ℤ` such that `u * a + v * b ^ e = 1`. -/
theorem exists_int_bezout_pow {a b u₁ v₁ : ℤ} (h₁ : u₁ * a + v₁ * b = 1) :
    ∀ e : ℕ, ∃ u v : ℤ, u * a + v * b ^ e = 1
  | 0 => ⟨0, 1, by simp⟩
  | e + 1 => by
    obtain ⟨u, v, huv⟩ := exists_int_bezout_pow h₁ e
    refine ⟨u₁ * u * a + u₁ * v * b ^ e + v₁ * b * u, v₁ * v, ?_⟩
    calc (u₁ * u * a + u₁ * v * b ^ e + v₁ * b * u) * a + (v₁ * v) * b ^ (e + 1)
        = (u₁ * a + v₁ * b) * (u * a + v * b ^ e) := by ring
      _ = 1 := by rw [h₁, huv, mul_one]

/-- If `p` is prime and `¬ ((p : ℤ) ∣ a)`, then for every `e : ℕ` there exist `u v : ℤ` such that
`u * a + v * (p : ℤ) ^ e = 1`. -/
theorem exists_int_bezout_prime_pow {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ a)) (e : ℕ) :
    ∃ u v : ℤ, u * a + v * (p : ℤ) ^ e = 1 := by
  have hndvd_nat : ¬ (p ∣ a.natAbs) := by
    intro hd
    apply hndvd
    exact Int.natCast_dvd.mpr hd
  have hcop : Nat.Coprime p a.natAbs := hp.coprime_iff_not_dvd.mpr hndvd_nat
  have hgcd : (p.gcd a.natAbs : ℤ) =
      (p : ℤ) * p.gcdA a.natAbs + (a.natAbs : ℤ) * p.gcdB a.natAbs :=
    Nat.gcd_eq_gcd_ab p a.natAbs
  rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
  rcases Int.natAbs_eq a with ha | ha
  · refine exists_int_bezout_pow (u₁ := p.gcdB a.natAbs) (v₁ := p.gcdA a.natAbs) ?_ e
    have ha' : (a.natAbs : ℤ) = a := ha.symm
    rw [ha'] at hgcd
    linarith
  · refine exists_int_bezout_pow (u₁ := -p.gcdB a.natAbs) (v₁ := p.gcdA a.natAbs) ?_ e
    have ha' : (a.natAbs : ℤ) = -a := by linarith
    rw [ha'] at hgcd
    linarith

/-- Cyclic `(p ^ e)`-torsion generator theorem in `RatModInt = ℚ / ℤ`:
if `ζ : RatModInt` satisfies `(p ^ e) • ζ = 0` and `(p ^ (e - 1)) • ζ ≠ 0` (`p` prime, `1 ≤ e`),
then every `w : RatModInt` with `(p ^ e) • w = 0` is uniquely of the form `t.val • ζ` for
`t : ZMod (p ^ e)`. -/
theorem ratModInt_existsUnique_zmod_smul_of_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    {ζ : RatModInt} (hζ_0 : (p ^ e) • ζ = 0) (hζ_ne : (p ^ (e - 1)) • ζ ≠ 0)
    {w : RatModInt} (hw_0 : (p ^ e) • w = 0) :
    ∃! t : ZMod (p ^ e), t.val • ζ = w := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have _ : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  have hpe_q_ne : ((p : ℚ) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hp_q_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective ζ
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective w
  have hq_0 : QuotientAddGroup.mk ((p ^ e) • q) = (0 : RatModInt) := by
    rw [QuotientAddGroup.mk_nsmul, hq, hζ_0]
  rw [QuotientAddGroup.eq_zero_iff] at hq_0
  obtain ⟨a, ha⟩ := hq_0
  have ha_q : (a : ℚ) = ((p : ℚ) ^ e) * q := by
    simpa [nsmul_eq_mul] using ha
  have hr_0 : QuotientAddGroup.mk ((p ^ e) • r) = (0 : RatModInt) := by
    rw [QuotientAddGroup.mk_nsmul, hr, hw_0]
  rw [QuotientAddGroup.eq_zero_iff] at hr_0
  obtain ⟨b, hb⟩ := hr_0
  have hb_q : (b : ℚ) = ((p : ℚ) ^ e) * r := by
    simpa [nsmul_eq_mul] using hb
  have hndvd : ¬ ((p : ℤ) ∣ a) := by
    rintro ⟨a', rfl⟩
    apply hζ_ne
    rw [← hq, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨a', ?_⟩
    change (a' : ℚ) = (p ^ (e - 1) : ℕ) • q
    rw [nsmul_eq_mul]
    have hpow : (p : ℚ) ^ e = (p : ℚ) ^ (e - 1) * (p : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    have hcalc : ((p : ℚ) ^ (e - 1) * (p : ℚ)) * ((p ^ (e - 1) : ℕ) * q) =
        ((p : ℚ) ^ (e - 1) * (p : ℚ)) * (a' : ℚ) := by
      push_cast at ha_q ⊢
      rw [hpow] at ha_q
      linear_combination ((p : ℚ) ^ (e - 1)) * ha_q.symm
    exact (mul_left_cancel₀ (by rw [← hpow]; exact hpe_q_ne) hcalc).symm
  obtain ⟨u, v, huv⟩ := exists_int_bezout_prime_pow hp hndvd e
  let t : ZMod (p ^ e) := ((u * b : ℤ) : ZMod (p ^ e))
  have ht_dvd : ((p ^ e : ℕ) : ℤ) ∣ (u * b - (t.val : ℤ)) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨c, hc⟩ := ht_dvd
  have ht_smul : t.val • ζ = w := by
    rw [← hq, ← hr, ← QuotientAddGroup.mk_nsmul, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
      QuotientAddGroup.eq_zero_iff]
    refine ⟨-c * a - v * b, ?_⟩
    change ((-c * a - v * b : ℤ) : ℚ) = (t.val : ℕ) • q - r
    rw [nsmul_eq_mul]
    have hmul_pe :
        ((p : ℚ) ^ e) * ((-c * a - v * b : ℤ) : ℚ) =
          ((p : ℚ) ^ e) * ((t.val : ℚ) * q - r) := by
      have h_int :
          ((p : ℤ) ^ e) * (-c * a - v * b) = (t.val : ℤ) * a - b := by
        have h1 : (t.val : ℤ) = u * b - ((p : ℤ) ^ e) * c := by
          push_cast at hc
          linarith
        rw [h1]
        calc ((p : ℤ) ^ e) * (-c * a - v * b)
            = (u * b - ((p : ℤ) ^ e) * c) * a - (u * a + v * (p : ℤ) ^ e) * b := by ring
          _ = (u * b - ((p : ℤ) ^ e) * c) * a - b := by rw [huv, one_mul]
      have h_rat :
          ((p : ℚ) ^ e) * ((-c * a - v * b : ℤ) : ℚ) =
            (t.val : ℚ) * (a : ℚ) - (b : ℚ) := by
        exact_mod_cast h_int
      rw [h_rat, ha_q, hb_q]
      ring
    exact mul_left_cancel₀ hpe_q_ne hmul_pe
  refine ⟨t, ht_smul, ?_⟩
  intro t' ht'
  have hdiff0 : QuotientAddGroup.mk (t'.val • q - t.val • q) = (0 : RatModInt) := by
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, hq,
      ht', ht_smul, sub_self]
  rw [QuotientAddGroup.eq_zero_iff] at hdiff0
  obtain ⟨d, hd⟩ := hdiff0
  have hd_int : ((p : ℤ) ^ e) * d = ((t'.val : ℤ) - (t.val : ℤ)) * a := by
    have hd_q : ((p : ℚ) ^ e) * (d : ℚ) = ((t'.val : ℚ) - (t.val : ℚ)) * (a : ℚ) := by
      have hd1 : (d : ℚ) = (t'.val : ℚ) * q - (t.val : ℚ) * q := by
        simpa [nsmul_eq_mul] using hd
      rw [hd1, ha_q]
      ring
    exact_mod_cast hd_q
  have hdvd_diff : ((p ^ e : ℕ) : ℤ) ∣ ((t'.val : ℤ) - (t.val : ℤ)) := by
    refine ⟨u * d + v * ((t'.val : ℤ) - (t.val : ℤ)), ?_⟩
    push_cast
    calc (t'.val : ℤ) - (t.val : ℤ)
        = ((t'.val : ℤ) - (t.val : ℤ)) * (u * a + v * (p : ℤ) ^ e) := by
            rw [huv, mul_one]
      _ = u * (((t'.val : ℤ) - (t.val : ℤ)) * a) +
            ((p : ℤ) ^ e) * (v * ((t'.val : ℤ) - (t.val : ℤ))) := by ring
      _ = ((p : ℤ) ^ e) * (u * d + v * ((t'.val : ℤ) - (t.val : ℤ))) := by
            rw [← hd_int]; ring
  have hcast_eq : ((t.val : ℤ) : ZMod (p ^ e)) = ((t'.val : ℤ) : ZMod (p ^ e)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (t.val : ℤ) (t'.val : ℤ) (p ^ e)).mpr hdvd_diff
  push_cast at hcast_eq
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast_eq
  exact hcast_eq.symm

/-- **Hyperbolic Plane Splitting Lemma**:
If `A` is a finite `AddCommGroup` equipped with a nondegenerate alternating pairing
`B : A →+ A →+ RatModInt` and `1 < Nat.card A`, then there exist `m ≥ 2` and an orthogonal subgroup
`H_perp : AddSubgroup A` such that `Nat.card A = m ^ 2 * Nat.card H_perp` and the restriction of `B`
to `H_perp` is again a nondegenerate alternating pairing. -/
theorem exists_hyperbolic_orthogonal_splitting {A : Type*} [AddCommGroup A] [Finite A]
    {B : A →+ A →+ RatModInt} (hB : IsNondegenerateAlternatingPairing B)
    (hgt : 1 < Nat.card A) :
    ∃ (m : ℕ) (H_perp : AddSubgroup A) (B_perp : H_perp →+ H_perp →+ RatModInt),
      2 ≤ m ∧
      Nat.card A = m ^ 2 * Nat.card H_perp ∧
      IsNondegenerateAlternatingPairing B_perp := by
  let _ : Fintype A := Fintype.ofFinite A
  have hcard_eq : Nat.card A = Fintype.card A := Nat.card_eq_fintype_card
  have hcard_gt : 1 < Fintype.card A := hcard_eq ▸ hgt
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Fintype.card A ≠ 1)
  have _ : Fact p.Prime := ⟨hp⟩
  let eOf : A → ℕ := fun x ↦ (addOrderOf x).factorization p
  let S_exp : Finset ℕ := Finset.univ.image eOf
  have hS_ne : S_exp.Nonempty := ⟨eOf 0, Finset.mem_image_of_mem eOf (Finset.mem_univ 0)⟩
  let e : ℕ := S_exp.max' hS_ne
  have he_ge_one : 1 ≤ e := by
    obtain ⟨a₀, ha₀⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd
    have hmem : eOf a₀ ∈ S_exp := Finset.mem_image_of_mem eOf (Finset.mem_univ a₀)
    have hle : eOf a₀ ≤ e := Finset.le_max' S_exp (eOf a₀) hmem
    have he0 : eOf a₀ = 1 := by
      dsimp [eOf]
      rw [ha₀, hp.factorization_self]
    omega
  have he_mem : e ∈ S_exp := Finset.max'_mem S_exp hS_ne
  obtain ⟨x₀, _, hx₀_e⟩ := Finset.mem_image.mp he_mem
  have hx₀_ord_pos : 0 < addOrderOf x₀ := by
    rw [addOrderOf_pos_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨Fintype.card A, Fintype.card_pos, addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card⟩
  let u₀ : ℕ := addOrderOf x₀ / p ^ e
  have hpe_mul_u₀ : p ^ e * u₀ = addOrderOf x₀ := by
    dsimp [u₀]
    rw [← hx₀_e]
    exact Nat.ordProj_mul_ordCompl_eq_self (addOrderOf x₀) p
  have hu₀_pos : 0 < u₀ := by
    by_contra hu₀_0
    have h0 : u₀ = 0 := Nat.eq_zero_of_not_pos hu₀_0
    rw [h0, mul_zero] at hpe_mul_u₀
    exact hx₀_ord_pos.ne' hpe_mul_u₀.symm
  let a : A := u₀ • x₀
  have ha_pe : (p ^ e) • a = 0 := by
    dsimp [a]
    rw [← mul_smul, hpe_mul_u₀, addOrderOf_nsmul_eq_zero]
  have ha_prev_ne : (p ^ (e - 1)) • a ≠ 0 := by
    intro h0
    dsimp [a] at h0
    rw [← mul_smul] at h0
    have hdvd : addOrderOf x₀ ∣ p ^ (e - 1) * u₀ :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    have hpos_rhs : 0 < p ^ (e - 1) * u₀ := mul_pos (pow_pos hp.pos _) hu₀_pos
    have hle : addOrderOf x₀ ≤ p ^ (e - 1) * u₀ := Nat.le_of_dvd hpos_rhs hdvd
    have hlt_pow : p ^ (e - 1) < p ^ e :=
      Nat.pow_lt_pow_right hp.one_lt (by omega : e - 1 < e)
    have hlt : p ^ (e - 1) * u₀ < p ^ e * u₀ :=
      Nat.mul_lt_mul_of_pos_right hlt_pow hu₀_pos
    rw [hpe_mul_u₀] at hlt
    omega
  let N : ℕ := Fintype.card A
  let Vp : ℕ := N.factorization p
  let U : ℕ := N / p ^ Vp
  have hN_ne : N ≠ 0 := Fintype.card_pos.ne'
  have hcop_pU : Nat.Coprime p U := Nat.coprime_ordCompl hp hN_ne
  have hN_fac : p ^ Vp * U = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hU_pe_zero : ∀ x : A, (p ^ e) • (U • x) = 0 := by
    intro x
    have hVp0 : (p ^ Vp) • (U • x) = 0 := by
      rw [← mul_smul, hN_fac]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card
    have hdvd_Vp : addOrderOf (U • x) ∣ p ^ Vp :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hVp0
    obtain ⟨f, _, hf_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_Vp
    have hf_le_e : f ≤ e := by
      have hmem : eOf (U • x) ∈ S_exp :=
        Finset.mem_image_of_mem eOf (Finset.mem_univ (U • x))
      have hle : eOf (U • x) ≤ e := Finset.le_max' S_exp _ hmem
      have hef : eOf (U • x) = f := by
        dsimp [eOf]
        rw [hf_eq, hp.factorization_pow, Finsupp.single_eq_same]
      omega
    have hdvd_pe : addOrderOf (U • x) ∣ p ^ e := by
      rw [hf_eq]
      exact Nat.pow_dvd_pow p hf_le_e
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd_pe
  let a' : A := (p ^ (e - 1)) • a
  have hex_b₀ : ∃ b₀ : A, B a' b₀ ≠ 0 := by
    by_contra hall
    have hall' : ∀ b₀ : A, B a' b₀ = 0 :=
      fun b₀ ↦ Classical.not_not.mp fun hne ↦ hall ⟨b₀, hne⟩
    exact ha_prev_ne (hB.2 a' hall')
  obtain ⟨b₀, hb₀⟩ := hex_b₀
  let b : A := U • b₀
  have hb_pe : (p ^ e) • b = 0 := hU_pe_zero b₀
  let ζ : RatModInt := B a b
  have hζ_0 : (p ^ e) • ζ = 0 := by
    change (p ^ e) • (B a b) = 0
    have h1 : B ((p ^ e) • a) b = (p ^ e) • (B a b) := by
      rw [B.map_nsmul (p ^ e) a, AddMonoidHom.nsmul_apply]
    rw [← h1, ha_pe, map_zero, AddMonoidHom.zero_apply]
  have hζ_ne : (p ^ (e - 1)) • ζ ≠ 0 := by
    have hcalc : (p ^ (e - 1)) • ζ = U • (B a' b₀) := by
      change (p ^ (e - 1)) • (B a (U • b₀)) = U • (B ((p ^ (e - 1)) • a) b₀)
      rw [(B a).map_nsmul U b₀, B.map_nsmul (p ^ (e - 1)) a, AddMonoidHom.nsmul_apply, smul_comm]
    rw [hcalc]
    intro hU0
    have hp0 : p • (B a' b₀) = 0 := by
      have hpa' : p • a' = 0 := by
        dsimp [a']
        rw [← mul_smul, mul_comm, ← pow_succ, Nat.sub_add_cancel he_ge_one]
        exact ha_pe
      have h1 : B (p • a') b₀ = p • (B a' b₀) := by
        rw [map_nsmul]; rfl
      rw [← h1, hpa', map_zero, AddMonoidHom.zero_apply]
    have hgcd := Nat.gcd_eq_gcd_ab p U
    rw [hcop_pU.gcd_eq_one, Nat.cast_one] at hgcd
    have hgcd' : (p : ℤ) * p.gcdA U + (U : ℤ) * p.gcdB U = 1 := hgcd.symm
    have h1_smul : B a' b₀ = (1 : ℤ) • (B a' b₀) := (one_smul ℤ _).symm
    rw [← hgcd', add_smul, mul_comm (p : ℤ), mul_smul, mul_comm (U : ℤ), mul_smul,
      natCast_zsmul, natCast_zsmul, hp0, hU0, smul_zero, smul_zero, add_zero] at h1_smul
    exact hb₀ h1_smul
  have hpe_ge_two : 2 ≤ p ^ e := by
    calc 2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_ge_one
  have _ : NeZero (p ^ e) := ⟨( by omega : p ^ e ≠ 0 )⟩
  have hBa_pe : ∀ x : A, (p ^ e) • (B x a) = 0 := by
    intro x
    rw [← map_nsmul, ha_pe, map_zero]
  have hBb_pe : ∀ x : A, (p ^ e) • (B x b) = 0 := by
    intro x
    rw [← map_nsmul, hb_pe, map_zero]
  have hneg_ζ_0 : (p ^ e) • (-ζ) = 0 := by
    rw [← natCast_zsmul, zsmul_neg, natCast_zsmul, hζ_0, neg_zero]
  have hneg_ζ_ne : (p ^ (e - 1)) • (-ζ) ≠ 0 := by
    rw [← natCast_zsmul, zsmul_neg, natCast_zsmul, neg_ne_zero]
    exact hζ_ne
  let vCoord : A → ZMod (p ^ e) := fun x ↦
    Classical.choose
      (ratModInt_existsUnique_zmod_smul_of_prime_pow hp he_ge_one hζ_0 hζ_ne (hBb_pe x))
  have hvCoord_spec : ∀ x : A, (vCoord x).val • ζ = B x b := fun x ↦
    (Classical.choose_spec
      (ratModInt_existsUnique_zmod_smul_of_prime_pow hp he_ge_one hζ_0 hζ_ne (hBb_pe x))).1
  have hvCoord_uniq : ∀ (x : A) (t : ZMod (p ^ e)), t.val • ζ = B x b → t = vCoord x := fun x t ht ↦
    (Classical.choose_spec
      (ratModInt_existsUnique_zmod_smul_of_prime_pow hp he_ge_one hζ_0 hζ_ne (hBb_pe x))).2 t ht
  let uCoord : A → ZMod (p ^ e) := fun x ↦
    Classical.choose
      (ratModInt_existsUnique_zmod_smul_of_prime_pow hp he_ge_one hneg_ζ_0 hneg_ζ_ne (hBa_pe x))
  have huCoord_spec : ∀ x : A, (uCoord x).val • (-ζ) = B x a := fun x ↦
    (Classical.choose_spec
      (ratModInt_existsUnique_zmod_smul_of_prime_pow hp he_ge_one hneg_ζ_0 hneg_ζ_ne (hBa_pe x))).1
  have huCoord_uniq : ∀ (x : A) (t : ZMod (p ^ e)), t.val • (-ζ) = B x a → t = uCoord x :=
    fun x t ht ↦
      (Classical.choose_spec
        (ratModInt_existsUnique_zmod_smul_of_prime_pow hp he_ge_one
          hneg_ζ_0 hneg_ζ_ne (hBa_pe x))).2 t ht
  have hzmod_smul_eq : ∀ (t : ZMod (p ^ e)) (n : ℕ) {w : RatModInt},
      (p ^ e) • w = 0 → (n : ZMod (p ^ e)) = t → n • w = t.val • w := by
    intro t n w hw hnt
    have hdvd : ((p ^ e : ℕ) : ℤ) ∣ ((n : ℤ) - (t.val : ℤ)) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      rw [ZMod.natCast_zmod_val, hnt]
    obtain ⟨q, hq⟩ := hdvd
    apply sub_eq_zero.mp
    calc n • w - t.val • w
        = ((n : ℤ) - (t.val : ℤ)) • w := by
            rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]
      _ = (q * ((p ^ e : ℕ) : ℤ)) • w := by rw [hq, mul_comm]
      _ = q • ((p ^ e) • w) := by rw [mul_zsmul, natCast_zsmul]
      _ = 0 := by rw [hw, smul_zero]
  let π : A →+ (ZMod (p ^ e) × ZMod (p ^ e)) :=
    { toFun := fun x ↦ (vCoord x, uCoord x)
      map_zero' := by
        apply Prod.ext
        · exact (hvCoord_uniq 0 0 (by simp)).symm
        · exact (huCoord_uniq 0 0 (by simp)).symm
      map_add' := fun x₁ x₂ ↦ by
        apply Prod.ext
        · apply (hvCoord_uniq (x₁ + x₂) (vCoord x₁ + vCoord x₂) ?_).symm
          rw [← hzmod_smul_eq (vCoord x₁ + vCoord x₂) ((vCoord x₁).val + (vCoord x₂).val) hζ_0
            (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])]
          rw [add_smul, hvCoord_spec x₁, hvCoord_spec x₂, map_add, AddMonoidHom.add_apply]
        · apply (huCoord_uniq (x₁ + x₂) (uCoord x₁ + uCoord x₂) ?_).symm
          rw [← hzmod_smul_eq (uCoord x₁ + uCoord x₂) ((uCoord x₁).val + (uCoord x₂).val) hneg_ζ_0
            (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])]
          rw [add_smul, huCoord_spec x₁, huCoord_spec x₂, map_add, AddMonoidHom.add_apply] }
  have hzmod_smul_A : ∀ (t : ZMod (p ^ e)) (n : ℕ) {w : A},
      (p ^ e) • w = 0 → (n : ZMod (p ^ e)) = t → n • w = t.val • w := by
    intro t n w hw hnt
    have hdvd : ((p ^ e : ℕ) : ℤ) ∣ ((n : ℤ) - (t.val : ℤ)) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      rw [ZMod.natCast_zmod_val, hnt]
    obtain ⟨q, hq⟩ := hdvd
    apply sub_eq_zero.mp
    calc n • w - t.val • w
        = ((n : ℤ) - (t.val : ℤ)) • w := by
            rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]
      _ = (q * ((p ^ e : ℕ) : ℤ)) • w := by rw [hq, mul_comm]
      _ = q • ((p ^ e) • w) := by rw [mul_zsmul, natCast_zsmul]
      _ = 0 := by rw [hw, smul_zero]
  let ι : (ZMod (p ^ e) × ZMod (p ^ e)) →+ A :=
    { toFun := fun st ↦ st.1.val • a + st.2.val • b
      map_zero' := by simp
      map_add' := fun st₁ st₂ ↦ by
        dsimp
        rw [← hzmod_smul_A (st₁.1 + st₂.1) (st₁.1.val + st₂.1.val) ha_pe
          (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])]
        rw [← hzmod_smul_A (st₁.2 + st₂.2) (st₁.2.val + st₂.2.val) hb_pe
          (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])]
        rw [add_smul, add_smul]
        abel }
  have hπ_ι : ∀ st : ZMod (p ^ e) × ZMod (p ^ e), π (ι st) = st := by
    rintro ⟨s, t⟩
    have hB_ba : B b a = -ζ := hB.1.skew a b
    have hB_aa : B a a = 0 := hB.1 a
    have hB_bb : B b b = 0 := hB.1 b
    apply Prod.ext
    · apply (hvCoord_uniq (ι (s, t)) s ?_).symm
      change s.val • ζ = B (s.val • a + t.val • b) b
      rw [B.map_add, AddMonoidHom.add_apply, B.map_nsmul s.val a, B.map_nsmul t.val b,
        AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, hB_bb, smul_zero, add_zero]
    · apply (huCoord_uniq (ι (s, t)) t ?_).symm
      change t.val • (-ζ) = B (s.val • a + t.val • b) a
      rw [B.map_add, AddMonoidHom.add_apply, B.map_nsmul s.val a, B.map_nsmul t.val b,
        AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, hB_aa, smul_zero, zero_add, hB_ba]
  let H_perp : AddSubgroup A := π.ker
  have hmem_H_perp : ∀ y : A, y ∈ H_perp ↔ B y b = 0 ∧ B y a = 0 := by
    intro y
    change π y = 0 ↔ B y b = 0 ∧ B y a = 0
    rw [Prod.ext_iff]
    change vCoord y = 0 ∧ uCoord y = 0 ↔ B y b = 0 ∧ B y a = 0
    constructor
    · rintro ⟨hv, hu⟩
      refine ⟨?_, ?_⟩
      · rw [← hvCoord_spec y, hv, ZMod.val_zero, zero_smul]
      · rw [← huCoord_spec y, hu, ZMod.val_zero, zero_smul]
    · rintro ⟨hyb, hya⟩
      exact ⟨(hvCoord_uniq y 0 (by simp [hyb])).symm,
             (huCoord_uniq y 0 (by simp [hya])).symm⟩
  let splitHom : ((ZMod (p ^ e) × ZMod (p ^ e)) × H_perp) →+ A :=
    { toFun := fun p_pair ↦ ι p_pair.1 + p_pair.2.1
      map_zero' := by simp
      map_add' := fun p₁ p₂ ↦ by
        change ι (p₁.1 + p₂.1) + (p₁.2.1 + p₂.2.1) = (ι p₁.1 + p₁.2.1) + (ι p₂.1 + p₂.2.1)
        rw [map_add]
        abel }
  let splitEquiv : ((ZMod (p ^ e) × ZMod (p ^ e)) × H_perp) ≃+ A :=
    AddEquiv.ofBijective splitHom
      ⟨by
        intro p₁ p₂ h12
        change ι p₁.1 + p₁.2.1 = ι p₂.1 + p₂.2.1 at h12
        have hπ_eq : π (ι p₁.1 + p₁.2.1) = π (ι p₂.1 + p₂.2.1) := congrArg π h12
        have hp1_ker : π p₁.2.1 = 0 := p₁.2.2
        have hp2_ker : π p₂.2.1 = 0 := p₂.2.2
        rw [map_add, map_add, hp1_ker, hp2_ker, add_zero, add_zero, hπ_ι, hπ_ι] at hπ_eq
        rw [hπ_eq] at h12
        have hsub_eq : p₁.2 = p₂.2 := Subtype.ext (add_left_cancel h12)
        exact Prod.ext hπ_eq hsub_eq,
       by
        intro x
        have hx_ker : x - ι (π x) ∈ H_perp := by
          change π (x - ι (π x)) = 0
          rw [map_sub, hπ_ι, sub_self]
        exact ⟨(π x, ⟨x - ι (π x), hx_ker⟩), add_sub_cancel _ _⟩⟩
  have hcard_split : Nat.card A = (p ^ e) ^ 2 * Nat.card H_perp := by
    rw [← Nat.card_congr splitEquiv.toEquiv, Nat.card_prod, Nat.card_prod,
      Nat.card_eq_fintype_card (α := ZMod (p ^ e)), ZMod.card, sq]
  let B_perp : H_perp →+ H_perp →+ RatModInt :=
    { toFun := fun y ↦ (B y.1).comp H_perp.subtype
      map_zero' := by ext w; simp
      map_add' := fun y₁ y₂ ↦ by ext w; simp }
  have hB_perp : IsNondegenerateAlternatingPairing B_perp := by
    refine ⟨fun y ↦ hB.1 y.1, ?_⟩
    intro y hy_all
    apply Subtype.ext
    apply hB.2 y.1
    intro x
    obtain ⟨⟨⟨s, t⟩, w⟩, hsw⟩ := splitEquiv.surjective x
    have hsw' : s.val • a + t.val • b + w.1 = x := hsw
    rw [← hsw', (B y.1).map_add, (B y.1).map_add,
      (B y.1).map_nsmul s.val a, (B y.1).map_nsmul t.val b]
    obtain ⟨hyb, hya⟩ := (hmem_H_perp y.1).mp y.2
    have hyw : B y.1 w.1 = 0 := hy_all w
    rw [hya, hyb, hyw, smul_zero, smul_zero, add_zero, add_zero]
  exact ⟨p ^ e, H_perp, B_perp, hpe_ge_two, hcard_split, hB_perp⟩

/-- **Cassels–Tate Alternating Pairing Squareness Theorem**:
Every finite abelian group `A` admitting a nondegenerate alternating pairing
`B : A →+ A →+ RatModInt` has exact square cardinality `Nat.card A = k ^ 2` (`k > 0`). -/
theorem exists_sq_card_of_nondegenerate_alternating_pairing :
    ∀ (n : ℕ) (A : Type) [AddCommGroup A] [Finite A]
      (B : A →+ A →+ RatModInt),
      IsNondegenerateAlternatingPairing B → Nat.card A = n →
      ∃ k : ℕ, 0 < k ∧ n = k ^ 2 := by
  intro n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  intro A _ _ B hB hn
  have hn_pos : 0 < n := hn ▸ Nat.card_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with rfl | hgt
  · exact ⟨1, Nat.one_pos, by norm_num⟩
  · obtain ⟨m, H_perp, B_perp, hm_ge_two, hcard_split, hB_perp⟩ :=
      exists_hyperbolic_orthogonal_splitting hB (hn ▸ hgt)
    have hH_pos : 0 < Nat.card H_perp := Nat.card_pos
    have hm_sq_gt : 1 < m ^ 2 := by nlinarith
    have hH_lt : Nat.card H_perp < n := by
      rw [← hn, hcard_split]
      exact lt_mul_of_one_lt_left hH_pos hm_sq_gt
    obtain ⟨k₀, hk₀_pos, hk₀_sq⟩ := ih (Nat.card H_perp) hH_lt H_perp B_perp hB_perp rfl
    refine ⟨m * k₀, mul_pos (by omega) hk₀_pos, ?_⟩
    rw [← hn, hcard_split, hk₀_sq, mul_pow]

/-- Direct corollary without the auxiliary induction parameter `n`. -/
theorem card_eq_sq_of_nondegenerate_alternating_pairing {A : Type} [AddCommGroup A] [Finite A]
    {B : A →+ A →+ RatModInt} (hB : IsNondegenerateAlternatingPairing B) :
    ∃ k : ℕ, 0 < k ∧ Nat.card A = k ^ 2 :=
  exists_sq_card_of_nondegenerate_alternating_pairing (Nat.card A) A B hB rfl

/-- Every prime `p` divides `Nat.card A` to an even `p`-adic valuation whenever `A` is a finite
abelian group admitting a nondegenerate alternating pairing into `ℚ / ℤ`. -/
theorem even_padicValNat_card_of_nondegenerate_alternating_pairing
    {A : Type} [AddCommGroup A] [Finite A]
    {B : A →+ A →+ RatModInt} (hB : IsNondegenerateAlternatingPairing B)
    (p : ℕ) [Fact p.Prime] :
    Even (padicValNat p (Nat.card A)) := by
  obtain ⟨k, _, hk⟩ := card_eq_sq_of_nondegenerate_alternating_pairing hB
  rw [hk, padicValNat.pow]
  exact even_two_mul _

/-- Any pairing `B : A →+ A →+ RatModInt` on a finite abelian group `A` whose left kernel is
contained in the divisible subgroup `⋂_{m > 0} m • A` is automatically left-nondegenerate. -/
theorem isLeftNondegenerate_of_ker_le_divisible_of_finite {A : Type*} [AddCommGroup A] [Finite A]
    (B : A →+ A →+ RatModInt)
    (hdiv_ker : ∀ a : A, (∀ b : A, B a b = 0) → ∀ m : ℕ, 0 < m → a ∈ nsmulImageSubgroup A m) :
    IsLeftNondegeneratePairing B := by
  let _ : Fintype A := Fintype.ofFinite A
  intro a ha
  obtain ⟨x, hx⟩ := hdiv_ker a ha (Fintype.card A) Fintype.card_pos
  dsimp only at hx
  rw [← hx]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card

/-- **Squareness of `#Ш(W/ℚ)` Under the Alternating Cassels–Tate Pairing**:
For any elliptic curve `W : WeierstrassCurve ℚ` with `Finite (ellipticTateShafarevich W)` admitting
an alternating Cassels–Tate pairing `B : Ш(W/ℚ) →+ Ш(W/ℚ) →+ ℚ / ℤ` whose left kernel is contained
in the divisible subgroup `⋂_{m > 0} m • Ш(W/ℚ)`, there exists `k > 0` such that
`shaCard W = k ^ 2`, and `Even (padicValNat p (shaCard W))` at every prime `p`. -/
theorem exists_sq_shaCard_of_alternating_casselsTate (W : WeierstrassCurve ℚ)
    [Finite (ellipticTateShafarevich W)]
    (B : ellipticTateShafarevich W →+ ellipticTateShafarevich W →+ RatModInt)
    (halt : IsAlternatingPairing B)
    (hdiv_ker : ∀ a : ellipticTateShafarevich W, (∀ b, B a b = 0) →
      ∀ m : ℕ, 0 < m → a ∈ nsmulImageSubgroup (ellipticTateShafarevich W) m) :
    (∃ k : ℕ, 0 < k ∧ shaCard W = k ^ 2) ∧
      ∀ (p : ℕ) [Fact p.Prime], Even (padicValNat p (shaCard W)) := by
  have hnd : IsNondegenerateAlternatingPairing B :=
    ⟨halt, isLeftNondegenerate_of_ker_le_divisible_of_finite B hdiv_ker⟩
  refine ⟨card_eq_sq_of_nondegenerate_alternating_pairing hnd, ?_⟩
  intro p _
  exact even_padicValNat_card_of_nondegenerate_alternating_pairing hnd p

end AlternatingCasselsTateSquareness

end TruthMines.StrongBsdAndTamagawa

end
