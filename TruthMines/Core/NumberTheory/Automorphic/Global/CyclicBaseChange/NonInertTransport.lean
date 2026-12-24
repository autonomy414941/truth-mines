/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.NonInertOrbital
public import TruthMines.Core.NumberTheory.Automorphic.LocalHaarTransport
public import TruthMines.Core.MeasureTheory.WeilProductTransport
public import TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer

/-! # Non-inert orbital transfer on the actual distinct-place product

Arthur--Clozel I §5. Canonical completed-tensor coordinates and the
actual extension of the automorphism identify the full distinct-place
product with the cyclic block. All place Haar factors, both genuine
centralizers and their Weil quotients are transported exactly. For
semisimple norm and continuous compact tensor tests the equality is
between absolutely convergent orbital integrals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open NumberField Matrix Set _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
section AboveProduct
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbital
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open scoped Matrix.Norms.Operator TensorProduct Classical
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

local instance (n : ℕ) (w : Place E) : SecondCountableTopology (PlaceGL n w) :=
  generalLinearGroup_secondCountable n
local instance (n : ℕ) (w : Place E) : LocallyCompactSpace (PlaceGL n w) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) w.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → w.Completion))
  exact inferInstanceAs (LocallyCompactSpace (Matrix (Fin n) (Fin n) w.Completion)ˣ)

/-- The genuine GL product indexed by all places over v, with each
native completion retained rather than replacing them by a common model. -/
abbrev AboveGL (v : Place F) (n : ℕ) := ∀ z : Place.Above (algebraMap F E) v, PlaceGL n z.val

variable (σ : Gal(E/F)) (n m : ℕ) (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v) (hσ : Subgroup.zpowers σ = ⊤)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w)

def aboveReturnTransport : AboveGL (E:=E) v n ≃ₜ* (Fin (m+1) → PlaceGL n w) :=
  let b := returnBlockPlaces σ m v w hw hσ hfix hno
  let e := (Homeomorph.piCongrLeft (Y := fun z : Place.Above (algebraMap F E) v => PlaceGL n z.val) b).symm.trans
    (Homeomorph.piCongrRight fun i => (placeGLTransport (σ^i.val).toRingEquiv (v := (b i).val) (w:=w) rfl n).toHomeomorph)
  { toMulEquiv := { toEquiv := e.toEquiv,
                    map_mul' := by
                      intro x y
                      funext i
                      exact map_mul (placeGLTransport (σ^i.val).toRingEquiv
                        (v:=(b i).val) (w:=w) rfl n) (x (b i)) (y (b i)) }
    continuous_toFun := e.continuous_toFun
    continuous_invFun := e.continuous_invFun }

@[simp] theorem aboveReturnTransport_apply (x : AboveGL (E:=E) v n) (i : Fin (m+1)) :
    aboveReturnTransport σ n m v w hw hσ hfix hno x i =
      placeGLTransport (σ^i.val).toRingEquiv rfl n (x (returnBlockPlaces σ m v w hw hσ hfix hno i)) := rfl

theorem aboveReturnTransport_measurePreserving
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    MeasurePreserving (aboveReturnTransport σ n m v w hw hσ hfix hno)
      (Measure.pi fun z : Place.Above (algebraMap F E) v => placeGLHaar n μC z.val)
      (Measure.pi fun _ : Fin (m+1) => placeGLHaar n μC w) := by
  let b := returnBlockPlaces σ m v w hw hσ hfix hno
  let : ∀ z : Place.Above (algebraMap F E) v, (placeGLHaar n μC z.val).IsHaarMeasure :=
    fun z => placeGLHaar_isHaar n μC z.val
  let : (placeGLHaar n μC w).IsHaarMeasure := placeGLHaar_isHaar n μC w
  have h₁ := (measurePreserving_piCongrLeft
    (fun z : Place.Above (algebraMap F E) v => placeGLHaar n μC z.val) b).symm
  have h₂ := measurePreserving_pi (fun i : Fin (m+1) => placeGLHaar n μC (b i).val)
    (fun _ : Fin (m+1) => placeGLHaar n μC w)
    (fun i => (show MeasurePreserving (placeGLTransport (σ^i.val).toRingEquiv (v := (b i).val) (w:=w) rfl n)
        (placeGLHaar n μC (b i).val) (placeGLHaar n μC w) from
      ⟨(placeGLTransport (σ^i.val).toRingEquiv rfl n).continuous.measurable,
        map_placeGLHaar_placeGLTransport (σ^i.val).toRingEquiv rfl n μC⟩))
  exact h₂.comp h₁

attribute [local instance] Place.Above.algebra Place.Above.finite

/-- The canonical completed tensor product matrix group, without a
coordinate choice, decomposes into the distinct local matrix groups. -/
def tensorAboveGLEquiv (n : ℕ) (v : Place F) :
    GeneralLinearGroup (Fin n) (v.Completion ⊗[F] E) ≃* AboveGL (E:=E) v n :=
  ((Units.mapEquiv (Place.tensorEquiv E v).toRingEquiv.mapMatrix.toMulEquiv).trans
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv)).trans MulEquiv.piUnits

theorem aboveReturnTransport_tensor (x : GeneralLinearGroup (Fin n) (v.Completion ⊗[F] E)) :
    aboveReturnTransport σ n m v w hw hσ hfix hno (tensorAboveGLEquiv n v x) =
      returnBlockTensorGLEquiv σ n m v w hw hσ hfix hno x := by
  funext i
  apply Units.ext
  ext j k
  rfl

/-- The actual Galois coefficient automorphism on the complete local
matrix group over the base place, expressed in canonical distinct places. -/
def aboveGalois (σ : Gal(E/F)) (n : ℕ) (v : Place F) : MulAut (AboveGL (E:=E) v n) :=
  ((tensorAboveGLEquiv n v).symm.trans (TensorNorm.tensorMatrixAut F E v.Completion σ n)).trans
    (tensorAboveGLEquiv n v)

theorem aboveReturnTransport_galois (x : AboveGL (E:=E) v n) :
    aboveReturnTransport σ n m v w hw hσ hfix hno (aboveGalois σ n v x) =
      cycleShift m (placeGalois (σ^(m+1)) n w hfix) (aboveReturnTransport σ n m v w hw hσ hfix hno x) := by
  obtain ⟨a,rfl⟩ := (tensorAboveGLEquiv (E:=E) n v).surjective x
  have he : aboveGalois σ n v (tensorAboveGLEquiv n v a) =
    tensorAboveGLEquiv n v (TensorNorm.tensorMatrixAut F E v.Completion σ n a) := by
    simp [aboveGalois]
  rw [he,aboveReturnTransport_tensor,aboveReturnTransport_tensor]
  exact returnBlockTensorGLEquiv_galois σ n m v w hw hσ hfix hno a

def aboveEval (n : ℕ) (v : Place F) : AdelicGL n E →* AboveGL (E:=E) v n where
  toFun a z := adelicGLEval n z.val a
  map_one' := by funext z; simp
  map_mul' a b := by funext z; simp

theorem aboveReturnTransport_eval (a : AdelicGL n E) :
    aboveReturnTransport σ n m v w hw hσ hfix hno (aboveEval n v a) =
      returnBlockEval σ n m w a := by
  funext i
  rw [aboveReturnTransport_apply,returnBlockEval_component]
  rfl

include σ m w hw hσ hfix hno in
theorem aboveEval_surjective :
    Function.Surjective (aboveEval (E:=E) n v) := by
  intro x
  obtain ⟨a,ha⟩ := returnBlockEval_surjective σ n m w hno
    (aboveReturnTransport σ n m v w hw hσ hfix hno x)
  exact ⟨a,(aboveReturnTransport σ n m v w hw hσ hfix hno).injective
    ((aboveReturnTransport_eval σ n m v w hw hσ hfix hno a).trans ha)⟩

include m w hw hσ hfix hno in
theorem aboveEval_galois (a : AdelicGL n E) :
    aboveEval n v (adelicGalois n σ a) = aboveGalois σ n v (aboveEval n v a) := by
  apply (aboveReturnTransport σ n m v w hw hσ hfix hno).injective
  rw [aboveReturnTransport_eval,aboveReturnTransport_galois,aboveReturnTransport_eval,
    returnBlockEval_galois σ n m w hfix]


section AboveOrbital
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.SemisimpleOrbital
open Polynomial
open scoped ENNReal

/-- The actual centralizer in the distinct-place product. -/
def aboveCentralizer (σ : Gal(E/F)) (n : ℕ) (v : Place F) (a : AboveGL (E:=E) v n) :
    Subgroup (AboveGL (E:=E) v n) := fixedGroup (MulAut.conj a * aboveGalois σ n v)

omit [FiniteDimensional F E] [IsGalois F E] in
theorem aboveCentralizer_mem_iff (a g : AboveGL (E:=E) v n) :
    g ∈ aboveCentralizer σ n v a ↔ a * aboveGalois σ n v g = g*a := by
  change a * aboveGalois σ n v g * a⁻¹ = g ↔ _
  exact mul_inv_eq_iff_eq_mul

theorem aboveCentralizer_transport (a g : AboveGL (E:=E) v n) :
    g ∈ aboveCentralizer σ n v a ↔ aboveReturnTransport σ n m v w hw hσ hfix hno g ∈
      cycleCentralizer m (placeGalois (σ^(m+1)) n w hfix)
        (aboveReturnTransport σ n m v w hw hσ hfix hno a) := by
  rw [aboveCentralizer_mem_iff]
  let T := aboveReturnTransport σ n m v w hw hσ hfix hno
  let τ := placeGalois (σ^(m+1)) n w hfix
  change a * aboveGalois σ n v g = g*a ↔
    T a * cycleShift m τ (T g) * (T a)⁻¹ = T g
  rw [mul_inv_eq_iff_eq_mul,← aboveReturnTransport_galois σ n m v w hw hσ hfix hno,
    ← map_mul,← map_mul]
  exact T.injective.eq_iff.symm

include m w hw hσ hfix hno in
theorem aboveCentralizer_closed (a : AboveGL (E:=E) v n) :
    IsClosed (aboveCentralizer σ n v a : Set (AboveGL (E:=E) v n)) := by
  have he : (aboveCentralizer σ n v a : Set (AboveGL (E:=E) v n)) =
      aboveReturnTransport σ n m v w hw hσ hfix hno ⁻¹'
        (cycleCentralizer m (placeGalois (σ^(m+1)) n w hfix)
          (aboveReturnTransport σ n m v w hw hσ hfix hno a) : Set _) :=
    Set.ext fun g => aboveCentralizer_transport σ n m v w hw hσ hfix hno a g
  rw [he]
  exact (cycleCentralizer_closed m _ (continuous_placeGalois_actual _ n w hfix) _).preimage
    (aboveReturnTransport σ n m v w hw hσ hfix hno).continuous

/-- Orbital functions on the true distinct-place group; each local test
lives on its own completion. -/
def aboveOrbitalFunction (a : AboveGL (E:=E) v n)
    (f : ∀ z : Place.Above (algebraMap F E) v, PlaceGL n z.val → ℂ) :
    AboveGL (E:=E) v n ⧸ aboveCentralizer σ n v a → ℂ :=
  descend _ (fun x => ∏ z, f z ((x⁻¹*a*aboveGalois σ n v x) z)) (by
    intro u x
    have hu := (aboveCentralizer_mem_iff σ n v a u.val).mp u.property
    have hh : (u.val*x)⁻¹*a*aboveGalois σ n v (u.val*x) =
        x⁻¹*a*aboveGalois σ n v x := by
      rw [_root_.mul_inv_rev,map_mul]
      calc
        _ = x⁻¹*u.val⁻¹*(a*aboveGalois σ n v u.val)*aboveGalois σ n v x := by group
        _ = _ := by rw [hu]; group
    rw [hh])

/-- The transferred individual tests, with the actual completion
homeomorphisms, not a single repeated test. -/
def transportedTest (f : ∀ z : Place.Above (algebraMap F E) v, PlaceGL n z.val → ℂ)
    : Fin (m+1) → PlaceGL n w → ℂ :=
  fun i x => f (returnBlockPlaces σ m v w hw hσ hfix hno i)
    ((placeGLTransport (σ^i.val).toRingEquiv rfl n).symm x)

theorem aboveOrbitalFunction_transport (a : AboveGL (E:=E) v n)
    (f : ∀ z : Place.Above (algebraMap F E) v, PlaceGL n z.val → ℂ) :
    aboveOrbitalFunction σ n v a f =
      cycleOrbitalFunction m (placeGalois (σ^(m+1)) n w hfix)
        (aboveReturnTransport σ n m v w hw hσ hfix hno a)
        (transportedTest σ n m v w hw hσ hfix hno f) ∘
        quotientTransport (aboveReturnTransport σ n m v w hw hσ hfix hno)
          (aboveCentralizer_transport σ n m v w hw hσ hfix hno a) := by
  let T := aboveReturnTransport σ n m v w hw hσ hfix hno
  let b := returnBlockPlaces σ m v w hw hσ hfix hno
  let τ := placeGalois (σ^(m+1)) n w hfix
  obtain ⟨a₀,rfl⟩ := aboveEval_surjective σ n m v w hw hσ hfix hno a
  funext q
  obtain ⟨x,hx⟩ := inverseCoset_surj (aboveCentralizer σ n v (aboveEval n v a₀)) q
  obtain ⟨g,rfl⟩ := aboveEval_surjective σ n m v w hw hσ hfix hno x
  rw [←hx]
  simp only [aboveOrbitalFunction,descend_inverseCoset,Function.comp_apply,
    quotientTransport_inverseCoset,cycleOrbitalFunction]
  have hGlob : (aboveEval n v g)⁻¹*aboveEval n v a₀*aboveGalois σ n v (aboveEval n v g) =
      aboveEval n v (g⁻¹*a₀*adelicGalois n σ g) := by
    rw [← aboveEval_galois σ n m v w hw hσ hfix hno,←map_inv,←map_mul,←map_mul]
  have hOrb : cycleOrbitalPoint m τ (T (aboveEval n v a₀)) (T (aboveEval n v g)) =
      T ((aboveEval n v g)⁻¹*aboveEval n v a₀*aboveGalois σ n v (aboveEval n v g)) := by
    rw [hGlob,aboveReturnTransport_eval,aboveReturnTransport_eval,aboveReturnTransport_eval]
    exact (returnBlockEval_twistedOrbitalPoint σ n m w hfix a₀ g).symm
  change (∏ z, f z (((aboveEval n v g)⁻¹*aboveEval n v a₀*
    aboveGalois σ n v (aboveEval n v g)) z)) =
    ∏ i, transportedTest σ n m v w hw hσ hfix hno f i
      (cycleOrbitalPoint m τ (T (aboveEval n v a₀)) (T (aboveEval n v g)) i)
  rw [hOrb]
  symm
  apply Fintype.prod_equiv b
  intro i
  let E₀ := placeGLTransport (σ^i.val).toRingEquiv (v:=(b i).val) (w:=w) rfl n
  change f (b i) (E₀.symm (E₀ (((aboveEval n v g)⁻¹*aboveEval n v a₀*aboveGalois σ n v (aboveEval n v g)) (b i)))) = _
  exact congrArg (f (b i)) (E₀.symm_apply_apply _)

/-- Actual centralizer Haar obtained by transporting the one-component
normalization through both exact centralizer isomorphisms. -/
def aboveCentralizerMeasure (a : AboveGL (E:=E) v n)
    (η : Measure (chainCentralizer m (placeGalois (σ^(m+1)) n w hfix)
      (aboveReturnTransport σ n m v w hw hσ hfix hno a))) :
    Measure (aboveCentralizer σ n v a) :=
  (cycleCentralizerMeasure m (placeGalois (σ^(m+1)) n w hfix)
    (aboveReturnTransport σ n m v w hw hσ hfix hno a) η).map
    (restrictedTransport (aboveReturnTransport σ n m v w hw hσ hfix hno)
      (aboveCentralizer_transport σ n m v w hw hσ hfix hno a)).symm

theorem aboveCentralizerMeasure_haar (a : AboveGL (E:=E) v n)
    (η : Measure (chainCentralizer m (placeGalois (σ^(m+1)) n w hfix)
      (aboveReturnTransport σ n m v w hw hσ hfix hno a))) [η.IsHaarMeasure] :
    (aboveCentralizerMeasure σ n m v w hw hσ hfix hno a η).IsHaarMeasure := by
  unfold aboveCentralizerMeasure
  exact (restrictedTransport _ _).symm.isHaarMeasure_map _

theorem aboveCentralizerMeasure_right (a : AboveGL (E:=E) v n)
    (η : Measure (chainCentralizer m (placeGalois (σ^(m+1)) n w hfix)
      (aboveReturnTransport σ n m v w hw hσ hfix hno a))) [η.IsMulRightInvariant] :
    (aboveCentralizerMeasure σ n m v w hw hσ hfix hno a η).IsMulRightInvariant := by
  let e := restrictedTransport (aboveReturnTransport σ n m v w hw hσ hfix hno)
    (aboveCentralizer_transport σ n m v w hw hσ hfix hno a)
  let ν := cycleCentralizerMeasure m (placeGalois (σ^(m+1)) n w hfix)
    (aboveReturnTransport σ n m v w hw hσ hfix hno a) η
  let : ν.IsMulRightInvariant := inferInstanceAs
    ((cycleCentralizerMeasure m (placeGalois (σ^(m+1)) n w hfix)
      (aboveReturnTransport σ n m v w hw hσ hfix hno a) η).IsMulRightInvariant)
  exact UnramifiedUnit.map_isMulRightInvariant e.symm ν


/-- A regular return norm makes the actual return centralizer commutative.
Consequently every Haar on it is right invariant; no bi-invariance
hypothesis is needed in the regular transfer theorem. -/
theorem regularReturnCentralizer_haar_rightInvariant (a : AdelicGL n E)
    (η : Measure (chainCentralizer m (placeGalois (σ^(m+1)) n w hfix)
      (aboveReturnTransport σ n m v w hw hσ hfix hno (aboveEval n v a))))
    [η.IsHaarMeasure]
    (hreg : (twistedNorm (placeGalois (σ^(m+1)) n w hfix)
      (orderOf (σ^(m+1)))
        (adelicGLEval n w (twistedNorm (adelicGalois n σ) (m+1) a))).val.charpoly.Separable) :
    IsMulRightInvariant η := by
  let T := aboveReturnTransport σ n m v w hw hσ hfix hno
  let δ := T (aboveEval n v a)
  let τ := placeGalois (σ^(m+1)) n w hfix
  let r := orderOf (σ^(m+1))
  let N := twistedNorm τ r (chainNorm m δ)
  let C := chainCentralizer m τ δ
  have hr : N.val.charpoly.Separable := by
    change (twistedNorm τ r (chainNorm m (T (aboveEval n v a)))).val.charpoly.Separable
    rw [aboveReturnTransport_eval σ n m v w hw hσ hfix hno,
      returnBlockEval_chainNorm]
    exact hreg
  let D : MulAction.stabilizer Gal(E/F) w := ⟨σ^(m+1),(Place.smul_eq_iff ..).mpr hfix⟩
  let := Place.mapAlgebra (algebraMap F E) hw
  let : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite _ hw
  let θ := Place.stabilizerEquiv hw D
  have hθ : glCoefficients n θ = τ :=
    completionCoefficients_eq_placeGalois hw D n
  have hC : twistedCentralizer θ n (chainNorm m δ) = C := by
    rw [twistedCentralizer_eq_fixedGroup]
    change fixedGroup (MulAut.conj (chainNorm m δ) * glCoefficients n θ) =
      fixedGroup (MulAut.conj (chainNorm m δ) * τ)
    rw [hθ]
  have hN : cyclicNorm θ n (chainNorm m δ) = N := by
    change cyclicNorm (Place.stabilizerEquiv hw D) n (chainNorm m δ) = _
    rw [completionCyclicNorm_eq_placeNorm hw D, ← Subgroup.orderOf_coe D]
  have hmem (g : C) : Commute g.val N := by
    have hg : g.val ∈ twistedCentralizer θ n (chainNorm m δ) := by
      rw [hC]
      exact g.property
    have he := twistedCentralizer_le_normCentralizer (σ := θ) (chainNorm m δ) hg
    rw [hN] at he
    exact Subgroup.mem_centralizer_singleton_iff.mp he
  have hcomm (g h : C) : g*h = h*g := by
    apply Subtype.ext
    apply Units.ext
    exact (TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer.commute_matrix_of_charpoly_separable
      N.val g.val.val h.val.val hr
      (congrArg Units.val (hmem g).eq) (congrArg Units.val (hmem h).eq)).eq
  let : CommGroup C := { (inferInstance : Group C) with mul_comm := hcomm }
  exact IsMulLeftInvariant.isMulRightInvariant

/-- The actual local orbital-integral identity at all above-place
factors, with standard factor Haar measures and the canonical
centralizer normalization. Semisimplicity gives convergence. -/
theorem integral_aboveOrbitalCompact (a : AdelicGL n E)
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure]
    (η : Measure (chainCentralizer m (placeGalois (σ^(m+1)) n w hfix)
      (aboveReturnTransport σ n m v w hw hσ hfix hno (aboveEval n v a))))
    [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (P : w.Completion[X]) (hP : P.Separable)
    (hsemi : aeval (twistedNorm (placeGalois (σ^(m+1)) n w hfix)
      (orderOf (σ^(m+1)))
        (adelicGLEval n w (twistedNorm (adelicGalois n σ) (m+1) a))).val P = 0)
    (f : ∀ z : Place.Above (algebraMap F E) v, PlaceGL n z.val → ℂ)
    (hf : ∀ z, Continuous (f z)) (hfs : ∀ z, HasCompactSupport (f z)) :
    let T := aboveReturnTransport σ n m v w hw hσ hfix hno
    let α := aboveEval n v a
    let τ := placeGalois (σ^(m+1)) n w hfix
    let δ := T α
    let ht := continuous_placeGalois_actual (σ^(m+1)) n w hfix
    let μ := placeGLHaar n μC w
    let μA := Measure.pi fun z : Place.Above (algebraMap F E) v => placeGLHaar n μC z.val
    let ηA := aboveCentralizerMeasure σ n m v w hw hσ hfix hno α η
    let _ : ηA.IsHaarMeasure := aboveCentralizerMeasure_haar σ n m v w hw hσ hfix hno α η
    let _ : ηA.IsMulRightInvariant := aboveCentralizerMeasure_right σ n m v w hw hσ hfix hno α η
    let QA := quotientMeasureLCSC (aboveCentralizer σ n v α) μA ηA
      (aboveCentralizer_closed σ n m v w hw hσ hfix hno α)
    let QC := quotientMeasureLCSC (chainCentralizer m τ δ) μ η
      (chainCentralizer_closed m τ ht δ)
    let fT := transportedTest σ n m v w hw hσ hfix hno f
    Integrable (aboveOrbitalFunction σ n v α f) QA ∧
      Integrable (chainOrbitalComplex m τ δ μ fT) QC ∧
      (∫ q, aboveOrbitalFunction σ n v α f q ∂QA) =
      ∫ q, chainOrbitalComplex m τ δ μ fT q ∂QC := by
  intro T α τ δ ht μ μA ηA _ _ QA QC fT
  let : ∀ z : Place.Above (algebraMap F E) v, (placeGLHaar n μC z.val).IsHaarMeasure :=
    fun z => placeGLHaar_isHaar n μC z.val
  let : μ.IsHaarMeasure := placeGLHaar_isHaar n μC w
  let : μA.IsHaarMeasure := inferInstanceAs ((Measure.pi fun z : Place.Above (algebraMap F E) v =>
    placeGLHaar n μC z.val).IsHaarMeasure)
  let H := aboveCentralizer σ n v α
  let H' := cycleCentralizer m τ δ
  let hH := aboveCentralizer_closed σ n m v w hw hσ hfix hno α
  let hH' := cycleCentralizer_closed m τ ht δ
  let he := aboveCentralizer_transport σ n m v w hw hσ hfix hno α
  let eH := restrictedTransport T he
  let η' := cycleCentralizerMeasure m τ δ η
  let Q' := quotientMeasureLCSC H' (Measure.pi fun _ : Fin (m+1) => μ) η' hH'
  have hη : MeasurePreserving eH ηA η' := by
    let M := eH.toHomeomorph.toMeasurableEquiv
    have hM : MeasurePreserving M.symm η' ηA := ⟨M.symm.measurable,rfl⟩
    exact hM.symm
  let qT := quotientTransport T he
  have hQ : MeasurePreserving qT QA Q' := by
    refine ⟨measurable_quotientTransport T he,?_⟩
    exact map_quotientMeasureLCSC_transport T he hH hH' μA _ ηA η'
      (aboveReturnTransport_measurePreserving σ n m v w hw hσ hfix hno μC) hη
  have hfT (i : Fin (m+1)) : Continuous (fT i) :=
    (hf _).comp (placeGLTransport (σ^i.val).toRingEquiv rfl n).symm.continuous
  have hfsT (i : Fin (m+1)) : HasCompactSupport (fT i) := by
    let Ti := placeGLTransport (σ^i.val).toRingEquiv (v:=(returnBlockPlaces σ m v w hw hσ hfix hno i).val) (w:=w) rfl n
    apply HasCompactSupport.of_support_subset_isCompact
      (Ti.symm.toHomeomorph.isClosedEmbedding.isCompact_preimage (hfs (returnBlockPlaces σ m v w hw hσ hfix hno i)))
    intro x hx
    exact subset_tsupport _ hx
  have hp : aeval (twistedNorm τ (orderOf (σ^(m+1))) (chainNorm m δ)).val P = 0 := by
    change aeval (twistedNorm τ (orderOf (σ^(m+1))) (chainNorm m (T (aboveEval n v a)))).val P = 0
    rw [aboveReturnTransport_eval σ n m v w hw hσ hfix hno,
      returnBlockEval_chainNorm]
    exact hsemi
  have hc := isClosed_placeTwistedOrbit (σ^(m+1)) n v w hw hfix (chainNorm m δ) P hP hp
  have hred := integral_cycleOrbitalCompact m τ ht δ hc μ η fT hfT hfsT
  have hI' : Integrable (cycleOrbitalFunction m τ δ fT) Q' := hred.1
  have heF : aboveOrbitalFunction σ n v α f = (cycleOrbitalFunction m τ δ fT) ∘ qT :=
    aboveOrbitalFunction_transport σ n m v w hw hσ hfix hno α f
  refine ⟨?_,hred.2.1,?_⟩
  · rw [heF]
    exact hQ.integrable_comp_of_integrable hI'
  · rw [heF]
    calc
      _ = ∫ q, cycleOrbitalFunction m τ δ fT q ∂Q' := by
        rw [← hQ.map_eq]
        exact (integral_map hQ.measurable.aemeasurable
          (hQ.map_eq.symm ▸ hI'.aestronglyMeasurable)).symm
      _ = _ := hred.2.2

/-- Complete regular semisimple transfer with any chosen left Haar on
the actual return centralizer; right invariance is derived. -/
theorem integral_aboveOrbitalCompact_regular (a : AdelicGL n E)
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure]
    (η : Measure (chainCentralizer m (placeGalois (σ^(m+1)) n w hfix)
      (aboveReturnTransport σ n m v w hw hσ hfix hno (aboveEval n v a))))
    [η.IsHaarMeasure]
    (hreg : (twistedNorm (placeGalois (σ^(m+1)) n w hfix)
      (orderOf (σ^(m+1)))
        (adelicGLEval n w (twistedNorm (adelicGalois n σ) (m+1) a))).val.charpoly.Separable)
    (f : ∀ z : Place.Above (algebraMap F E) v, PlaceGL n z.val → ℂ)
    (hf : ∀ z, Continuous (f z)) (hfs : ∀ z, HasCompactSupport (f z)) :
    let T := aboveReturnTransport σ n m v w hw hσ hfix hno
    let α := aboveEval n v a
    let τ := placeGalois (σ^(m+1)) n w hfix
    let δ := T α
    let ht := continuous_placeGalois_actual (σ^(m+1)) n w hfix
    let μ := placeGLHaar n μC w
    let μA := Measure.pi fun z : Place.Above (algebraMap F E) v => placeGLHaar n μC z.val
    let _ : η.IsMulRightInvariant := regularReturnCentralizer_haar_rightInvariant
      σ n m v w hw hσ hfix hno a η hreg
    let ηA := aboveCentralizerMeasure σ n m v w hw hσ hfix hno α η
    let _ : ηA.IsHaarMeasure := aboveCentralizerMeasure_haar σ n m v w hw hσ hfix hno α η
    let _ : ηA.IsMulRightInvariant := aboveCentralizerMeasure_right σ n m v w hw hσ hfix hno α η
    let QA := quotientMeasureLCSC (aboveCentralizer σ n v α) μA ηA
      (aboveCentralizer_closed σ n m v w hw hσ hfix hno α)
    let QC := quotientMeasureLCSC (chainCentralizer m τ δ) μ η
      (chainCentralizer_closed m τ ht δ)
    let fT := transportedTest σ n m v w hw hσ hfix hno f
    Integrable (aboveOrbitalFunction σ n v α f) QA ∧
      Integrable (chainOrbitalComplex m τ δ μ fT) QC ∧
      (∫ q, aboveOrbitalFunction σ n v α f q ∂QA) =
      ∫ q, chainOrbitalComplex m τ δ μ fT q ∂QC := by
  let : η.IsMulRightInvariant := regularReturnCentralizer_haar_rightInvariant
    σ n m v w hw hσ hfix hno a η hreg
  exact integral_aboveOrbitalCompact σ n m v w hw hσ hfix hno a μC η _ hreg
    (Matrix.aeval_self_charpoly _) f hf hfs


end AboveOrbital

end AboveProduct

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
