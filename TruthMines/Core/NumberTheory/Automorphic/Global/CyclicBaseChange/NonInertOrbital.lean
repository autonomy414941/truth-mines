/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbitalConvergence
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.CompletionEllipticNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ScalarMatrixNorm
public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure
public import TruthMines.Core.NumberTheory.Arith.Thesis.Local

/-! # Orbital reduction at non-inert places

Arthur--Clozel I §5, pp.48--50. The actual cyclic first-return block
exhausts the places above one base place. The existing completed tensor
algebra decomposition, reindexed and transported by local field maps,
carries the real coefficient action to the cyclic shift. The product
orbital integral identity applies directly in these coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

open NumberField Matrix Polynomial _root_.MeasureTheory _root_.MeasureTheory.Measure Function Set
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbital
open TruthMines.Core.NumberTheory.Automorphic.Shintani

open NumberField Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
variable {F E : Type*} [Field F] [Field E] [NumberField E] [Algebra F E]

/-- All components of an actual return block of places, transported
to the same completion by the actual global coefficient action. -/
def returnBlockEval (σ : Gal(E/F)) (n m : ℕ) (w : Place E) :
    AdelicGL n E →* (Fin (m+1) → PlaceGL n w) where
  toFun g := fun i => adelicGLEval n w (adelicGalois n (σ^i.val) g)
  map_one' := by funext i; simp
  map_mul' g h := by funext i; simp

theorem returnBlockEval_component (σ : Gal(E/F)) (n m : ℕ) (w : Place E)
    (g : AdelicGL n E) (i : Fin (m+1)) :
    returnBlockEval σ n m w g i =
      GeneralLinearGroup.map (Place.map (σ^i.val).toRingHom rfl)
        (adelicGLEval n (w.comap (σ^i.val).toRingHom) g) :=
  adelicGalois_eval _ _ _ _

/-- This is exactly the genuine Galois action in the coordinates
of AC I §5: cyclic shift, and the actual local return automorphism. -/
theorem returnBlockEval_galois (σ : Gal(E/F)) (n m : ℕ) (w : Place E)
    (hfix : w.comap (σ^(m+1)).toRingHom = w) (g : AdelicGL n E) :
    returnBlockEval σ n m w (adelicGalois n σ g) =
      cycleShift m (placeGalois (σ^(m+1)) n w hfix) (returnBlockEval σ n m w g) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [cycleShift_last]
    change adelicGLEval n w (adelicGalois n (σ^m) (adelicGalois n σ g)) =
      placeGalois (σ^(m+1)) n w hfix (adelicGLEval n w (adelicGalois n (σ^0) g))
    rw [pow_zero,map_one,MulAut.one_apply,← MulAut.mul_apply,← map_mul,← pow_succ]
    apply Units.ext
    ext k l
    exact Adele.mapRing_apply_of (σ^(m+1)).toRingHom hfix (g k l)
  · rw [cycleShift_castSucc]
    change adelicGLEval n w (adelicGalois n (σ^j.val) (adelicGalois n σ g)) =
      adelicGLEval n w (adelicGalois n (σ^(j.val+1)) g)
    rw [← MulAut.mul_apply,← map_mul,← pow_succ]

/-- The actual twisted orbit is taken to the cyclic-product twisted
orbit on the completion matrices themselves. -/
theorem returnBlockEval_twistedOrbitalPoint (σ : Gal(E/F)) (n m : ℕ) (w : Place E)
    (hfix : w.comap (σ^(m+1)).toRingHom = w) (a g : AdelicGL n E) :
    returnBlockEval σ n m w (g⁻¹*a*adelicGalois n σ g) =
      cycleOrbitalPoint m (placeGalois (σ^(m+1)) n w hfix)
        (returnBlockEval σ n m w a) (returnBlockEval σ n m w g) := by
  simp only [map_mul,map_inv,returnBlockEval_galois σ n m w hfix,cycleOrbitalPoint]

/-- The block product used in the reduction is the existing evaluated
ordered global norm for the first return block. -/
theorem returnBlockEval_chainNorm (σ : Gal(E/F)) (n m : ℕ) (w : Place E)
    (g : AdelicGL n E) :
    chainNorm m (returnBlockEval σ n m w g) =
      adelicGLEval n w (twistedNorm (adelicGalois n σ) (m+1) g) := by
  have hprod : ∀ k : ℕ, ∀ x : Fin (k+1) → PlaceGL n w,
      chainNorm k x = (List.ofFn x).prod := by
    intro k
    induction k with
    | zero => intro x; simp [chainNorm,List.ofFn_succ]
    | succ k ih =>
      intro x
      rw [chainNorm,ih]
      conv_rhs => rw [List.ofFn_succ]
      rfl
  rw [hprod,adelicGLEval_twistedNorm]
  have he : List.ofFn (returnBlockEval σ n m w g) =
      (List.range (m+1)).map (fun j =>
        GeneralLinearGroup.map (Place.map (σ^j).toRingHom rfl)
          (adelicGLEval n (w.comap (σ^j).toRingHom) g)) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      rw [List.getElem_ofFn,List.getElem_map]
      change returnBlockEval σ n m w g ⟨i,by simpa using hi₁⟩ =
        (fun j : ℕ => GeneralLinearGroup.map (Place.map (σ^j).toRingHom rfl)
          (adelicGLEval n (w.comap (σ^j).toRingHom) g)) ((List.range (m+1))[i]'(by simpa using hi₂))
      rw [List.getElem_range]
      exact returnBlockEval_component σ n m w g _
  rw [he]

/-- The points of a positive first-return block are pairwise distinct. -/
theorem returnBlock_places_injective (σ : Gal(E/F)) (m : ℕ) (w : Place E)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w) :
    Function.Injective (fun i : Fin (m+1) => w.comap (σ^i.val).toRingHom) := by
  have hneq (i j : Fin (m+1)) (hij : i.val < j.val) :
      w.comap (σ^i.val).toRingHom ≠ w.comap (σ^j.val).toRingHom := by
    intro h
    have hp : σ^j.val * (σ^i.val)⁻¹ = σ^(j.val-i.val) := by
      calc
        _ = (σ^(j.val-i.val)*σ^i.val)*(σ^i.val)⁻¹ := by rw [← pow_add,Nat.sub_add_cancel hij.le]
        _ = _ := by group
    have hh := congrArg (fun v : Place E => v.comap ((σ^i.val)⁻¹).toRingHom) h
    have h1 : (σ^i.val).toRingHom.comp ((σ^i.val)⁻¹).toRingHom = RingHom.id E := by
      ext x
      change (σ^i.val) ((σ^i.val).symm x) = x
      exact (σ^i.val).apply_symm_apply x
    have h2 : (σ^j.val).toRingHom.comp ((σ^i.val)⁻¹).toRingHom =
      (σ^(j.val-i.val)).toRingHom := congrArg (fun e : Gal(E/F) => e.toRingHom) hp
    rw [← Place.comap_comp,← Place.comap_comp,h1,h2,Place.comap_id] at hh
    exact hno (j.val-i.val) (Nat.sub_pos_of_lt hij)
      ((Nat.sub_le _ _).trans_lt j.isLt) hh.symm
  intro i j h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hi|hj
  · exact hneq i j hi h
  · exact hneq j i hj h.symm

/-- The return-block map has every genuine product of completion
matrices as its image. Use the existing one-place embeddings and
actual completion field isomorphisms, not a formal tuple space. -/
theorem returnBlockEval_surjective (σ : Gal(E/F)) (n m : ℕ) (w : Place E)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w) :
    Function.Surjective (returnBlockEval σ n m w) := by
  let H := (returnBlockEval σ n m w).range
  have hDistinct := returnBlock_places_injective σ m w hno
  have hsingle (i : Fin (m+1)) (a : PlaceGL n w) : Pi.mulSingle i a ∈ H := by
    let e := Place.mapEquiv (σ^i.val).toRingEquiv (w:=w) rfl
    let x := GeneralLinearGroup.map e.symm.toRingHom a
    refine ⟨placeGLEmbed n (w.comap (σ^i.val).toRingHom) x,?_⟩
    funext j
    rw [returnBlockEval_component]
    by_cases hji : j=i
    · subst j
      rw [adelicGLEval_placeGLEmbed_same,Pi.mulSingle_eq_same]
      apply Units.ext
      ext k l
      exact e.apply_symm_apply (a k l)
    · rw [adelicGLEval_placeGLEmbed_ne n (fun h => hji (hDistinct h)),map_one,
        Pi.mulSingle_eq_of_ne hji]
  intro a
  have hpartial (s : Finset (Fin (m+1))) :
      (fun i => if i∈s then a i else 1) ∈ H := by
    induction s using Finset.induction_on with
    | empty =>
      have he : (fun i : Fin (m+1) => if i ∈ (∅ : Finset (Fin (m+1))) then a i else 1) =
          (1 : Fin (m+1) → PlaceGL n w) := by funext j; simp
      rw [he]
      exact H.one_mem
    | insert i s hi hs =>
      have hp := H.mul_mem (hsingle i (a i)) hs
      have he : (Pi.mulSingle i (a i)) * (fun j => if j∈s then a j else 1) =
          fun j => if j∈insert i s then a j else 1 := by
        funext j
        by_cases hj : j=i
        · subst j
          simp [hi]
        · simp [hj]
      rwa [he] at hp
  have ha : a ∈ H := by simpa using hpartial Finset.univ
  exact ha


open scoped Matrix.Norms.Operator
local instance (n : ℕ) (w : Place E) : SecondCountableTopology (PlaceGL n w) :=
  generalLinearGroup_secondCountable n
local instance (n : ℕ) (w : Place E) : LocallyCompactSpace (PlaceGL n w) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) w.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → w.Completion))
  have hE := generalLinearGroup_val_isEmbedding (F:=w.Completion) n
  have hR : Set.range (fun g : PlaceGL n w => g.val) =
      {a : Matrix (Fin n) (Fin n) w.Completion | a.det ≠ 0} := by
    ext a
    constructor
    · rintro ⟨g,rfl⟩
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
    · intro ha
      have hU : IsUnit a := (Matrix.isUnit_iff_isUnit_det a).mpr (isUnit_iff_ne_zero.mpr ha)
      exact ⟨hU.unit,hU.unit_spec⟩
  have ho : IsOpen (Set.range (fun g : PlaceGL n w => g.val)) := by
    rw [hR]
    exact isOpen_ne.preimage continuous_id.matrix_det
  exact (show Topology.IsOpenEmbedding (fun g : PlaceGL n w => g.val) from ⟨hE,ho⟩).locallyCompactSpace

theorem continuous_placeGalois_actual (σ : Gal(E/F)) (n : ℕ) (w : Place E)
    (h : w.comap σ.toRingHom = w) : Continuous (placeGalois σ n w h) := by
  change Continuous (GeneralLinearGroup.map (Place.map σ.toRingHom h))
  exact Units.continuous_map (continuous_id.matrix_map (Place.continuous_map _ _))

open TruthMines.Core.MeasureTheory.Weil

/-- The non-inert complex orbital integral identity on genuine
completion matrix groups, normalized by compatible Haar measures.
The return block is the actual global Galois orbit of the place
whenever the stated positive return is the first one. -/
theorem integral_returnBlockOrbital (σ : Gal(E/F)) (n m : ℕ) (w : Place E)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (a : AdelicGL n E) (μ : Measure (PlaceGL n w)) [μ.IsHaarMeasure]
    (η : Measure (chainCentralizer m (placeGalois (σ^(m+1)) n w hfix)
      (returnBlockEval σ n m w a))) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (f : Fin (m+1) → PlaceGL n w → ℂ) (hf : ∀ i, Measurable (f i)) :
    let τ := placeGalois (σ^(m+1)) n w hfix
    let δ := returnBlockEval σ n m w a
    let ht := continuous_placeGalois_actual (σ^(m+1)) n w hfix
    let QH := quotientMeasureLCSC (cycleCentralizer m τ δ) (Measure.pi fun _ : Fin (m+1) => μ)
      (cycleCentralizerMeasure m τ δ η) (cycleCentralizer_closed m τ ht δ)
    let QC := quotientMeasureLCSC (chainCentralizer m τ δ) μ η (chainCentralizer_closed m τ ht δ)
    Integrable (cycleOrbitalFunction m τ δ f) QH →
    Integrable (chainOrbitalComplex m τ δ μ f) QC ∧
      (∫ q,cycleOrbitalFunction m τ δ f q ∂QH) =
      ∫ q, chainOrbitalComplex m τ δ μ f q ∂QC := by
  intro τ δ ht QH QC hI
  exact integral_cycleOrbitalComplex m τ ht δ μ η f hf hI


section ActualTensor

open scoped TensorProduct
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Order
variable [NumberField F] [FiniteDimensional F E] [IsGalois F E]
attribute [local instance] Place.Above.algebra Place.Above.finite

/-- Every completion above v occurs exactly once in the first-return
block of a generator of the actual global cyclic Galois group. -/
def returnBlockPlaces (σ : Gal(E/F)) (m : ℕ) (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v) (hσ : Subgroup.zpowers σ = ⊤)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w) :
    Fin (m+1) ≃ Place.Above (algebraMap F E) v := by
  let b (i : Fin (m+1)) : Place.Above (algebraMap F E) v :=
    ⟨w.comap (σ^i.val).toRingHom, by
      rw [← Place.comap_comp]
      have he : (σ^i.val).toRingHom.comp (algebraMap F E) = algebraMap F E := by
        ext x
        exact (σ^i.val).commutes x
      rw [he,hw]⟩
  apply Equiv.ofBijective b
  constructor
  · intro i j h
    exact returnBlock_places_injective σ m w hno (congrArg Subtype.val h)
  · intro z
    obtain ⟨g,hg⟩ := Place.exists_smul (K:=F) (hw.trans z.property.symm)
    have hmem : g⁻¹ ∈ Subgroup.zpowers σ := by rw [hσ]; exact Subgroup.mem_top _
    obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr hmem
    change σ^k = g⁻¹ at hk
    have hz : w.comap (σ^k).toRingHom = z.val := by
      rw [hk]
      exact hg
    have hPow (q : ℕ) : w.comap ((σ^(m+1))^q).toRingHom = w := by
      induction q with
      | zero =>
        rw [pow_zero]
        exact Place.comap_id w
      | succ q ih =>
        rw [pow_succ,show (((σ^(m+1))^q * σ^(m+1))).toRingHom =
          (((σ^(m+1))^q).toRingHom.comp (σ^(m+1)).toRingHom) from rfl,
           Place.comap_comp,ih,hfix]
    have hp : σ^k = (σ^(m+1))^(k/(m+1))*σ^(k%(m+1)) := by
      rw [← pow_mul,← pow_add,Nat.add_comm,Nat.mod_add_div]
    have heq : w.comap (σ^k).toRingHom = w.comap (σ^(k%(m+1))).toRingHom := by
      rw [hp,show ((σ^(m+1))^(k/(m+1))*σ^(k%(m+1))).toRingHom =
        ((σ^(m+1))^(k/(m+1))).toRingHom.comp (σ^(k%(m+1))).toRingHom from rfl,
        Place.comap_comp,hPow]
    refine ⟨⟨k%(m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,Subtype.ext (heq.symm.trans hz)⟩

/-- The established completed tensor decomposition, ordered by the
actual return block and transported to a single completion. -/
def returnBlockTensorEquiv (σ : Gal(E/F)) (m : ℕ) (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v) (hσ : Subgroup.zpowers σ = ⊤)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w) :
    (v.Completion ⊗[F] E) ≃+* (Fin (m+1) → w.Completion) :=
  ((Place.tensorEquiv E v).toRingEquiv.trans
    (RingEquiv.piCongrLeft (fun z : Place.Above (algebraMap F E) v => z.val.Completion)
      (returnBlockPlaces σ m v w hw hσ hfix hno)).symm).trans
    (RingEquiv.piCongrRight fun i =>
      Place.mapEquiv (σ^i.val).toRingEquiv (w:=w) rfl)

/-- The scalar tensor transport on the canonical pure tensors. -/
theorem returnBlockTensorEquiv_tmul (σ : Gal(E/F)) (m : ℕ) (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v) (hσ : Subgroup.zpowers σ = ⊤)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w)
    (x : v.Completion) (y : E) (i : Fin (m+1)) :
    returnBlockTensorEquiv σ m v w hw hσ hfix hno (x ⊗ₜ[F] y) i =
      Place.map (algebraMap F E) hw x * algebraMap E w.Completion ((σ^i.val) y) := by
  let z : Place.Above (algebraMap F E) v := ⟨w.comap (σ^i.val).toRingHom,
    (returnBlockPlaces σ m v w hw hσ hfix hno i).property⟩
  change Place.mapEquiv (σ^i.val).toRingEquiv (w:=w) rfl
    (Place.tensorEquiv E v (x ⊗ₜ[F] y) z) = _
  rw [Place.tensorEquiv_tmul]
  change Place.map (σ^i.val).toRingHom (w:=w) rfl
    ((Place.map (algebraMap F E) z.property) x *
      algebraMap E (w.comap (σ^i.val).toRingHom).Completion y) = _
  rw [map_mul,Place.map_algebraMap]
  congr 1
  have he : (Place.map (σ^i.val).toRingHom (w:=w) rfl).comp
      (Place.map (algebraMap F E) z.property) = Place.map (algebraMap F E) hw := by
    have hC : Continuous ((Place.map (σ^i.val).toRingHom (w:=w) rfl).comp
        (Place.map (algebraMap F E) z.property)) := by
      exact (Place.continuous_map (σ^i.val).toRingHom (w:=w) rfl).comp
        (Place.continuous_map (algebraMap F E) z.property)
    refine Place.continuous_ringHom_ext hC (Place.continuous_map _ hw) ?_
    intro t
    simp only [RingHom.comp_apply,Place.map_algebraMap]
    exact congrArg (algebraMap E w.Completion) ((σ^i.val).commutes t)
  exact RingHom.congr_fun he x

/-- Ordinary coefficient transport shifts each non-final completion
coordinate of the genuine completed tensor algebra. -/
theorem returnBlockTensorEquiv_shift (σ : Gal(E/F)) (m : ℕ) (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v) (hσ : Subgroup.zpowers σ = ⊤)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w)
    (x : v.Completion ⊗[F] E) (i : Fin m) :
    returnBlockTensorEquiv σ m v w hw hσ hfix hno (tensorRightAut σ x) i.castSucc =
      returnBlockTensorEquiv σ m v w hw hσ hfix hno x i.succ := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    rw [tensorRightAut_tmul,returnBlockTensorEquiv_tmul,returnBlockTensorEquiv_tmul]
    congr 1
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply,hx,hy]

/-- The wrap-around is the actual completion automorphism for the
first-return power, also on the full tensor algebra. -/
theorem returnBlockTensorEquiv_wrap (σ : Gal(E/F)) (m : ℕ) (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v) (hσ : Subgroup.zpowers σ = ⊤)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w)
    (x : v.Completion ⊗[F] E) :
    returnBlockTensorEquiv σ m v w hw hσ hfix hno (tensorRightAut σ x) (Fin.last m) =
      Place.mapEquiv (σ^(m+1)).toRingEquiv hfix
        (returnBlockTensorEquiv σ m v w hw hσ hfix hno x 0) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    rw [tensorRightAut_tmul,returnBlockTensorEquiv_tmul,returnBlockTensorEquiv_tmul]
    have hpow : (σ^m) (σ y) = (σ^(m+1)) y := by rw [pow_succ]; rfl
    have h0 : (σ^((0 : Fin (m+1)).val)) y = y := by simp
    change Place.map (algebraMap F E) hw x * algebraMap E w.Completion ((σ^m) (σ y)) = _
    rw [hpow,h0,map_mul,Place.mapEquiv_apply,Place.mapEquiv_apply,Place.map_algebraMap]
    congr 1
    have he : (Place.map (σ^(m+1)).toRingHom hfix).comp (Place.map (algebraMap F E) hw) =
        Place.map (algebraMap F E) hw := by
      have hC : Continuous ((Place.map (σ^(m+1)).toRingHom hfix).comp
          (Place.map (algebraMap F E) hw)) := by
        exact (Place.continuous_map _ hfix).comp (Place.continuous_map _ hw)
      refine Place.continuous_ringHom_ext hC (Place.continuous_map _ hw) ?_
      intro t
      simp only [RingHom.comp_apply,Place.map_algebraMap]
      exact congrArg (algebraMap E w.Completion) ((σ^(m+1)).commutes t)
    exact (RingHom.congr_fun he x).symm
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply,hx,hy]

/-- Actual GL over the completed tensor algebra equals the product of
native completion matrix groups, with the same cyclic block ordering. -/
def returnBlockTensorGLEquiv (σ : Gal(E/F)) (n m : ℕ) (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v) (hσ : Subgroup.zpowers σ = ⊤)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w) :
    GeneralLinearGroup (Fin n) (v.Completion ⊗[F] E) ≃* (Fin (m+1) → PlaceGL n w) :=
  ((Units.mapEquiv (returnBlockTensorEquiv σ m v w hw hσ hfix hno).mapMatrix.toMulEquiv).trans
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv)).trans MulEquiv.piUnits

/-- AC's shift coordinates in the actual matrix tensor algebra,
rather than a chosen coordinate chart with assumed equivariance. -/
theorem returnBlockTensorGLEquiv_galois (σ : Gal(E/F)) (n m : ℕ) (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v) (hσ : Subgroup.zpowers σ = ⊤)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (hno : ∀ j : ℕ, 0 < j → j < m+1 → w.comap (σ^j).toRingHom ≠ w)
    (x : GeneralLinearGroup (Fin n) (v.Completion ⊗[F] E)) :
    returnBlockTensorGLEquiv σ n m v w hw hσ hfix hno
      (TensorNorm.tensorMatrixAut F E v.Completion σ n x) =
      cycleShift m (placeGalois (σ^(m+1)) n w hfix)
        (returnBlockTensorGLEquiv σ n m v w hw hσ hfix hno x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [cycleShift_last]
    apply Units.ext
    ext a b
    exact returnBlockTensorEquiv_wrap σ m v w hw hσ hfix hno (x a b)
  · rw [cycleShift_castSucc]
    apply Units.ext
    ext a b
    exact returnBlockTensorEquiv_shift σ m v w hw hσ hfix hno (x a b) j



omit [FiniteDimensional F E] in
/-- Semisimplicity of the genuine local return norm gives convergence
without an orbital-integrability hypothesis. The norm uses exactly the
decomposition-group power at the chosen place. -/
theorem integral_returnBlockOrbitalCompact (σ : Gal(E/F)) (n m : ℕ)
    (v : Place F) (w : Place E)
    (hw : w.comap (algebraMap F E) = v)
    (hfix : w.comap (σ^(m+1)).toRingHom = w)
    (a : AdelicGL n E) (μ : Measure (PlaceGL n w)) [μ.IsHaarMeasure]
    (η : Measure (chainCentralizer m (placeGalois (σ^(m+1)) n w hfix)
      (returnBlockEval σ n m w a))) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (P : w.Completion[X]) (hP : P.Separable)
    (hsemi : aeval (twistedNorm (placeGalois (σ^(m+1)) n w hfix)
      (orderOf (σ^(m+1))) (chainNorm m (returnBlockEval σ n m w a))).val P = 0)
    (f : Fin (m+1) → PlaceGL n w → ℂ)
    (hf : ∀ i, Continuous (f i)) (hfs : ∀ i, HasCompactSupport (f i)) :
    let τ := placeGalois (σ^(m+1)) n w hfix
    let δ := returnBlockEval σ n m w a
    let ht := continuous_placeGalois_actual (σ^(m+1)) n w hfix
    let QH := quotientMeasureLCSC (cycleCentralizer m τ δ)
      (Measure.pi fun _ : Fin (m+1) => μ)
      (cycleCentralizerMeasure m τ δ η) (cycleCentralizer_closed m τ ht δ)
    let QC := quotientMeasureLCSC (chainCentralizer m τ δ) μ η
      (chainCentralizer_closed m τ ht δ)
    Integrable (chainOrbitalComplex m τ δ μ f) QC ∧
      (∫ q, cycleOrbitalFunction m τ δ f q ∂QH) =
      ∫ q, chainOrbitalComplex m τ δ μ f q ∂QC := by
  intro τ δ ht QH QC
  let T : MulAction.stabilizer Gal(E/F) w :=
    ⟨σ^(m+1),(Place.smul_eq_iff ..).mpr hfix⟩
  let := Place.mapAlgebra (algebraMap F E) hw
  let : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite _ hw
  let θ := Place.stabilizerEquiv hw T
  have hθ : Continuous θ := Place.continuous_map _ (Place.stabilizer_comap T)
  have hτ : glCoefficients n θ = τ := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    ext i j
    exact Place.stabilizerEquiv_apply hw T (g i j)
  have horder : orderOf T = orderOf (σ^(m+1)) := by
    exact Subgroup.orderOf_coe T |>.symm
  have hN : cyclicNorm θ n (chainNorm m δ) =
      twistedNorm τ (orderOf (σ^(m+1))) (chainNorm m δ) := by
    rw [completionCyclicNorm_eq_placeNorm hw T, horder]
  have hp : aeval (cyclicNorm θ n (chainNorm m δ)).val P = 0 := by
    rw [hN]
    exact hsemi
  have hc := SemisimpleOrbital.isClosed_matrix_twistedOrbit θ n hθ (chainNorm m δ) P hP hp
  rw [hτ] at hc
  exact integral_cycleOrbitalCompact m τ ht δ hc μ η f hf hfs

end ActualTensor

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
