/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FullWhittakerKernel
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.EulerLocalCutoff

/-! # Finite exceptional blocks of the actual adelic zeta kernel -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal RestrictedProduct
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The exceptional block contains every archimedean place and exactly
the specified exceptional finite places. -/
def eulerExceptionalBlock (S : Finset (FinPlace K)) : Finset (Place K) :=
  (Finset.univ.image Place.inf) ∪ (S.image Place.fin)

@[simp] theorem place_inf_mem_eulerExceptionalBlock (S : Finset (FinPlace K))
    (v : InfinitePlace K) : Place.inf v∈eulerExceptionalBlock S := by
  simp [eulerExceptionalBlock]

@[simp] theorem place_fin_mem_eulerExceptionalBlock (S : Finset (FinPlace K))
    (v : FinPlace K) : Place.fin v∈eulerExceptionalBlock S ↔ v∈S := by
  simp [eulerExceptionalBlock,Finset.mem_image]

/-- The complement of the exceptional block is canonically the good
finite places, preserving the labels of the local fields. -/
def eulerGoodPlaceEquiv (S : Finset (FinPlace K)) :
    {v : FinPlace K // v∉S} ≃ {v : Place K // v∉eulerExceptionalBlock S} :=
  Equiv.ofBijective (fun v=>⟨.fin v.val,by simpa using v.property⟩) (by
    constructor
    · intro a b h
      apply Subtype.ext
      exact Place.fin.inj (congrArg Subtype.val h)
    · rintro ⟨v,hv⟩
      cases v with
      | inf w => exact (hv (place_inf_mem_eulerExceptionalBlock S w)).elim
      | fin w => exact ⟨⟨w,by simpa using hv⟩,rfl⟩)

@[simp] theorem eulerGoodPlaceEquiv_val (S : Finset (FinPlace K))
    (v : {v : FinPlace K // v∉S}) :
    (eulerGoodPlaceEquiv S v).val=Place.fin v.val := rfl

def eulerBlockRestricted (T : Finset (Place K))
    (x : (v : T)→PlaceGL n v.val) : RestrictedAdelicGL n K :=
  ⟨fun v=>if h:v∈T then x ⟨v,h⟩ else 1, by
    filter_upwards [T.eventually_cofinite_notMem] with v hv
    exact (dite_eq_right hv).symm ▸ (placeGLSubgroup n v).one_mem⟩

private theorem eulerBlockRestricted_apply (T : Finset (Place K))
    (x : (v : T)→PlaceGL n v.val) (v : Place K) :
    eulerBlockRestricted T x v=if h:v∈T then x ⟨v,h⟩ else 1 := rfl

/-- The literal adelic group element with prescribed finite-block
matrix coordinates and identity at all other places. -/
def eulerBlockMatrix (T : Finset (Place K)) (x : (v : T)→PlaceGL n v.val) :
    AdelicGL n K :=
  (adelicGLRestrictedProductEquiv n K).symm (eulerBlockRestricted T x)

theorem adelicGLEval_eulerBlockMatrix (T : Finset (Place K))
    (x : (v : T)→PlaceGL n v.val) (v : Place K) :
    adelicGLEval n v (eulerBlockMatrix T x)=if h:v∈T then x ⟨v,h⟩ else 1 := by
  let e := adelicGLRestrictedProductEquiv n K
  change e (e.symm (eulerBlockRestricted T x)) v=_
  rw [e.apply_symm_apply,eulerBlockRestricted_apply]

theorem continuous_eulerBlockMatrix (T : Finset (Place K)) :
    Continuous (eulerBlockMatrix (n:=n) T) := by
  let e := adelicGLRestrictedProductEquiv n K
  change Continuous (e.symm ∘ eulerBlockRestricted T)
  apply e.symm.continuous.comp
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (RProd.tendsto_iff (placeGLSubgroup_isOpen n)).mpr
  refine ⟨fun v=>?_,(T:Set (Place K))ᶜ,T.eventually_cofinite_notMem,?_⟩
  · simp_rw [eulerBlockRestricted_apply]
    by_cases hv : v∈T
    · simpa only [dite_eq_left hv] using (continuous_apply (⟨v,hv⟩ : T)).tendsto x
    · simp [hv]
  · exact .of_forall fun y v hv=>by rw [eulerBlockRestricted_apply,
      dite_eq_right (show v∉T from hv)]; exact (placeGLSubgroup n v).one_mem

theorem eulerBlockMatrix_clear (S : Finset (FinPlace K)) (g : AdelicGL (n+1) K) :
    eulerBlockMatrix (eulerExceptionalBlock S)
      (RProd.block (eulerExceptionalBlock S) (adelicGLToPlaces g)) =
        clearFinitePlaces (S:Set (FinPlace K))ᶜ g := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval (n+1) v (eulerBlockMatrix _ _)=
    adelicGLEval (n+1) v (clearFinitePlaces (S:Set (FinPlace K))ᶜ g)
  rw [adelicGLEval_eulerBlockMatrix]
  cases v with
  | inf w => simp [RProd.block,adelicGLToPlaces]
  | fin w =>
    by_cases hw : w∈S <;> simp [hw,RProd.block,adelicGLToPlaces]

section Products

variable {ι M : Type*} [CommMonoid M]

/-- Split an actual finite-support product into a masked factor and its
complementary factors. -/
private theorem finprod_masked_split (S : Set ι) (f g : ι→M)
    (hf : (Function.mulSupport f).Finite) (hg : (Function.mulSupport g).Finite)
    (hin : ∀ i∈S,g i=f i) (hout : ∀ i∉S,g i=1) :
    (∏ᶠ i,f i)=(∏ᶠ i,g i)*∏ᶠ i : (Sᶜ : Set ι),f i.val := by
  let h := Sᶜ.mulIndicator f
  have hh : (Function.mulSupport h).Finite := hf.subset (by
    intro i hi
    by_contra hno
    exact hi (by by_cases hs : i∈S <;> simp [h,hs,Function.notMem_mulSupport.mp hno]))
  have he (i : ι) : f i=g i*h i := by
    by_cases hi : i∈S
    · simp [h,hi,hin i hi]
    · simp [h,hi,hout i hi]
  calc
    _ = ∏ᶠ i,g i*h i := finprod_congr he
    _ = (∏ᶠ i,g i)*(∏ᶠ i,h i) := finprod_mul_distrib hg hh
    _ = _ := by rw [finprod_set_coe_eq_finprod_mem,finprod_mem_def]

end Products

/-- The local determinant module at every place is the actual arithmetic
module, including the residue-degree correction. -/
def placeDetPower (v : Place K) (g : PlaceGL n v) (s : ℂ) : ℂ :=
  (v.moduleCharacter g.val.det : ℂ)^s

theorem determinantModulus_cpow_finprod (g : AdelicGL n K) (s : ℂ) :
    (determinantModulus n K g:ℂ)^s =
      ∏ᶠ v : Place K,placeDetPower v (adelicGLEval n v g) s := by
  let t := Idele.unitsEquiv.symm (GeneralLinearGroup.det g)
  let f (v : Place K) := v.moduleCharacter (t v)
  have hf : (Function.mulSupport f).Finite := t.finite_moduleCharacter
  have he (v : Place K) : f v=v.moduleCharacter (adelicGLEval n v g).val.det := by
    rw [show f v=v.moduleCharacter ((t v : v.Completionˣ):v.Completion) from rfl]
    rw [adelicGLDetIdele_val_place]
  have hs : (Function.mulSupport fun v=>placeDetPower v (adelicGLEval n v g) s)
      ⊆ Function.mulSupport f := by
    intro v hv
    by_contra hn
    exact hv (by simp [placeDetPower,←he,Function.notMem_mulSupport.mp hn])
  change ((∏ᶠ v,f v : ℝ):ℂ)^s=_
  rw [finprod_eq_prod f hf,finprod_eq_prod_of_mulSupport_subset _ (fun v hv=>
    hf.mem_toFinset.mpr (hs hv))]
  have hprod (T : Finset (Place K)) :
      (((∏ v ∈ T,f v):ℝ):ℂ)^s = ∏ v∈T,(f v:ℂ)^s := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.prod_insert hv,Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (v.moduleCharacter_nonneg _) (Finset.prod_nonneg fun w _=>w.moduleCharacter_nonneg _),
        ih,Finset.prod_insert hv]
  rw [hprod]
  exact Finset.prod_congr rfl fun v _=>by rw [placeDetPower,he]

section MaskedKernels

variable {M : Type*} [CommMonoid M]
local notation "G" => AdelicGL (n+1) K

private theorem placeFamily_finite (T : Finset (Place K))
    (f : (v : Place K)→PlaceGL (n+1) v→M)
    (hf : ∀ v∉T,∀ g∈placeGLSubgroup (n+1) v,f v g=1)
    (g : G) :
    (Function.mulSupport fun v=>f v (adelicGLEval (n+1) v g)).Finite := by
  apply eventually_cofinite.mp
  filter_upwards [T.eventually_cofinite_notMem,(adelicGLToPlaces g).property] with v hv hg
  exact hf v hv _ hg

private theorem finiteFamily_finite (S : Finset (FinPlace K))
    (f : (v : FinPlace K)→FinitePlaceGL (n+1) v→M)
    (hf : ∀ v∉S,∀ g∈finitePlaceIntegralSubgroup (n+1) v,f v g=1)
    (g : G) :
    (Function.mulSupport fun v=>f v (adelicGLEval (n+1) (.fin v) g)).Finite := by
  apply eventually_cofinite.mp
  filter_upwards [S.eventually_cofinite_notMem,Place.eventually_iff_fin.mp (adelicGLToPlaces g).property]
    with v hv hg
  exact hf v hv _ hg

private theorem goodFamily_finite (S : Finset (FinPlace K))
    (f : (v : {v : FinPlace K // v∉S})→FinitePlaceGL (n+1) v.val→M)
    (hf : ∀ (v : {v : FinPlace K // v∉S}) (g : FinitePlaceGL (n+1) v.val), g∈finitePlaceIntegralSubgroup (n+1) v.val→f v g=1) (g : G) :
    (Function.mulSupport fun v=>f v (adelicGLEval (n+1) (.fin v.val) g)).Finite := by
  have hint : {v : FinPlace K | adelicGLEval (n+1) (.fin v) g∉finitePlaceIntegralSubgroup (n+1) v}.Finite :=
    eventually_cofinite.mp (Place.eventually_iff_fin.mp (adelicGLToPlaces g).property)
  exact (hint.preimage Subtype.val_injective.injOn).subset fun v hv=>fun hg=>hv (hf v _ hg)

private theorem placeFamily_split (S : Finset (FinPlace K))
    (f : (v : Place K)→PlaceGL (n+1) v→M)
    (hf : ∀ v : {v : FinPlace K // v∉S},∀ g∈finitePlaceIntegralSubgroup (n+1) v.val,f (.fin v.val) g=1)
    (g : G) :
    (∏ᶠ v,f v (adelicGLEval (n+1) v g)) =
      (∏ᶠ v,f v (adelicGLEval (n+1) v (clearFinitePlaces (S:Set _)ᶜ g))) *
        ∏ᶠ v : {v : FinPlace K // v∉S}, f (.fin v.val) (adelicGLEval (n+1) (.fin v.val) g) := by
  let T := eulerExceptionalBlock S
  let b := clearFinitePlaces (S:Set (FinPlace K))ᶜ g
  have hT (v : Place K) (hv : v∉T) (x : PlaceGL (n+1) v)
      (hx : x∈placeGLSubgroup (n+1) v) : f v x=1 := by
    cases v with
    | inf w => exact (hv (place_inf_mem_eulerExceptionalBlock S w)).elim
    | fin w => exact hf ⟨w,by simpa [T] using hv⟩ x hx
  have hf₁ := placeFamily_finite T f hT g
  have hf₂ := placeFamily_finite T f hT b
  have h₁ (v : Place K) (hv : v∈T) : f v (adelicGLEval (n+1) v b)=f v (adelicGLEval (n+1) v g) := by
    cases v with
    | inf w => simp [b]
    | fin w => simp [b,show w∈S from by simpa [T] using hv]
  have h₂ (v : Place K) (hv : v∉T) : f v (adelicGLEval (n+1) v b)=1 := by
    cases v with
    | inf w => exact (hv (place_inf_mem_eulerExceptionalBlock S w)).elim
    | fin w =>
      rw [show adelicGLEval (n+1) (.fin w) b=1 from by simp [b,show w∉S from by simpa [T] using hv]]
      exact hT (.fin w) hv 1 (placeGLSubgroup (n+1) (.fin w)).one_mem
  rw [finprod_masked_split (T:Set (Place K)) _ _ hf₁ hf₂ h₁ h₂]
  congr 1
  exact (finprod_comp_equiv (eulerGoodPlaceEquiv S)).symm

private theorem finiteFamily_split (S : Finset (FinPlace K))
    (f : (v : FinPlace K)→FinitePlaceGL (n+1) v→M)
    (hf : ∀ v∉S,∀ g∈finitePlaceIntegralSubgroup (n+1) v,f v g=1)
    (g : G) :
    (∏ᶠ v,f v (adelicGLEval (n+1) (.fin v) g)) =
      (∏ᶠ v,f v (adelicGLEval (n+1) (.fin v) (clearFinitePlaces (S:Set _)ᶜ g))) *
        ∏ᶠ v : {v : FinPlace K // v∉S}, f v.val (adelicGLEval (n+1) (.fin v.val) g) := by
  let b := clearFinitePlaces (S:Set (FinPlace K))ᶜ g
  have h₁ (v : FinPlace K) (hv : v∈S) : f v (adelicGLEval (n+1) (.fin v) b)=
      f v (adelicGLEval (n+1) (.fin v) g) := by simp [b,hv]
  have h₂ (v : FinPlace K) (hv : v∉S) : f v (adelicGLEval (n+1) (.fin v) b)=1 := by
    simpa [b,hv] using hf v hv 1 (finitePlaceIntegralSubgroup (n+1) v).one_mem
  exact finprod_masked_split (S:Set (FinPlace K)) _ _
    (finiteFamily_finite S f hf g) (finiteFamily_finite S f hf b) h₁ h₂

end MaskedKernels

section KernelFactorization

local notation "G" => AdelicGL (n+1) K

private theorem bottomRow_integral {v : FinPlace K} {g : FinitePlaceGL (n+1) v}
    (hg : g∈finitePlaceIntegralSubgroup (n+1) v) :
    basicVec (Fin (n+1)) v (lastMatrixRow g)=1 := by
  have hr : lastMatrixRow g∈integerVec (Fin (n+1)) K (.fin v) := by
    apply (AddSubgroup.mem_pi _).mpr
    intro i _
    exact (Place.mem_subring_fin v _).mpr (finitePlaceIntegralEntryNorm v hg _ _)
  exact indicator_of_mem hr _

private theorem restrictedTest_bottomRow_split (S : Finset (FinPlace K))
    (T : RestrictedTest (Fin (n+1)) K)
    (hT : ∀ v∉S,T.fin v=basicVec (Fin (n+1)) v) (g : G) :
    T.eval (fun j=>g.val (Fin.last n) j)=
      T.eval (fun j=>(clearFinitePlaces (S:Set _)ᶜ g).val (Fin.last n) j) *
      ∏ᶠ v : {v : FinPlace K // v∉S},
        basicVec (Fin (n+1)) v.val (lastMatrixRow (adelicGLEval (n+1) (.fin v.val) g)) := by
  let b := clearFinitePlaces (S:Set (FinPlace K))ᶜ g
  let f (v : FinPlace K) (x : FinitePlaceGL (n+1) v) := T.fin v (lastMatrixRow x)
  have hf (v : FinPlace K) (hv : v∉S) (x : FinitePlaceGL (n+1) v)
      (hx : x∈finitePlaceIntegralSubgroup (n+1) v) : f v x=1 := by
    change T.fin v (lastMatrixRow x)=1
    rw [hT v hv]
    exact bottomRow_integral hx
  have ha : (fun w : InfinitePlace K => fun j=>g.val (Fin.last n) j (.inf w)) =
      fun w : InfinitePlace K=>fun j=>b.val (Fin.last n) j (.inf w) := by
    funext w j
    exact congrArg (fun z : PlaceGL (n+1) (.inf w)=>z.val (Fin.last n) j)
      (clearFinitePlaces_eval_inf (S:Set (FinPlace K))ᶜ g w).symm
  change T.arch (fun w=>fun j=>g.val (Fin.last n) j (.inf w)) *
      (∏ᶠ v,f v (adelicGLEval (n+1) (.fin v) g)) =
    T.arch (fun w=>fun j=>b.val (Fin.last n) j (.inf w)) *
      (∏ᶠ v,f v (adelicGLEval (n+1) (.fin v) b)) * _
  rw [ha,finiteFamily_split S f hf g,←mul_assoc]
  congr 1
  exact finprod_congr fun v=>by simp [f,hT v.val v.property]

private theorem cutoff_good_split (S : Finset (FinPlace K))
    (hdx : ∀ v∉S,(Place.fin v).dx (Place.fin v).subring=1) (g : G) :
    ((adelicGLWeilCutoff (n+1) g).toReal:ℂ)=
      ((adelicGLWeilCutoff (n+1) (clearFinitePlaces (S:Set _)ᶜ g)).toReal:ℂ) *
      ∏ᶠ v : {v : FinPlace K // v∉S},
        ((placeWeilCutoff (n+1) (.fin v.val) (adelicGLEval (n+1) (.fin v.val) g)).toReal:ℂ) := by
  let f (v : Place K) (x : PlaceGL (n+1) v) := placeWeilCutoff (n+1) v x
  have hf (v : {v : FinPlace K // v∉S}) (x : FinitePlaceGL (n+1) v.val)
      (hx : x∈finitePlaceIntegralSubgroup (n+1) v.val) : f (.fin v.val) x=1 :=
    placeWeilCutoff_reference_of_dx (n+1) v.val (hdx v.val v.property) x
      (by rw [placeGLSubgroup_fin]; exact hx)
  have hfin := goodFamily_finite S (fun v=>f (.fin v.val)) hf g
  let t : ℝ≥0∞→*ℂ :=
    { toFun := fun x=>(x.toReal:ℂ)
      map_one' := by simp
      map_mul' := by intro x y; simp [ENNReal.toReal_mul] }
  have h := congrArg t (placeFamily_split S f hf g)
  rw [map_mul,map_finprod t hfin] at h
  exact h

private theorem determinant_good_split (S : Finset (FinPlace K)) (g : G) (s : ℂ) :
    (determinantModulus (n+1) K g:ℂ)^s =
      (determinantModulus (n+1) K (clearFinitePlaces (S:Set _)ᶜ g):ℂ)^s *
      ∏ᶠ v : {v : FinPlace K // v∉S}, (finitePlaceDetModule v.val
        (adelicGLEval (n+1) (.fin v.val) g):ℂ)^s := by
  have hf (v : {v : FinPlace K // v∉S}) (x : FinitePlaceGL (n+1) v.val)
      (hx : x∈finitePlaceIntegralSubgroup (n+1) v.val) :
      placeDetPower (.fin v.val) x s=1 := by
    change (finitePlaceDetModule v.val x:ℂ)^s=1
    rw [finitePlaceDetModule_eq_one_of_integral v.val hx,Complex.ofReal_one,Complex.one_cpow]
  rw [determinantModulus_cpow_finprod,determinantModulus_cpow_finprod]
  exact placeFamily_split S (fun v x=>placeDetPower v x s) hf g

set_option maxHeartbeats 600000 in
/-- Literal factorization of the weighted full-group Whittaker kernel
into a single exceptional block and the normalized genuine local
unramified kernels at all remaining places. -/
theorem fullWhittakerKernel_eulerFactorization
    (S : Finset (FinPlace K)) (T : RestrictedTest (Fin (n+1)) K)
    (hT : ∀ v∉S,T.fin v=basicVec (Fin (n+1)) v)
    (hdx : ∀ v∉S,(Place.fin v).dx (Place.fin v).subring=1)
    (φ ψ : G→ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (W V : (v : {v : FinPlace K // v∉S})→FinitePlaceGL (n+1) v.val→ℂ)
    (hW : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hW1 : ∀ v,W v 1=1) (hV1 : ∀ v,V v 1=1)
    (hWfac : ∀ (v : {v : FinPlace K // v∉S}) (g : G),adelicGLEval (n+1) (.fin v.val) g=1 →
      ∀ x : FinitePlaceGL (n+1) v.val,
      globalWhittakerCoeff φ (g*placeGLEmbed (n+1) (.fin v.val) x)=globalWhittakerCoeff φ g*W v x)
    (hVfac : ∀ (v : {v : FinPlace K // v∉S}) (g : G),adelicGLEval (n+1) (.fin v.val) g=1 →
      ∀ x : FinitePlaceGL (n+1) v.val,
      globalWhittakerCoeff ψ (g*placeGLEmbed (n+1) (.fin v.val) x)=globalWhittakerCoeff ψ g*V v x)
    (s : ℂ) (g : G) :
    (adelicGLWeilCutoff (n+1) g).toReal • fullWhittakerKernel T.eval φ ψ s g =
      ((adelicGLWeilCutoff (n+1) (clearFinitePlaces (S:Set _)ᶜ g)).toReal •
        fullWhittakerKernel T.eval φ ψ s (clearFinitePlaces (S:Set _)ᶜ g)) *
      ∏ᶠ v : {v : FinPlace K // v∉S}, weightedLocalWhittakerKernel v.val (W v) (V v) s
        (adelicGLEval (n+1) (.fin v.val) g) := by
  let b := clearFinitePlaces (S:Set (FinPlace K))ᶜ g
  let I := {v : FinPlace K // v∉S}
  let x (v : I) := adelicGLEval (n+1) (.fin v.val) g
  let fC (v : I) : ℂ := (placeWeilCutoff (n+1) (.fin v.val) (x v)).toReal
  let fW (v : I) := W v (x v)
  let fV (v : I) := star (V v (x v))
  let fT (v : I) := basicVec (Fin (n+1)) v.val (lastMatrixRow (x v))
  let fD (v : I) := (finitePlaceDetModule v.val (x v):ℂ)^s
  have hCW (v : I) (k : FinitePlaceGL (n+1) v.val)
      (hk : k∈finitePlaceIntegralSubgroup (n+1) v.val) : W v k=1 := by
    simpa [hW1 v] using (hW v).right ⟨k,hk⟩ 1
  have hCV (v : I) (k : FinitePlaceGL (n+1) v.val)
      (hk : k∈finitePlaceIntegralSubgroup (n+1) v.val) : V v k=1 := by
    simpa [hV1 v] using (hV v).right ⟨k,hk⟩ 1
  have hWf : Function.HasFiniteMulSupport fW := goodFamily_finite S W hCW g
  have hVf₀ : (Function.mulSupport fun v : I=>V v (x v)).Finite := goodFamily_finite S V hCV g
  have hVf : Function.HasFiniteMulSupport fV := hVf₀.subset (by
    intro v hv; by_contra hn; exact hv (by simp [fV,Function.notMem_mulSupport.mp hn]))
  have hTf : Function.HasFiniteMulSupport fT := goodFamily_finite S
    (fun v k=>basicVec (Fin (n+1)) v.val (lastMatrixRow k)) (fun _ _ hk=>bottomRow_integral hk) g
  have hDf : Function.HasFiniteMulSupport fD := goodFamily_finite S
    (fun v k=>(finitePlaceDetModule v.val k:ℂ)^s)
    (fun v k hk=>by rw [finitePlaceDetModule_eq_one_of_integral v.val hk,Complex.ofReal_one,Complex.one_cpow]) g
  have hCf : Function.HasFiniteMulSupport fC := goodFamily_finite S
    (fun v k=>((placeWeilCutoff (n+1) (.fin v.val) k).toReal:ℂ)) (fun v k hk=>by
      rw [placeWeilCutoff_reference_of_dx (n+1) v.val (hdx v.val v.property) k
        (by rw [placeGLSubgroup_fin]; exact hk),ENNReal.toReal_one,Complex.ofReal_one]) g
  have hw : globalWhittakerCoeff φ g=globalWhittakerCoeff φ b*(∏ᶠ v,fW v) :=
    whittaker_factorization_of_local (S:Set (FinPlace K))ᶜ _ (continuous_globalWhittakerCoeff hφ)
      W hW1 (fun v k x=>(hW v).right k x) hWfac g
  have hv₀ : globalWhittakerCoeff ψ g=globalWhittakerCoeff ψ b*(∏ᶠ v : I,V v (x v)) :=
    whittaker_factorization_of_local (S:Set (FinPlace K))ᶜ _ (continuous_globalWhittakerCoeff hψ)
      V hV1 (fun v k x=>(hV v).right k x) hVfac g
  have hv : star (globalWhittakerCoeff ψ g)=
      star (globalWhittakerCoeff ψ b)*(∏ᶠ v,fV v) := by
    change (starRingEnd ℂ) (globalWhittakerCoeff ψ g)=_
    rw [hv₀,map_mul,map_finprod (starRingEnd ℂ) hVf₀]
    rfl
  have ht : T.eval (fun j=>g.val (Fin.last n) j)=
      T.eval (fun j=>b.val (Fin.last n) j)*(∏ᶠ v,fT v) :=
    restrictedTest_bottomRow_split S T hT g
  have hd : (determinantModulus (n+1) K g:ℂ)^s=
      (determinantModulus (n+1) K b:ℂ)^s*(∏ᶠ v,fD v) := determinant_good_split S g s
  have hc : ((adelicGLWeilCutoff (n+1) g).toReal:ℂ)=
      ((adelicGLWeilCutoff (n+1) b).toReal:ℂ)*(∏ᶠ v,fC v) := cutoff_good_split S hdx g
  have hp : (∏ᶠ v,fC v)*(∏ᶠ v,fW v)*(∏ᶠ v,fV v)*(∏ᶠ v,fT v)*(∏ᶠ v,fD v)=
      ∏ᶠ v : I,weightedLocalWhittakerKernel v.val (W v) (V v) s (x v) := by
    have h1 := (finprod_mul_distrib hCf hWf).symm
    have h2 := (finprod_mul_distrib (hCf.mul hWf) hVf).symm
    have h3 := (finprod_mul_distrib ((hCf.mul hWf).mul hVf) hTf).symm
    have h4 := (finprod_mul_distrib (((hCf.mul hWf).mul hVf).mul hTf) hDf).symm
    simp only [Pi.mul_apply] at h1 h2 h3 h4
    rw [h1,h2,h3,h4]
    apply finprod_congr
    intro v
    simp only [weightedLocalWhittakerKernel,Complex.real_smul,fC,fW,fV,fT,fD]
    ring
  change (adelicGLWeilCutoff (n+1) g).toReal • fullWhittakerKernel T.eval φ ψ s g =
      ((adelicGLWeilCutoff (n+1) b).toReal • fullWhittakerKernel T.eval φ ψ s b) * _
  simp only [fullWhittakerKernel,Complex.real_smul]
  rw [hc,hw,hv,ht,hd,←hp]
  ring

end KernelFactorization

end TruthMines.Core.NumberTheory.Automorphic.Global
end
