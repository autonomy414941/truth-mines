/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.IntrinsicHecke
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.WhittakerGenericity
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.Mask
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanShalika
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.UnramifiedEqualRank

/-! # The genuine normalized good-place Whittaker factors -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Set NumberField Filter _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped Classical BigOperators Topology

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Erase precisely the specified finite components of the actual
restricted-product adelic matrix. -/
def clearFinitePlaces (S : Set (FinPlace K)) (g : (AdelicGL (n+1) K)) : (AdelicGL (n+1) K) :=
  (adelicGLRestrictedProductEquiv (n+1) K).symm
    (maskPlaces (adelicGLRestrictedProductEquiv (n+1) K g) (Place.fin '' S)ᶜ)

@[simp] theorem clearFinitePlaces_eval_fin (S : Set (FinPlace K)) (g : (AdelicGL (n+1) K))
    (v : FinPlace K) :
    adelicGLEval (n+1) (.fin v) (clearFinitePlaces S g)=
    if v∈S then 1 else adelicGLEval (n+1) (.fin v) g := by
  let e := adelicGLRestrictedProductEquiv (n+1) K
  change e (e.symm (maskPlaces (e g) (Place.fin '' S)ᶜ)) (.fin v)=_
  rw [e.apply_symm_apply,maskPlaces_apply]
  have he : Place.fin v ∈ Place.fin '' S ↔ v∈S := by
    simp [Set.mem_image,Place.fin.injEq]
  simp only [Set.mem_compl_iff,he]
  by_cases h : v∈S <;> simp [h,e,adelicGLEval]

@[simp] theorem clearFinitePlaces_eval_inf (S : Set (FinPlace K)) (g : (AdelicGL (n+1) K))
    (v : InfinitePlace K) :
    adelicGLEval (n+1) (.inf v) (clearFinitePlaces S g)=adelicGLEval (n+1) (.inf v) g := by
  let e := adelicGLRestrictedProductEquiv (n+1) K
  change e (e.symm (maskPlaces (e g) (Place.fin '' S)ᶜ)) (.inf v)=_
  rw [e.apply_symm_apply,maskPlaces_apply]
  simp [e,adelicGLEval]

@[simp] theorem clearFinitePlaces_empty (g : (AdelicGL (n+1) K)) : clearFinitePlaces ∅ g=g := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval (n+1) w (clearFinitePlaces ∅ g)=adelicGLEval (n+1) w g
  cases w <;> simp

theorem clearFinitePlaces_insert_mul (S : Set (FinPlace K)) (g : (AdelicGL (n+1) K))
    {v : FinPlace K} (hv : v∉S) :
    clearFinitePlaces (insert v S) g*placeGLEmbed (n+1) (.fin v) (adelicGLEval (n+1) (.fin v) g)=
      clearFinitePlaces S g := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval (n+1) w
      (clearFinitePlaces (insert v S) g*placeGLEmbed (n+1) (.fin v) (adelicGLEval (n+1) (.fin v) g))=
    adelicGLEval (n+1) w (clearFinitePlaces S g)
  rw [map_mul]
  cases w with
  | inf z =>
    rw [adelicGLEval_placeGLEmbed_ne (n+1) (by simp),mul_one,clearFinitePlaces_eval_inf,
      clearFinitePlaces_eval_inf]
  | fin z =>
    rcases eq_or_ne z v with rfl | hz
    · simp [hv,adelicGLEval_placeGLEmbed_same]
    · rw [adelicGLEval_placeGLEmbed_ne (n+1) (by simpa using hz),mul_one]
      simp [hz]

/-- The actual normalized one-place spherical function of any nonzero
cuspidal Whittaker coefficient, and its factorization at that place. -/
theorem FixedCusp.exists_normalized_local_factor
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : ∀ g x,x∈S→cuspHilbertAction μ (Nat.succ_pos n) χ g x∈S)
    (v : FinPlace K) (α : Fin (n+1)→ℂˣ)
    (ha : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) (cuspidalSummandAction μ χ S hS) v
      (SatakeParameter.ofInducingValues α))
    (hψ : IsConductorZero v (StandardCharacter.standardGenericCharacter (n:=n+1) v))
    (f : squareCuspWithCharacter χ μ) (hf : cuspidalPeterssonVector χ μ f∈S)
    (hfixed : ∀ k : Hyperspecial (n+1) v,
      cuspHilbertAction μ (Nat.succ_pos n) χ (placeGLEmbed (n+1) (.fin v) k)
        (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f)
    (hnon : ∃ g,globalWhittakerCoeff f.val.val.val g≠0) :
    ∃ U : FinitePlaceGL (n+1) v→ℂ,
      U 1=1 ∧ IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) U ∧
      HasMinusculeEigenvalues v α U ∧
      ∀ g : (AdelicGL (n+1) K), adelicGLEval (n+1) (.fin v) g=1 → ∀ x : FinitePlaceGL (n+1) v,
        globalWhittakerCoeff f.val.val.val (g*placeGLEmbed (n+1) (.fin v) x)=
          globalWhittakerCoeff f.val.val.val g*U x := by
  classical
  let ψ := StandardCharacter.standardGenericCharacter (n:=(n+1)) v
  let T := globalWhittakerCoeff f.val.val.val
  obtain ⟨g,hg⟩ := hnon
  let g₀ := clearFinitePlaces {v} g
  have hg₀ : adelicGLEval (n+1) (.fin v) g₀=1 := by simp [g₀]
  let W₀ := FixedCusp.localWhittakerSlice μ χ v f g₀
  obtain ⟨hw₀,he₀⟩ := FixedCusp.localWhittakerSlice_spherical μ χ S hS v α ha f hf hfixed g₀ hg₀
  have hW₀ne : W₀ (adelicGLEval (n+1) (.fin v) g)≠0 := by
    have hh := clearFinitePlaces_insert_mul (∅ : Set (FinPlace K)) g (v:=v) (by simp)
    have hh' : g₀*placeGLEmbed (n+1) (.fin v) (adelicGLEval (n+1) (.fin v) g)=g := by
      have he : insert v (∅ : Set (FinPlace K))={v} := by ext w; simp
      simpa only [g₀,he,clearFinitePlaces_empty] using hh
    change globalWhittakerCoeff f.val.val.val (g₀*placeGLEmbed (n+1) (.fin v) (adelicGLEval (n+1) (.fin v) g))≠0
    rwa [hh']
  have hzero : IsSphericalWhittaker v ψ (0 : FinitePlaceGL (n+1) v→ℂ) :=
    ⟨fun _ _=>by simp,fun _ _=>by simp⟩
  have hze : HasMinusculeEigenvalues v α (0 : FinitePlaceGL (n+1) v→ℂ) := by
    intro I x; simp
  have hone : W₀ 1≠0 := by
    intro hh
    have hz := hw₀.eq_of_one_eq v hzero hψ α he₀ hze (by simpa using hh)
    change W₀=(0 : FinitePlaceGL (n+1) v→ℂ) at hz
    exact hW₀ne (by rw [hz]; rfl)
  have scaleW {W : FinitePlaceGL (n+1) v→ℂ}
      (hw : IsSphericalWhittaker v ψ W) (c : ℂ) :
      IsSphericalWhittaker v ψ (fun x=>c*W x) := by
    constructor
    · intro u x; rw [hw.left]; ring
    · intro k x; rw [hw.right]
  have scaleE {W : FinitePlaceGL (n+1) v→ℂ}
      (he : HasMinusculeEigenvalues v α W) (c : ℂ) :
      HasMinusculeEigenvalues v α (fun x=>c*W x) := by
    intro I x
    rw [←Finset.mul_sum,he I x]
    ring
  let U (x : FinitePlaceGL (n+1) v) := (W₀ 1)⁻¹*W₀ x
  have hU1 : U 1=1 := inv_mul_cancel₀ hone
  have hU : IsSphericalWhittaker v ψ U := scaleW hw₀ _
  have hUE : HasMinusculeEigenvalues v α U := scaleE he₀ _
  refine ⟨U,hU1,hU,hUE,?_⟩
  intro y hy x
  let Wy := FixedCusp.localWhittakerSlice μ χ v f y
  obtain ⟨hw,he⟩ := FixedCusp.localWhittakerSlice_spherical μ χ S hS v α ha f hf hfixed y hy
  have hWy : Wy=fun x=>(Wy 1)*U x :=
    hw.eq_of_one_eq v (scaleW hU _) hψ α he (scaleE hUE _) (by rw [hU1,mul_one])
  have hval : Wy 1=T y := by simp [Wy,FixedCusp.localWhittakerSlice,T,map_one]
  exact (congrFun hWy x).trans (by rw [hval])

/-- Convergence of erasure of a moving collection of finite places to
erasure of a limit collection, in the adelic GL topology. -/
theorem tendsto_clearFinitePlaces {ι : Type*} {l : Filter ι}
    (s : ι→Set (FinPlace K)) (t : Set (FinPlace K)) (g : AdelicGL (n+1) K)
    (h : ∀ v,∀ᶠ i in l,v∈s i ↔ v∈t) :
    Tendsto (fun i=>clearFinitePlaces (s i) g) l (𝓝 (clearFinitePlaces t g)) := by
  classical
  let e := adelicGLRestrictedProductEquiv (n+1) K
  exact (e.symm.continuous.tendsto _).comp
    (tendsto_maskPlaces (e g) (fun i=>(Place.fin '' s i)ᶜ) (Place.fin '' t)ᶜ
      (fun w=>by
        cases w with
        | inf u => exact .of_forall fun i=>by simp
        | fin v =>
          filter_upwards [h v] with i hi
          have he (A : Set (FinPlace K)) : Place.fin v∈Place.fin '' A ↔ v∈A := by
            simp [Set.mem_image,Place.fin.injEq]
          simp only [Set.mem_compl_iff,he,hi]))

/-- Continuous Whittaker functions with genuine normalized one-place
factors split as an exact restricted product of those factors and their
restriction to the remaining places. The product at every matrix has
finite multiplicative support, so no infinite-product convergence axiom
is introduced. -/
theorem whittaker_factorization_of_local
    (good : Set (FinPlace K)) (W : AdelicGL (n+1) K→ℂ) (hW : Continuous W)
    (U : (v : good)→FinitePlaceGL (n+1) v.val→ℂ)
    (hU1 : ∀ v,U v 1=1)
    (hUK : ∀ v (k : Hyperspecial (n+1) v.val) x,U v (x*k.val)=U v x)
    (hfac : ∀ (v : good) (g : AdelicGL (n+1) K),
      adelicGLEval (n+1) (.fin v.val) g=1 → ∀ x : FinitePlaceGL (n+1) v.val,
      W (g*placeGLEmbed (n+1) (.fin v.val) x)=W g*U v x)
    (g : AdelicGL (n+1) K) :
    W g=W (clearFinitePlaces good g)*∏ᶠ v : good,
      U v (adelicGLEval (n+1) (.fin v.val) g) := by
  classical
  let f : good→ℂ := fun v=>U v (adelicGLEval (n+1) (.fin v.val) g)
  let cleared (T : Finset good) := clearFinitePlaces (Subtype.val '' (T:Set good)) g
  have habs (T : Finset good) : W g=W (cleared T)*∏ v∈T,f v := by
    induction T using Finset.induction_on with
    | empty => simp [cleared]
    | @insert v T hv ih =>
      have hnot : v.val∉Subtype.val '' (T:Set good) := by
        rintro ⟨w,hw,he⟩
        exact hv ((Subtype.ext he : w=v) ▸ hw)
      have hset : Subtype.val '' (↑(insert v T) : Set good)=insert v.val (Subtype.val '' (T:Set good)) := by
        rw [Finset.coe_insert,Set.image_insert_eq]
      have hclear : cleared T=cleared (insert v T)*placeGLEmbed (n+1) (.fin v.val)
          (adelicGLEval (n+1) (.fin v.val) g) := by
        simp only [cleared,hset]
        exact (clearFinitePlaces_insert_mul (Subtype.val '' (T:Set good)) g hnot).symm
      have h1 : adelicGLEval (n+1) (.fin v.val) (cleared (insert v T))=1 := by
        simp [cleared]
      rw [ih,hclear,hfac v _ h1,Finset.prod_insert hv,mul_assoc]
  have ht : Tendsto cleared atTop (𝓝 (clearFinitePlaces good g)) := by
    apply tendsto_clearFinitePlaces
    intro v
    by_cases hv : v∈good
    · let w : good := ⟨v,hv⟩
      filter_upwards [eventually_ge_atTop ({w} : Finset good)] with T hT
      exact iff_of_true ⟨w,hT (by simp),rfl⟩ hv
    · exact .of_forall fun T=>iff_of_false
        (fun ⟨w,_,he⟩=>hv (he ▸ w.property)) hv
  have hfin0 : ∀ᶠ v : FinPlace K in Filter.cofinite,
      adelicGLEval (n+1) (.fin v) g∈Hyperspecial (n+1) v :=
    Place.eventually_iff_fin.mp (adelicGLToPlaces g).property
  have hfin1 : {v : FinPlace K | adelicGLEval (n+1) (.fin v) g∉Hyperspecial (n+1) v}.Finite :=
    Filter.eventually_cofinite.mp hfin0
  have hfin : (Function.mulSupport f).Finite := by
    apply (hfin1.preimage Subtype.val_injective.injOn).subset
    intro v hv
    change adelicGLEval (n+1) (.fin v.val) g∉Hyperspecial (n+1) v.val
    intro hk
    let k : Hyperspecial (n+1) v.val := ⟨adelicGLEval (n+1) (.fin v.val) g,hk⟩
    apply hv
    change U v k.val=1
    simpa only [one_mul,hU1] using hUK v k (1 : FinitePlaceGL (n+1) v.val)
  have hprod : ∀ᶠ T : Finset good in atTop,(∏ v∈T,f v)=∏ᶠ v,f v := by
    filter_upwards [eventually_ge_atTop hfin.toFinset] with T hT
    symm
    exact finprod_eq_prod_of_mulSupport_subset f (fun v hv=>hT (hfin.mem_toFinset.mpr hv))
  have hlim : Tendsto (fun T : Finset good=>W (cleared T)*∏ v∈T,f v) atTop
      (𝓝 (W (clearFinitePlaces good g)*∏ᶠ v,f v)) :=
    ((hW.tendsto _).comp ht).mul (tendsto_const_nhds.congr' (hprod.mono fun T hT=>hT.symm))
  have hconst : Tendsto (fun _ : Finset good=>W g) atTop (𝓝 (W g)) := tendsto_const_nhds
  exact tendsto_nhds_unique hconst (hlim.congr fun T=>(habs T).symm)


/-- Intrinsic factorization for any genuinely generic cofinite fixed cusp vector. -/
theorem fixedCusp_intrinsicWhittakerFactorization
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ→*Circle) (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) R → R≤S → R≠⊥ → R=S)
    (hS₀ : S≠⊥)
    (f : squareCuspWithCharacter χ μ) (hf : cuspidalPeterssonVector χ μ f∈S)
    (hfixed : ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ k : finitePlaceIntegralSubgroup (n+1) v,
        cuspHilbertAction μ (Nat.succ_pos n) χ (placeGLEmbed (n+1) (.fin v) k.val)
          (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f)
    (hnon : ∃ g,globalWhittakerCoeff f.val.val.val g≠0) :
    ∃ good : Set (FinPlace K),good∈Filter.cofinite ∧
      ∃ (α : (v : good)→Fin (n+1)→ℂˣ)
        (U : (v : good)→FinitePlaceGL (n+1) v.val→ℂ),
        (∀ v : good,
          IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S)
            (cuspidalSummandAction μ χ S hS) v.val (SatakeParameter.ofInducingValues (α v)) ∧
          IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val) ∧
          U v 1=1 ∧ IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v) ∧
          HasMinusculeEigenvalues v.val (α v) (U v)) ∧
        (∀ (v : good) (g : AdelicGL (n+1) K),
          adelicGLEval (n+1) (.fin v.val) g=1 → ∀ x : FinitePlaceGL (n+1) v.val,
          globalWhittakerCoeff f.val.val.val (g*placeGLEmbed (n+1) (.fin v.val) x)=
            globalWhittakerCoeff f.val.val.val g*U v x) ∧
        ∀ g : AdelicGL (n+1) K, globalWhittakerCoeff f.val.val.val g=
          globalWhittakerCoeff f.val.val.val (clearFinitePlaces good g)*
            ∏ᶠ v : good,U v (adelicGLEval (n+1) (.fin v.val) g) := by
  classical
  have hp := cuspConstituent_cofiniteReciprocalParameter μ χ hχ S hS hmin hS₀
  unfold HasCofiniteReciprocalParameter at hp
  have hcond := RankinSelberg.eventually_isConductorZero_standardGeneric (K:=K) (n:=n+1)
  let good : Set (FinPlace K) := {v |
    ∃ α : Fin (n+1)→ℂˣ,
      IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) (cuspidalSummandAction μ χ S hS) v
        (SatakeParameter.ofInducingValues α) ∧
      IsConductorZero v (StandardCharacter.standardGenericCharacter (n:=n+1) v) ∧
      ∀ k : Hyperspecial (n+1) v,
        cuspHilbertAction μ (Nat.succ_pos n) χ (placeGLEmbed (n+1) (.fin v) k.val)
          (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f}
  have hg : good∈Filter.cofinite := by
    filter_upwards [hp,hcond,hfixed] with v hv hψ hfix
    obtain ⟨a,ha,_⟩ := hv
    obtain ⟨α,rfl⟩ := exists_inducing_values (n+1) a
    exact ⟨α,ha.1,hψ,hfix⟩
  choose α hA hψ hK using fun v : good=>v.property
  choose U hU1 hU hE hfac using fun v : good=>
    FixedCusp.exists_normalized_local_factor μ χ S hS v.val (α v) (hA v) (hψ v) f hf (hK v) hnon
  refine ⟨good,hg,α,U,fun v=>⟨hA v,hψ v,hU1 v,hU v,hE v⟩,hfac,?_⟩
  intro g
  exact whittaker_factorization_of_local good _ (continuous_globalWhittakerCoeff f.val.val.property.continuous)
    U hU1 (fun v=>(hU v).right) hfac g


set_option maxHeartbeats 900000 in
/-- Every nonzero irreducible summand of the genuine cuspidal spectrum has
a generic rapid Petersson representative with a genuine normalized
spherical Whittaker factor at every place of a cofinite set. Its actual
global Whittaker function is the restricted product of those factors
and the restriction to the remaining places. The parameters are the
native unordered eigenvalues of the representation, not parameters
chosen to fit the values of the function. -/
theorem cuspConstituent_exists_intrinsicWhittakerFactorization
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ→*Circle) (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) R → R≤S → R≠⊥ → R=S)
    (hS₀ : S≠⊥) :
    ∃ (f : squareCuspWithCharacter χ μ) (good : Set (FinPlace K)),
      good∈Filter.cofinite ∧ cuspidalPeterssonVector χ μ f∈S ∧
      cuspidalPeterssonVector χ μ f≠0 ∧ HasQuotientHeightMoments μ f.val.val.val ∧
      (∃ g,globalWhittakerCoeff f.val.val.val g≠0) ∧
      ∃ (α : (v : good)→Fin (n+1)→ℂˣ)
        (U : (v : good)→FinitePlaceGL (n+1) v.val→ℂ),
        (∀ v : good,
          IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S)
            (cuspidalSummandAction μ χ S hS) v.val (SatakeParameter.ofInducingValues (α v)) ∧
          IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val) ∧
          U v 1=1 ∧ IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v) ∧
          HasMinusculeEigenvalues v.val (α v) (U v)) ∧
        (∀ (v : good) (g : AdelicGL (n+1) K),
          adelicGLEval (n+1) (.fin v.val) g=1 → ∀ x : FinitePlaceGL (n+1) v.val,
          globalWhittakerCoeff f.val.val.val (g*placeGLEmbed (n+1) (.fin v.val) x)=
            globalWhittakerCoeff f.val.val.val g*U v x) ∧
        ∀ g : AdelicGL (n+1) K, globalWhittakerCoeff f.val.val.val g=
          globalWhittakerCoeff f.val.val.val (clearFinitePlaces good g)*
            ∏ᶠ v : good,U v (adelicGLEval (n+1) (.fin v.val) g) := by
  obtain ⟨f,hf,hne,hm,hfixed,hnon⟩ :=
    cuspConstituent_exists_cofiniteFixed_genericRapidVector μ (Nat.succ_pos n) χ hχ S hS hS₀
  obtain ⟨good,hgood,hfac⟩ :=
    fixedCusp_intrinsicWhittakerFactorization μ χ hχ S hS hmin hS₀ f hf hfixed hnon
  exact ⟨f,good,hgood,hf,hne,hm,hnon,hfac⟩


end TruthMines.Core.NumberTheory.Automorphic.Global
end
