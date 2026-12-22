import CasselsResidualOnlyPrereq
import CasselsKummerOleanPrereq
import CasselsUnramifiedModelScratch
import TruthMines.Core.NumberTheory.Arith.Places

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CasselsInertiaSpreadScratch CasselsCartierTransportScratch
open CasselsActualLocalizationScratch CasselsLocalResidualScratch CasselsPlaceNativeScratch
open CasselsCoefficientScratch (evalPair evalPair_equivariant)
open CasselsNativeUnramifiedKummerScratch
open CasselsActualKummerInertiaScratch CasselsFiniteNativeGlueScratch
open CasselsCoefficientScratch (unitRep_locallyConstant)
open CategoryTheory groupCohomology Filter
open scoped Classical Topology WeierstrassCurve.Affine

set_option autoImplicit false

noncomputable section
namespace CasselsCofiniteResidualScratch

variable (F : IntermediateField ℚ ℂ) [NumberField F]

/-- The place family includes all archimedean places, without imposing anything there. -/
theorem finite_of_eventually_zero {X : Place F → Type} [∀ v, Zero (X v)]
    (x : ∀ v, X v)
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      x (pPlace F i).place = 0) :
    {v | x v ≠ 0}.Finite := by
  let S : Set Nat.Primes := {p | ¬ ∀ i : qbar →+* Qpbar p, x (pPlace F i).place = 0}
  have hS : S.Finite := eventually_cofinite.mp h
  refine (places_finite hS).subset ?_
  rintro (v|v) hv
  · exact inf_mem_places v
  · apply (fin_mem_places v).2
    intro h'
    obtain ⟨i,hi⟩ := Local.exists_finPlace F v
    apply hv
    have hp : (pPlace F i).place = Place.fin v := congrArg Place.fin hi
    rw [← hp]
    exact h' i

/-- A single locally constant global function has no right-inertial variation
on any fixed completion away from finitely many rational primes. -/
theorem eventually_localized_right_invariant {Y : Type} (f : GK F → Y)
    (hf : IsLocallyConstant f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      ∀ (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
        (he : ∀ x : (pPlace F i).place.Completion,
          e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x),
      ∀ (s t : Field.absoluteGaloisGroup (pPlace F i).place.Completion),
        padicClosureAut F e he t ∈ inertia p →
        f (gkPlaceRestriction F (pPlace F i).place (s*t)) =
          f (gkPlaceRestriction F (pPlace F i).place s) := by
  let f' (x : Unit → GK F) := f (x ())
  have hf' : IsLocallyConstant f' := hf.comp_continuous (continuous_apply ())
  filter_upwards [globalCochain_arguments_eventually_invariant F f' hf'] with p hp i e he s t ht
  let j := carriedPoint F e
  let R := padicClosureLocal F e he
  have h := hp j (fun _ => R s) (fun _ => R t) (fun _ => ht)
  have hR (g : Field.absoluteGaloisGroup (pPlace F i).place.Completion) :
      resK F j (R g) = gkPlaceRestriction F (pPlace F i).place g :=
    padicClosureLocal_res F e he g
  simpa only [f',map_mul,hR] using h

variable (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ)

section UnitValues

variable {p : ℕ} [Fact p.Prime] {i : qbar →+* Qpbar p}
local notation "Kp" => Place.Completion (PPlace.place (pPlace F i))
local notation "v" => PPlace.place (pPlace F i)
local notation "G" => Field.absoluteGaloisGroup Kp
local notation "U" => placeUnits F v
local notation "V" => localPointTorsion F v W (m+1)

def carriedUnit (e : AlgebraicClosure Kp ≃+* Qpbar p) (u : U) : Qpbar p :=
  e (show Additive (AlgebraicClosure Kp)ˣ from u).toMul.val

theorem carriedUnit_sub (e : AlgebraicClosure Kp ≃+* Qpbar p) (x y : U) :
    carriedUnit F e (x-y) = carriedUnit F e x / carriedUnit F e y := by
  let x' : Additive (AlgebraicClosure Kp)ˣ := x
  let y' : Additive (AlgebraicClosure Kp)ˣ := y
  change e (x'-y').toMul.val = e x'.toMul.val / e y'.toMul.val
  rw [toMul_sub,Units.val_div_eq_div_val]
  exact map_div₀ e.toRingHom _ _

theorem eval_pow_one (e : AlgebraicClosure Kp ≃+* Qpbar p) (a : V) (b : localCartier F v W m) :
    (carriedUnit F e (evalPair V U a b))^(m+1) = 1 := by
  let b' : V →ₗ[ℤ] U := b
  have ha : (m+1) • a = 0 := Subtype.ext a.prop
  have hb : (m+1) • b' a = 0 := by rw [← map_nsmul,ha,map_zero]
  let u : Additive (AlgebraicClosure Kp)ˣ := b' a
  have hn : (m+1) • u = 0 := hb
  have hp : u.toMul.val ^ (m+1) = 1 := by
    have hv := congrArg (fun x : Additive (AlgebraicClosure Kp)ˣ => x.toMul.val) hn
    simpa only [toMul_nsmul,Units.val_pow_eq_pow_val,toMul_zero,Units.val_one] using hv
  change (e u.toMul.val)^(m+1) = 1
  rw [← map_pow,hp,map_one]

/-- A prime-to-residue-characteristic Cartier evaluation is an unramified
unit, and inertial actions on this value are trivial. -/
theorem eval_unit (e : AlgebraicClosure Kp ≃+* Qpbar p) (hm : ¬ p ∣ m+1) (a : V) (b : localCartier F v W m) :
    let x := carriedUnit F e (evalPair V U a b)
    x ∈ unram p ∧ ‖x‖ = 1 :=
  ⟨root_mem_unram hm (eval_pow_one F W m e a b),
    norm_one_of_pow_one (eval_pow_one F W m e a b) (Nat.succ_ne_zero m)⟩

theorem inertia_fixes_eval (e : AlgebraicClosure Kp ≃+* Qpbar p)
    (he : ∀ x : Kp, e (algebraMap Kp _ x) = completionPadicEmbedding F i x) (hm : ¬ p ∣ m+1) (a : V) (b : localCartier F v W m)
    (g : G) (hg : padicClosureAut F e he g ∈ inertia p) :
    (U).ρ g (evalPair V U a b) = evalPair V U a b := by
  apply Additive.toMul.injective
  apply Units.ext
  apply e.injective
  have h := (mem_unram p).1 (eval_unit F W m e hm a b).1
    (padicClosureAut F e he g) hg
  change e (CasselsUnitInflationScratch.closureAut Kp g
    ((show Additive (AlgebraicClosure Kp)ˣ from evalPair V U a b).toMul.val)) =
      carriedUnit F e (evalPair V U a b)
  change e (CasselsUnitInflationScratch.closureAut Kp g
    (e.symm (e (show Additive (AlgebraicClosure Kp)ˣ from evalPair V U a b).toMul.val))) =
      carriedUnit F e (evalPair V U a b) at h
  rw [e.symm_apply_apply] at h
  exact h

end UnitValues


/-- The chosen global cochains in the classical fixed-level formula.
The correction is data here, not a proof that it exists. -/
structure ResidualInput (n : ℕ) where
  lift : GK F → WTorsion W ((m+1)*n)
  liftLC : IsLocallyConstant lift
  boundary : GK F → GK F → WTorsion W (m+1)
  dual : GK F → coreCartier F W m
  dualLC : IsLocallyConstant dual
  dualCocycle : ∀ g h, dual (g*h) = dual g + (coreCartier F W m).ρ g (dual h)
  correction : GK F → GK F → coreUnits F
  correctionLC : IsLocallyConstant (fun p : GK F × GK F => correction p.1 p.2)
  correctionDiff : ∀ g h k, d₂ correction g h k =
    cup₂₁ (evalPair (WTorsion W (m+1)) (coreUnits F)) boundary dual g h k

abbrev torsionOrbit (v : Place F) (r : ℕ) :=
  repTorsion_locallyConstant (absPointRep F v.Completion W) r
    (absPointRep_locallyConstant F v.Completion W)

/-- Actual local Kummer lift and its exact corrected difference at one place. -/
structure ResidualLocal {n : ℕ} (hn : n ≠ 0)
    (d : ResidualInput F W m n) (v : Place F) where
  point : (W.toAffine⁄v.Completion).Point
  y : cocycles₁ (localPointTorsion F v W ((m+1)*n))
  kummer : (discreteH1Comparison (localPointTorsion F v W ((m+1)*n))
    (torsionOrbit F W v ((m+1)*n))
    (localPointKummerMap F v W ((m+1)*n) (mul_ne_zero (Nat.succ_ne_zero m) hn) point)).val =
      H1π _ y
  diff : Field.absoluteGaloisGroup v.Completion → localPointTorsion F v W (m+1)
  diffLC : IsLocallyConstant diff
  diffVal : ∀ g, (diff g).val =
    ((placeTorsionCoeff F v W ((m+1)*n)).hom (d.lift (gkPlaceRestriction F v g))).val - (y g).val
  diffBoundary : ∀ g h, d₁ diff g h = placeTorsionTwo F v W m d.boundary g h

def arithmeticResidual {n : ℕ} {hn : n ≠ 0}
    (d : ResidualInput F W m n) (v : Place F) (u : ResidualLocal F W m hn d v) :
    continuousCohomology 2 (discreteTopRep (placeUnits F v)) :=
  localizedActualResidualClass F v W m d.boundary d.dual d.dualLC d.dualCocycle
    d.correction d.correctionLC d.correctionDiff u.diff u.diffLC u.diffBoundary

variable (hZero :
  ∀ {p : ℕ} [Fact p.Prime] {i : qbar →+* Qpbar p},
    let B := (pPlace F i).place.Completion
    let A := AlgebraicClosure B
    let G := Field.absoluteGaloisGroup B
    ∀ (e : A ≃+* Qpbar p)
      (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x),
      localField F i ≤ unram p →
      ∀ (r : G → G → AbsoluteUnitTop B)
        (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
        (hd : ∀ s t u : G, (AbsoluteUnitTop B).ρ s (r t u) - r (s*t) u + r s (t*u) - r s t = 0),
      (∀ s t : G, let x := (show Additive Aˣ from r s t).toMul.val
        e x ∈ unram p ∧ ‖e x‖ = 1) →
      (∀ s t a b : G, padicClosureAut F e he a ∈ inertia p →
        padicClosureAut F e he b ∈ inertia p → r (s*a) (t*b) = r s t) →
      nativeAbsoluteUnitClass r hr hd = 0)

include hZero in
set_option maxHeartbeats 440000 in
theorem residual_eventually_zero {n : ℕ} {hn : n ≠ 0} (d : ResidualInput F W m n) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      ∀ u : ResidualLocal F W m hn d (pPlace F i).place,
        arithmeticResidual F W m d (pPlace F i).place u = 0 := by
  let C (x : Fin 2 → GK F) : qbarˣ :=
    (show Additive qbarˣ from d.correction (x 0) (x 1)).toMul
  have hpC : Continuous (fun z : Fin 2 → GK F => (z 0,z 1)) :=
    (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))
  have hC : IsLocallyConstant C := (d.correctionLC.comp_continuous hpC).comp Additive.toMul
  filter_upwards [eventually_localField_le_unram F,primes_eventually_coprime (Nat.succ_ne_zero m),
    eventually_completion_inertia_fixes_divisions F W (m+1) (Nat.succ_ne_zero m),
    eventually_localKummer_all_representatives_unramified F W ((m+1)*n)
      (mul_ne_zero (Nat.succ_ne_zero m) hn),
    eventually_localized_right_invariant F d.lift d.liftLC,
    eventually_localized_right_invariant F d.dual d.dualLC,
    localizedCochain_eventually_unramified F C hC]
    with p hbase hm hT hY hf hb hE i u
  obtain ⟨e,he,hER,hEV⟩ := hE i
  let v := (pPlace F i).place
  let G := Field.absoluteGaloisGroup v.Completion
  let A := absPointRep F v.Completion W
  let U := placeUnits F v
  let V := localPointTorsion F v W (m+1)
  let D := localCartier F v W m
  let I (s : G) := padicClosureAut F e he s ∈ inertia p
  let b := placeDualOne F v W m d.dual
  let E := placeUnitTwo F v d.correction
  let a := u.diff
  let β : V →ₗ[ℤ] D →ₗ[ℤ] U := evalPair V U
  let R := CasselsLocalResidualScratch.residual (A := V) (B := D) (C := U) β a b E
  have hmp : ¬ p.val ∣ m+1 := p.prop.coprime_iff_not_dvd.1 hm
  have hY0 (s : G) (hs : I s) : u.y s = 0 :=
    hY i e he u.point u.y u.kummer s (show CasselsKummerTransportScratch.padicClosureAut F e he s ∈ inertia p from hs)
  have hAr (s t : G) (ht : I t) : a (s*t) = a s := by
    apply Subtype.ext
    rw [u.diffVal,u.diffVal,hf i e he s t ht,
      cocycle_right_invariance _ u.y s t (hY0 t ht)]
  have hBr (s t : G) (ht : I t) : b (s*t) = b s := by
    change (placeCoreDualCoeff F v W m).hom (d.dual (gkPlaceRestriction F v (s*t))) =
      (placeCoreDualCoeff F v W m).hom (d.dual (gkPlaceRestriction F v s))
    rw [hb i e he s t ht]
  have hEr (s t x y : G) (hx : I x) (hy : I y) : E (s*x) (t*y) = E s t := by
    have he' (j : Fin 2) : padicClosureAut F e he (![x,y] j) ∈ inertia p := by
      fin_cases j <;> assumption
    have eq := hER ![s,t] ![x,y] he'
    let ρ := gkPlaceRestriction F v
    let toUnits : Additive qbarˣ ≃ qbarˣ := Additive.toMul
    have eq' : (show Additive qbarˣ from d.correction (ρ (s*x)) (ρ (t*y))) =
        (show Additive qbarˣ from d.correction (ρ s) (ρ t)) := by
      apply toUnits.injective
      simpa only [toUnits,ρ,C,Matrix.cons_val_zero,Matrix.cons_val_one] using eq
    exact congrArg (placeUnitsCoeff F v).hom eq'
  have hEvalE (s t : G) :
      carriedUnit F e (E s t) ∈ unram p ∧ ‖carriedUnit F e (E s t)‖ = 1 := by
    let ρ := gkPlaceRestriction F v
    have hu : carriedUnit F e (E s t) =
        carriedPoint F e (show Additive qbarˣ from d.correction (ρ s) (ρ t)).toMul.val := rfl
    rw [hu]
    simpa only [ρ,C,Matrix.cons_val_zero,Matrix.cons_val_one] using hEV (![s,t] : Fin 2 → G)
  have hTriv (g : G) (hg : I g) (z : V) : V.ρ g z = z := by
    apply Subtype.ext
    change A.ρ g z.val = z.val
    apply hT i e he g (show CasselsKummerTransportScratch.padicClosureAut F e he g ∈ inertia p from hg)
    have hz : (m+1) • z.val = 0 := z.prop
    change (m+1) • (A.ρ g z.val) = (m+1) • z.val
    rw [← map_nsmul,hz,map_zero]
  have hDual (g : G) (hg : I g) (z : D) : D.ρ g z = z := by
    change (show V →ₗ[ℤ] U from D.ρ g z) = (show V →ₗ[ℤ] U from z)
    apply LinearMap.ext
    intro x
    change β x (D.ρ g z) = β x z
    calc
      _ = β (V.ρ g x) (D.ρ g z) := by rw [hTriv g hg x]
      _ = U.ρ g (β x z) := evalPair_equivariant V U g x z
      _ = _ := inertia_fixes_eval F W m e he hmp x z g hg
  have hR (s t x y : G) (hx : I x) (hy : I y) :
      R (s*x) (t*y) = R s t := by
    simp only [R,CasselsLocalResidualScratch.residual,cup₁₁,hAr s x hx,hBr t y hy,hEr s t x y hx hy,
      map_mul,Module.End.mul_apply,hDual x hx (b t)]
  have hVal (s t : G) :
      carriedUnit F e (R s t) ∈ unram p ∧
        ‖carriedUnit F e (R s t)‖ = 1 := by
    let z := β (a s) (D.ρ s (b t))
    let x := carriedUnit F (i := i) e z
    let y := carriedUnit F (i := i) e (E s t)
    have hEval : x ∈ unram p.val ∧ ‖x‖ = 1 :=
      eval_unit F W m (i := i) e hmp (a s) (D.ρ s (b t))
    have hE' : y ∈ unram p.val ∧ ‖y‖ = 1 := hEvalE s t
    have heq : carriedUnit F (i := i) e (R s t) = x/y :=
      carriedUnit_sub F (i := i) e z (E s t)
    rw [heq]
    exact ⟨(unram p.val).div_mem hEval.1 hE'.1, by rw [norm_div,hEval.2,hE'.2,div_one]⟩
  have hbl : IsLocallyConstant b :=
    (d.dualLC.comp_continuous (gkPlaceRestriction F v).continuous).comp
      (placeCoreDualCoeff F v W m).hom
  have hEl : IsLocallyConstant (fun z : G × G => E z.1 z.2) :=
    (d.correctionLC.comp_continuous
      (((gkPlaceRestriction F v).continuous.comp continuous_fst).prodMk
        ((gkPlaceRestriction F v).continuous.comp continuous_snd))).comp (placeUnitsCoeff F v).hom
  have hβ := evalPair_equivariant V U
  have hVLC := torsionOrbit F W v (m+1)
  have hULC := unitRep_locallyConstant v.Completion
  have hlc := (cup_locallyConstant_from_left_and_target β hβ hVLC hULC a u.diffLC b hbl).sub hEl
  have hPrim (s t g : G) : d₂ E s t g = cup₂₁ β (d₁ a) b s t g := by
    change d₂ (placeUnitTwo F v d.correction) s t g = _
    rw [placeUnitTwo_commutes_d₂,d.correctionDiff,← placeCup₂₁]
    simp only [cup₂₁]
    have hEq : d₁ (A := V) a s t = placeTorsionTwo F v W m d.boundary s t :=
      u.diffBoundary s t
    exact congrArg (fun x : V => β x (D.ρ (s*t) (b g))) hEq.symm
  have hDiff := residual_d₂_zero β hβ a b (placeDualOne_cocycle F v W m d.dual d.dualCocycle)
    E hPrim
  have h0 := hZero (i := i) e he (hbase i)
    R hlc hDiff hVal hR
  unfold arithmeticResidual localizedActualResidualClass placeNativeResidualClass
  unfold nativeAbsoluteUnitClass at h0
  exact h0

include hZero in
/-- Whenever the global cochain correction and compatible local Kummer
lifts are chosen, the actual fixed-level local Brauer classes have finite
support over the full place type, including the archimedean places. -/
theorem fixedLevel_residual_finite_support {n : ℕ} {hn : n ≠ 0}
    (d : ResidualInput F W m n) (lifts : ∀ v, ResidualLocal F W m hn d v) :
    {v | arithmeticResidual F W m d v (lifts v) ≠ 0}.Finite := by
  apply finite_of_eventually_zero F (fun v => arithmeticResidual F W m d v (lifts v))
  exact (residual_eventually_zero F W m hZero d).mono fun p hp i => hp i (lifts _)

#print axioms fixedLevel_residual_finite_support

end CasselsCofiniteResidualScratch
