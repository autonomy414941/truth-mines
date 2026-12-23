module

public import Mathlib.Algebra.Ring.Action.Basic
public import TruthMines.Core.NumberTheory.PadicHodge.BDeRham

/-!
# Functoriality of the ring `B_dR⁺`

A ring homomorphism `f : R → S` between `p`-adically complete rings induces ring homomorphisms of
the tilts, of the rings `W(R♭)` and `W(R♭)[1/p]`, and of the rings `B_dR⁺`, all compatible with
Fontaine's map `θ`. In particular a group which acts on `R` acts on `B_dR⁺`.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] [Fact ¬IsUnit (p : T)]
  [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S]
  [IsAdicComplete (span {(p : T)}) T]

/-! ### The tilt -/

omit [Fact p.Prime] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
  [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] in
variable (p) in
theorem span_le_comap (f : R →+* S) : span {(p : R)} ≤ (span {(p : S)}).comap f := by
  rw [span_singleton_le_iff_mem, mem_comap, map_natCast]
  exact mem_span_singleton_self _

variable (p) in
/-- The map induced on tilts. -/
noncomputable def tiltMap (f : R →+* S) : PreTilt R p →+* PreTilt S p :=
  Perfection.map p (Ideal.quotientMap (span {(p : S)}) f (span_le_comap p f) :
    ModP R p →+* ModP S p)

omit [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] in
theorem coeff_tiltMap (f : R →+* S) (x : PreTilt R p) (n : ℕ) :
    PreTilt.coeff n (tiltMap p f x) =
      Ideal.quotientMap (span {(p : S)}) f (span_le_comap p f) (PreTilt.coeff n x) := rfl

@[simp]
theorem untiltRoot_tiltMap (f : R →+* S) (x : PreTilt R p) (n : ℕ) :
    untiltRoot n (tiltMap p f x) = f (untiltRoot n x) :=
  untiltRoot_eq_of_coeff_eq (f := fun n => f (untiltRoot n x))
    (fun n => by rw [← map_pow, untiltRoot_succ_pow])
    (fun n => by rw [coeff_tiltMap, ← mk_untiltRoot, Ideal.quotientMap_mk]) n

@[simp]
theorem untilt_tiltMap (f : R →+* S) (x : PreTilt R p) :
    (tiltMap p f x).untilt = f x.untilt := by
  rw [← untiltRoot_zero, untiltRoot_tiltMap, untiltRoot_zero]

/-! ### Witt vectors -/

variable (p) in
/-- The map `W(R♭) → W(S♭)` induced by `f`. -/
noncomputable def wittMap (f : R →+* S) :
    WittVector p (PreTilt R p) →+* WittVector p (PreTilt S p) :=
  WittVector.map (tiltMap p f)

omit [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] in
@[simp]
theorem wittMap_teichmuller (f : R →+* S) (x : PreTilt R p) :
    wittMap p f (teichmuller p x) = teichmuller p (tiltMap p f x) :=
  WittVector.map_teichmuller _ _ _

/-- Fontaine's map `θ` is functorial. -/
@[simp]
theorem fontaineTheta_wittMap (f : R →+* S) (x : WittVector p (PreTilt R p)) :
    fontaineTheta S p (wittMap p f x) = f (fontaineTheta R p x) := by
  rw [IsHausdorff.eq_iff_smodEq (I := span {(p : S)})]
  intro n
  have hnil : IsNilpotent (p : S ⧸ span {(p : S)} ^ n) := by
    refine ⟨n, ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk (span {(p : S)} ^ n)), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (mem_span_singleton_self _) n
  have h := WittVector.eq_of_apply_teichmuller_eq
    (((Ideal.Quotient.mk (span {(p : S)} ^ n)).comp (fontaineTheta S p)).comp (wittMap p f))
    (((Ideal.Quotient.mk (span {(p : S)} ^ n)).comp f).comp (fontaineTheta R p)) hnil
    (fun y => by simp)
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, ← Ideal.Quotient.eq]
  exact congrArg (fun φ => φ x) h

/-! ### Inverting `p` -/

local notation "Wₚ(" A ")" => Localization.Away (p : WittVector p (PreTilt A p))

variable (p) in
/-- The map `R[1/p] → S[1/p]` induced by `f`. -/
noncomputable def invertPMap (f : R →+* S) :
    Localization.Away (p : R) →+* Localization.Away (p : S) :=
  Localization.awayLift ((algebraMap S _).comp f) (p : R)
    (by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : S)) (p : S))

omit [Fact p.Prime] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
  [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] in
theorem invertPMap_algebraMap (f : R →+* S) (x : R) :
    invertPMap p f (algebraMap R _ x) = algebraMap S _ (f x) :=
  IsLocalization.Away.lift_eq (p : R) (by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : S)) (p : S)) x

variable (p) in
/-- The map `W(R♭)[1/p] → W(S♭)[1/p]` induced by `f`. -/
noncomputable def wittInvertPMap (f : R →+* S) : Wₚ(R) →+* Wₚ(S) := invertPMap p (wittMap p f)

omit [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] in
@[simp]
theorem wittInvertPMap_algebraMap (f : R →+* S) (x : WittVector p (PreTilt R p)) :
    wittInvertPMap p f (algebraMap _ Wₚ(R) x) = algebraMap _ Wₚ(S) (wittMap p f x) :=
  invertPMap_algebraMap _ x

theorem fontaineThetaInvertP_wittInvertPMap (f : R →+* S) (x : Wₚ(R)) :
    fontaineThetaInvertP S p (wittInvertPMap p f x) =
      invertPMap p f (fontaineThetaInvertP R p x) := by
  have h : (fontaineThetaInvertP S p).comp (wittInvertPMap p f) =
      (invertPMap p f).comp (fontaineThetaInvertP R p) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p))) ?_
    ext x
    simp [invertPMap_algebraMap]
  exact congrArg (fun φ => φ x) h

theorem ker_le_comap_wittInvertPMap (f : R →+* S) :
    RingHom.ker (fontaineThetaInvertP R p) ≤
      (RingHom.ker (fontaineThetaInvertP S p)).comap (wittInvertPMap p f) := fun x hx => by
  rw [mem_comap, RingHom.mem_ker, fontaineThetaInvertP_wittInvertPMap, RingHom.mem_ker.1 hx,
    map_zero]

/-! ### The ring `B_dR⁺` -/

theorem ker_pow_le_comap (f : R →+* S) (n : ℕ) :
    RingHom.ker (fontaineThetaInvertP R p) ^ n ≤
      (RingHom.ker (fontaineThetaInvertP S p) ^ n).comap (wittInvertPMap p f) :=
  (Ideal.pow_right_mono (ker_le_comap_wittInvertPMap f) n).trans (Ideal.le_comap_pow _ n)

/-- The projection of `B_dR⁺` to `W(R♭)[1/p] / (ker θ) ^ n`. -/
noncomputable def evalBDeRhamPlus (n : ℕ) :
    BDeRhamPlus R p →+* Wₚ(R) ⧸ RingHom.ker (fontaineThetaInvertP R p) ^ n :=
  (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n).toRingHom

theorem ext_evalBDeRhamPlus {x y : BDeRhamPlus R p}
    (h : ∀ n, evalBDeRhamPlus n x = evalBDeRhamPlus n y) : x = y :=
  AdicCompletion.ext_evalₐ (I := RingHom.ker (fontaineThetaInvertP R p)) (x := x) (y := y) h

@[simp]
theorem evalBDeRhamPlus_toBDeRhamPlus (n : ℕ) (x : Wₚ(R)) :
    evalBDeRhamPlus n (toBDeRhamPlus R p x) = Ideal.Quotient.mk _ x :=
  AdicCompletion.evalₐ_of _ n x

theorem thetaDeRham_congr (K : Type*) [CommRing K] [Algebra R K] [IsLocalization.Away (p : R) K]
    {x y : BDeRhamPlus R p} (h : evalBDeRhamPlus 1 x = evalBDeRhamPlus 1 y) :
    thetaDeRham R p K x = thetaDeRham R p K y := by
  have h1 : AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p)) x =
      AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p)) y :=
    congrArg (Ideal.Quotient.factor (by simp)) h
  exact congrArg (fun z => IsLocalization.algEquiv (Submonoid.powers (p : R))
    (Localization.Away (p : R)) K (RingHom.kerLift (fontaineThetaInvertP R p) z)) h1

theorem factorPow_evalBDeRhamPlus {m n : ℕ} (hmn : m ≤ n) (x : BDeRhamPlus R p) :
    Ideal.Quotient.factorPow _ hmn (evalBDeRhamPlus n x) = evalBDeRhamPlus m x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective (RingHom.ker (fontaineThetaInvertP R p)) _ x
  change Ideal.Quotient.factorPow _ hmn (AdicCompletion.evalₐ _ n (AdicCompletion.mk _ _ a)) =
    AdicCompletion.evalₐ _ m (AdicCompletion.mk _ _ a)
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk _ hmn a

variable (p) in
/-- The map `B_dR⁺(R) → B_dR⁺(S)` induced by `f`. -/
noncomputable def bDeRhamPlusMap (f : R →+* S) : BDeRhamPlus R p →+* BDeRhamPlus S p :=
  AdicCompletion.liftRingHom (RingHom.ker (fontaineThetaInvertP S p))
    (fun n => (Ideal.quotientMap _ (wittInvertPMap p f) (ker_pow_le_comap f n)).comp
      (evalBDeRhamPlus n))
    (fun {m n} hmn => by
      ext x
      simp only [RingHom.comp_apply]
      rw [← factorPow_evalBDeRhamPlus hmn x]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalBDeRhamPlus n x)
      rw [← ha]
      rfl)

@[simp]
theorem evalBDeRhamPlus_map (f : R →+* S) (n : ℕ) (x : BDeRhamPlus R p) :
    evalBDeRhamPlus n (bDeRhamPlusMap p f x) =
      Ideal.quotientMap _ (wittInvertPMap p f) (ker_pow_le_comap f n) (evalBDeRhamPlus n x) :=
  AdicCompletion.evalₐ_liftRingHom _ _ _ n x

@[simp]
theorem bDeRhamPlusMap_toBDeRhamPlus (f : R →+* S) (x : Wₚ(R)) :
    bDeRhamPlusMap p f (toBDeRhamPlus R p x) = toBDeRhamPlus S p (wittInvertPMap p f x) :=
  ext_evalBDeRhamPlus fun n => by simp

variable (R p) in
/-- The canonical map `W(R♭) → B_dR⁺`. -/
noncomputable def wittToBDeRhamPlus : WittVector p (PreTilt R p) →+* BDeRhamPlus R p :=
  (toBDeRhamPlus R p).comp (algebraMap _ _)

@[simp]
theorem bDeRhamPlusMap_wittToBDeRhamPlus (f : R →+* S) (x : WittVector p (PreTilt R p)) :
    bDeRhamPlusMap p f (wittToBDeRhamPlus R p x) = wittToBDeRhamPlus S p (wittMap p f x) := by
  simp [wittToBDeRhamPlus]

@[simp]
theorem thetaDeRham_wittToBDeRhamPlus (K : Type*) [CommRing K] [Algebra R K]
    [IsLocalization.Away (p : R) K] (x : WittVector p (PreTilt R p)) :
    thetaDeRham R p K (wittToBDeRhamPlus R p x) = algebraMap R K (fontaineTheta R p x) :=
  thetaDeRham_algebraMap K x

variable (R p) in
theorem bDeRhamPlusMap_id : bDeRhamPlusMap p (RingHom.id R) = RingHom.id (BDeRhamPlus R p) := by
  have h1 : tiltMap p (RingHom.id R) = RingHom.id (PreTilt R p) :=
    RingHom.ext fun x => ext_untiltRoot fun n => by simp
  have h2 : wittMap p (RingHom.id R) = RingHom.id _ := by
    rw [wittMap, h1, WittVector.map_id]
  have h3 : wittInvertPMap p (RingHom.id R) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
      (RingHom.ext fun x => by simp [h2])
  refine RingHom.ext fun x => ext_evalBDeRhamPlus fun n => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalBDeRhamPlus n x)
  rw [evalBDeRhamPlus_map, RingHom.id_apply, ← ha, Ideal.quotientMap_mk, h3, RingHom.id_apply]

theorem bDeRhamPlusMap_comp (g : S →+* T) (f : R →+* S) :
    bDeRhamPlusMap p (g.comp f) = (bDeRhamPlusMap p g).comp (bDeRhamPlusMap p f) := by
  have h1 : tiltMap p (g.comp f) = (tiltMap p g).comp (tiltMap p f) :=
    RingHom.ext fun x => ext_untiltRoot fun n => by simp
  have h2 (x : WittVector p (PreTilt R p)) :
      wittMap p (g.comp f) x = wittMap p g (wittMap p f x) := by
    ext n
    simp [wittMap, h1, WittVector.map_coeff]
  have h3 : wittInvertPMap p (g.comp f) = (wittInvertPMap p g).comp (wittInvertPMap p f) :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
      (RingHom.ext fun x => by simp [h2])
  refine RingHom.ext fun x => ext_evalBDeRhamPlus fun n => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalBDeRhamPlus n x)
  rw [RingHom.comp_apply, evalBDeRhamPlus_map, evalBDeRhamPlus_map, evalBDeRhamPlus_map, ← ha,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, h3, RingHom.comp_apply]

section Theta

variable {K L : Type*} [CommRing K] [Algebra R K] [IsLocalization.Away (p : R) K]
  [CommRing L] [Algebra S L] [IsLocalization.Away (p : S) L]

/-- The map `θ` on `B_dR⁺` is functorial. -/
theorem thetaDeRham_map (f : R →+* S) (fK : K →+* L)
    (hf : ∀ x, fK (algebraMap R K x) = algebraMap S L (f x)) (x : BDeRhamPlus R p) :
    thetaDeRham S p L (bDeRhamPlusMap p f x) = fK (thetaDeRham R p K x) := by
  have key (y : Localization.Away (p : R)) :
      IsLocalization.algEquiv (Submonoid.powers (p : S)) (Localization.Away (p : S)) L
        (invertPMap p f y) =
      fK (IsLocalization.algEquiv (Submonoid.powers (p : R)) (Localization.Away (p : R)) K y) := by
    have h : ((IsLocalization.algEquiv (Submonoid.powers (p : S)) (Localization.Away (p : S)) L :
          _ ≃ₐ[S] L) : _ →+* L).comp (invertPMap p f) =
        fK.comp ((IsLocalization.algEquiv (Submonoid.powers (p : R))
          (Localization.Away (p : R)) K : _ ≃ₐ[R] K) : _ →+* K) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (p : R)) (RingHom.ext fun x => ?_)
      simp [invertPMap_algebraMap, hf]
    exact congrArg (fun φ => φ y) h
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalBDeRhamPlus 1 x)
  have h1 : thetaDeRham R p K x = thetaDeRham R p K (toBDeRhamPlus R p a) :=
    thetaDeRham_congr K (by rw [← ha, evalBDeRhamPlus_toBDeRhamPlus])
  have h2 : thetaDeRham S p L (bDeRhamPlusMap p f x) =
      thetaDeRham S p L (bDeRhamPlusMap p f (toBDeRhamPlus R p a)) :=
    thetaDeRham_congr L (by
      rw [evalBDeRhamPlus_map, evalBDeRhamPlus_map, ← ha, evalBDeRhamPlus_toBDeRhamPlus])
  rw [h1, h2, bDeRhamPlusMap_toBDeRhamPlus, thetaDeRham_toBDeRhamPlus, thetaDeRham_toBDeRhamPlus,
    fontaineThetaInvertP_wittInvertPMap, key]

end Theta

/-! ### Group actions -/

section Action

variable {G : Type*} [Monoid G] [MulSemiringAction G R]

/-- A monoid acting on `R` acts on `B_dR⁺`. -/
noncomputable instance : MulSemiringAction G (BDeRhamPlus R p) where
  smul g x := bDeRhamPlusMap p (MulSemiringAction.toRingHom G R g) x
  one_smul x := by
    change bDeRhamPlusMap p (MulSemiringAction.toRingHom G R 1) x = x
    have h : MulSemiringAction.toRingHom G R 1 = RingHom.id R := RingHom.ext (one_smul G)
    rw [h, bDeRhamPlusMap_id, RingHom.id_apply]
  mul_smul g h x := by
    change bDeRhamPlusMap p (MulSemiringAction.toRingHom G R (g * h)) x = _
    have hgh : MulSemiringAction.toRingHom G R (g * h) =
        (MulSemiringAction.toRingHom G R g).comp (MulSemiringAction.toRingHom G R h) :=
      RingHom.ext (mul_smul g h)
    rw [hgh, bDeRhamPlusMap_comp]
    rfl
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- The map `θ : B_dR⁺ → K` is equivariant. -/
theorem thetaDeRham_smul {K : Type*} [CommRing K] [Algebra R K] [IsLocalization.Away (p : R) K]
    [MulSemiringAction G K] (hK : ∀ (g : G) (x : R), algebraMap R K (g • x) = g • algebraMap R K x)
    (g : G) (x : BDeRhamPlus R p) :
    thetaDeRham R p K (g • x) = g • thetaDeRham R p K x :=
  thetaDeRham_map (MulSemiringAction.toRingHom G R g) (MulSemiringAction.toRingHom G K g)
    (fun x => (hK g x).symm) x

end Action

end TruthMines.Core.NumberTheory.PadicHodge
