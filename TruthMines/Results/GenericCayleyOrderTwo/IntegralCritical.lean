module

public import TruthMines.Results.GenericCayleyOrderTwo.FinitePrecision
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-! Integral reduction of degree-zero critical groups, and doubling on their
binary quotients. The free degree factor is never included. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open scoped Classical BigOperators
open AddMonoidAlgebra

abbrev Multiple (m : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom m : A →+ A).range

abbrev ModMultiple (m : ℕ) (A : Type*) [AddCommGroup A] := A ⧸ Multiple m A

abbrev ResidueGroup (k : ℕ) (A : Type*) [AddCommGroup A] := ModMultiple (2^k) A

theorem multiple_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (e : A ≃+ B) : (Multiple m A).map e.toAddMonoidHom = Multiple m B := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨e x,by change m • e x = e (m • x); rw [map_nsmul]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨m • e.symm x,⟨_,rfl⟩,by change e (m • e.symm x)=m • x; simp⟩

def modMultipleCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (e : A ≃+ B) : ModMultiple m A ≃+ ModMultiple m B :=
  QuotientAddGroup.congr _ _ e (multiple_map m e)

def multipleCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (e : A ≃+ B) : Multiple m A ≃+ Multiple m B :=
  { toEquiv := by
      apply Equiv.subtypeEquiv e.toEquiv
      intro a
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨e x,by change m • e x=e (m • x); rw [map_nsmul]⟩
      · rintro ⟨x,hx⟩
        refine ⟨e.symm x,?_⟩
        change m • e.symm x=a
        apply e.injective
        rw [map_nsmul,e.apply_symm_apply]
        exact hx
    map_add' x y := by apply Subtype.ext; exact map_add e x.val y.val }

def reduceAug (n d : ℕ) : AugZero ℤ d →+ AugZero (Residue n) d where
  toFun a := ⟨reduceInt (n+1) a.val,by
    change augment (reduceInt (n+1) a.val)=0
    rw [augment_reduceInt (n+1) a.val,show augment a.val=0 from a.property,map_zero]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _

theorem reduceAug_surjective (n d : ℕ) : Function.Surjective (reduceAug n d) := by
  intro a
  obtain ⟨b,hb⟩ := reduceInt_surjective n d a.val
  have hdeg : Int.castRingHom (Residue n) (augment b) = 0 := by
    rw [← augment_reduceInt (n+1) b,hb]
    exact a.property
  refine ⟨⟨b-single 0 (augment b),by change augment (b-single 0 (augment b))=0; simp⟩,?_⟩
  apply Subtype.ext
  change reduceInt (n+1) (b-single 0 (augment b))=a.val
  rw [map_sub,hb]
  have hzero : reduceInt (n+1) (single (0:Vertex d) (augment b))=0 := by
    change AddMonoidAlgebra.mapRingHom _ (Int.castRingHom (Residue n)) _ = _
    rw [AddMonoidAlgebra.mapRingHom_single,hdeg,AddMonoidAlgebra.single_zero]
  rw [hzero,sub_zero]

theorem reduceAug_eq_zero (n d : ℕ) (a : AugZero ℤ d) :
    reduceAug n d a=0 ↔ ∃ b : AugZero ℤ d, a=2^(n+1) • b := by
  constructor
  · intro h
    have hz : reduceInt (n+1) a.val=0 := congrArg Subtype.val h
    obtain ⟨b,hb⟩ := (reduceInt_eq_zero_iff _ _).mp hz
    have hba : augment b=0 := scaled_aug_zero _ _ b hb a.property
    refine ⟨⟨b,hba⟩,?_⟩
    apply Subtype.ext
    change a.val=(2^(n+1):ℕ) • b
    simpa [nsmul_eq_mul,Nat.cast_pow] using hb
  · rintro ⟨b,rfl⟩
    apply Subtype.ext
    change reduceInt (n+1) ((2^(n+1):ℕ) • b.val)=0
    apply (reduceInt_eq_zero_iff _ _).mpr
    exact ⟨b.val,by simp [nsmul_eq_mul,Nat.cast_pow]⟩

theorem reduceAug_lap (n : ℕ) {d : ℕ} (w : Vertex d → ℕ) (x : BRing ℤ d) :
    reduceAug n d (ringIntoAugZero (ringLaplacian ℤ w) (ringLaplacian_aug w) x) =
      ringIntoAugZero (ringLaplacian (Residue n) w) (ringLaplacian_aug w) (reduceInt (n+1) x) := by
  apply Subtype.ext
  change reduceInt (n+1) (ringLaplacian ℤ w*x) = _
  rw [map_mul,reduceInt_laplacian]
  rfl

def integral_aug_mod (n : ℕ) {d : ℕ} (w : Vertex d → ℕ) :
    ResidueGroup (n+1) (AugCokernel (ringLaplacian ℤ w) (ringLaplacian_aug w)) ≃+
      AugCokernel (ringLaplacian (Residue n) w) (ringLaplacian_aug w) := by
  let LZ := ringIntoAugZero (ringLaplacian ℤ w) (ringLaplacian_aug w)
  let Ln := ringIntoAugZero (ringLaplacian (Residue n) w) (ringLaplacian_aug w)
  let qZ := QuotientAddGroup.mk' LZ.range
  let qn := QuotientAddGroup.mk' Ln.range
  let f := reduceAug n d
  have hkill : LZ.range ≤ (qn.comp f).ker := by
    rintro _ ⟨x,rfl⟩
    change qn (f (LZ x))=0
    rw [reduceAug_lap]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  let F := QuotientAddGroup.lift LZ.range (qn.comp f) hkill
  have hf (a : AugZero ℤ d) : F (qZ a)=qn (f a) := rfl
  have hsurj : Function.Surjective F := by
    intro a
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective Ln.range a
    obtain ⟨c,rfl⟩ := reduceAug_surjective n d b
    exact ⟨qZ c,hf c⟩
  have hpow (a : AugZero (Residue n) d) : (2^(n+1):ℕ) • a=0 := by
    apply Subtype.ext
    change ((2^(n+1):ℕ) • a.val : BRing (Residue n) d)=0
    rw [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,residue_two_pow_zero,zero_mul]
  have hker : F.ker = Multiple (2^(n+1)) (AugCokernel (ringLaplacian ℤ w) (ringLaplacian_aug w)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective LZ.range a
      change F (qZ x)=0 at ha
      rw [hf] at ha
      obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp ha
      obtain ⟨z,rfl⟩ := reduceInt_surjective n d y
      have hz : f (x-LZ z)=0 := by
        rw [map_sub,reduceAug_lap]
        exact sub_eq_zero.mpr hy.symm
      obtain ⟨b,hb⟩ := (reduceAug_eq_zero n d _).mp hz
      refine ⟨qZ b,?_⟩
      change (2^(n+1):ℕ) • qZ b=qZ x
      rw [← map_nsmul,← hb,map_sub]
      have hz0 : qZ (LZ z)=0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,rfl⟩
      rw [hz0,sub_zero]
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective LZ.range a
      change F ((2^(n+1):ℕ) • qZ x)=0
      rw [map_nsmul,hf,← map_nsmul,hpow,map_zero]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F hsurj)

def integral_critical_mod (n : ℕ) {d : ℕ} (w : Vertex d → ℕ) :
    ResidueGroup (n+1) (CriticalGroup w) ≃+ CriticalCokernel (Residue n) w :=
  (modMultipleCongr _ (augCokernel_laplacian (R := ℤ) w).symm).trans
    ((integral_aug_mod n w).trans (augCokernel_laplacian w))

/-- Doubling in the quotient with doubled relation subgroup loses exactly
one binary digit; no appeal to classification of finite Abelian groups. -/
def double_quotient_mod (n : ℕ) {D : Type*} [AddCommGroup D]
    (M : AddSubgroup D) (hinj : Function.Injective (fun x : D => (2:ℕ) • x)) :
    ResidueGroup n (D ⧸ M) ≃+ Multiple 2 (ResidueGroup (n+1) (D ⧸ M.map (nsmulAddMonoidHom 2))) := by
  let N := M.map (nsmulAddMonoidHom 2)
  let qA := QuotientAddGroup.mk' M
  let qB := QuotientAddGroup.mk' N
  let q := QuotientAddGroup.mk' (Multiple (2^(n+1)) (D ⧸ N))
  let f : D →+ Multiple 2 (ResidueGroup (n+1) (D ⧸ N)) :=
    { toFun x := ⟨2 • q (qB x),⟨q (qB x),rfl⟩⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' a b := by apply Subtype.ext; simp [nsmul_add] }
  have hkill : M ≤ f.ker := by
    intro x hx
    apply Subtype.ext
    change 2 • q (qB x)=0
    rw [← map_nsmul,← map_nsmul]
    have h : qB (2 • x)=0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,hx,rfl⟩
    rw [h,map_zero]
  let F := QuotientAddGroup.lift M f hkill
  have hf (x : D) : F (qA x)=f x := rfl
  have hsurj : Function.Surjective F := by
    rintro ⟨y,⟨z,hz⟩⟩
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective N b
    refine ⟨qA a,?_⟩
    apply Subtype.ext
    change 2 • q (qB a)=y
    exact hz
  have hker : F.ker = Multiple (2^n) (D ⧸ M) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective M a
      have h : 2 • q (qB x)=0 := congrArg Subtype.val (show F (qA x)=0 from ha)
      rw [← map_nsmul] at h
      obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective N y
      change (2^(n+1):ℕ) • qB z = 2 • qB x at hy
      rw [← map_nsmul,← map_nsmul] at hy
      have hz : qB (2 • x - (2^(n+1):ℕ) • z)=0 := by rw [map_sub,hy,sub_self]
      obtain ⟨t,ht,hteq⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
      change (2:ℕ) • t = 2 • x - (2^(n+1):ℕ) • z at hteq
      have h2 : (2:ℕ) • t = 2 • (x-(2^n:ℕ) • z) := by
        rw [hteq,nsmul_sub,← mul_nsmul,pow_succ',Nat.mul_comm 2]
      have ht' := hinj h2
      refine ⟨qA z,?_⟩
      change (2^n:ℕ) • qA z=qA x
      have hqt : qA t=0 := (QuotientAddGroup.eq_zero_iff _).mpr ht
      rw [ht',map_sub,map_nsmul] at hqt
      exact (sub_eq_zero.mp hqt).symm
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective M a
      change F ((2^n:ℕ) • qA x)=0
      rw [map_nsmul,hf]
      apply Subtype.ext
      change (2^n:ℕ) • (2 • q (qB x))=0
      rw [← mul_nsmul,← pow_succ',← map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨qB x,rfl⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F hsurj)

theorem aug_double_injective (d : ℕ) : Function.Injective (fun x : AugZero ℤ d => (2:ℕ) • x) := by
  intro a b h
  apply Subtype.ext
  apply two_int_mul_injective d
  have h' := congrArg Subtype.val h
  change (2:ℕ) • a.val=2 • b.val at h'
  simpa [nsmul_eq_mul] using h'

theorem double_lap_range {d : ℕ} (w : Vertex d → ℕ) :
    (ringIntoAugZero (ringLaplacian ℤ w) (ringLaplacian_aug w)).range.map (nsmulAddMonoidHom 2) =
    (ringIntoAugZero (ringLaplacian ℤ (fun y => 2*w y)) (ringLaplacian_aug _)).range := by
  have h (a : BRing ℤ d) : (2:ℕ) • ringIntoAugZero (ringLaplacian ℤ w) (ringLaplacian_aug w) a =
      ringIntoAugZero (ringLaplacian ℤ (fun y => 2*w y)) (ringLaplacian_aug _) a := by
    apply Subtype.ext
    change (2:ℕ) • (ringLaplacian ℤ w*a) = ringLaplacian ℤ (fun y => 2*w y)*a
    rw [ringLaplacian_twice,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(h x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,h x⟩

def doubled_critical_mod (n : ℕ) {d : ℕ} (w : Vertex d → ℕ) :
    ResidueGroup n (CriticalGroup w) ≃+ Multiple 2
      (ResidueGroup (n+1) (CriticalGroup (fun y => 2*w y))) := by
  let M := (ringIntoAugZero (ringLaplacian ℤ w) (ringLaplacian_aug w)).range
  let E := double_quotient_mod n M (aug_double_injective d)
  let e := (QuotientAddGroup.quotientAddEquivOfEq (double_lap_range w)).trans
    (augCokernel_laplacian (R := ℤ) (fun y => 2*w y))
  exact (modMultipleCongr _ (augCokernel_laplacian (R := ℤ) w).symm).trans
    (E.trans (multipleCongr 2 (modMultipleCongr _ e)))

def precision_group_equiv (n : ℕ) {d : ℕ} {w : Vertex (d+1) → ℕ} {q : Vertex d → ℕ}
    (e : CriticalCokernel (Residue n) w ≃+ CriticalCokernel (Residue n) (fun y => 2*q y)) :
    Multiple 2 (ResidueGroup (n+1) (CriticalGroup w)) ≃+ ResidueGroup n (CriticalGroup q) :=
  (multipleCongr 2 ((integral_critical_mod n w).trans
    (e.trans (integral_critical_mod n (fun y => 2*q y)).symm))).trans (doubled_critical_mod n q).symm

end TruthMines.Results.GenericCayleyOrderTwo
