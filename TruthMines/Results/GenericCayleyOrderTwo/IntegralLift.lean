module

public import TruthMines.Results.GenericCayleyOrderTwo.GraphRing
import Mathlib.Tactic.Ring

/-! Exact integral half-squares and lifting to every binary precision. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open scoped Classical BigOperators
open AddMonoidAlgebra

@[simp] theorem reduceInt_coeff (n : ℕ) {d : ℕ} (a : BRing ℤ d) (v : Vertex d) :
    (reduceInt n a).coeff v = (a.coeff v : ZMod (2^n)) := by
  exact AddMonoidAlgebra.coeff_mapRingHom _ _ _

theorem coeff_int_scalar {d : ℕ} (m : ℤ) (a : BRing ℤ d) (v : Vertex d) :
    ((m : BRing ℤ d)*a).coeff v = m*a.coeff v := by
  rw [AddMonoidAlgebra.intCast_def,mul_comm,AddMonoidAlgebra.coeff_mul_single_zero,mul_comm]
  rfl

theorem reduceInt_eq_zero_iff (n : ℕ) {d : ℕ} (a : BRing ℤ d) :
    reduceInt n a=0 ↔ ∃ b : BRing ℤ d, a=(2:BRing ℤ d)^n*b := by
  have hc : (2:BRing ℤ d)^n = ((2:ℤ)^n : ℤ) := by push_cast; rfl
  constructor
  · intro h
    have hx (v : Vertex d) : ∃ z : ℤ, a.coeff v=(2:ℤ)^n*z := by
      have hz : (a.coeff v : ZMod (2^n))=0 := by
        rw [← reduceInt_coeff,h,AddMonoidAlgebra.coeff_zero]
        rfl
      obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      exact ⟨b,by simpa using hb⟩
    choose b hb using hx
    refine ⟨coeffCoordinates.symm b,?_⟩
    ext v
    rw [hc,coeff_int_scalar,coeffCoordinates_symm_apply,hb]
  · rintro ⟨b,rfl⟩
    ext v
    rw [reduceInt_coeff,hc,coeff_int_scalar,Int.cast_mul]
    have hz : (((2:ℤ)^n : ℤ):ZMod (2^n))=0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      simpa using dvd_refl ((2:ℤ)^n)
    rw [hz,zero_mul,AddMonoidAlgebra.coeff_zero]
    rfl

theorem augment_reduceInt (n : ℕ) {d : ℕ} (a : BRing ℤ d) :
    augment (reduceInt n a) = Int.castRingHom (ZMod (2^n)) (augment (R := ℤ) a) := by
  unfold reduceInt
  exact augment_map (R := ℤ) (S := ZMod (2^n)) (G := Vertex d) (Int.castRingHom _) a

theorem reduceInt_laplacian (n : ℕ) {d : ℕ} (w : Vertex d → ℕ) :
    reduceInt n (ringLaplacian ℤ w)=ringLaplacian (ZMod (2^n)) w :=
  ringLaplacian_map _ w

@[simp] theorem red_reduceInt_two {d : ℕ} (a : BRing ℤ d) :
    red (reduceInt 2 a)=reduceInt 1 a := by
  ext v
  rw [red_coeff,reduceInt_coeff,reduceInt_coeff,map_intCast]

theorem two_int_mul_injective (d : ℕ) :
    Function.Injective (fun a : BRing ℤ d => (2:BRing ℤ d)*a) := by
  intro a b h
  ext v
  have h' := congrArg (fun z : BRing ℤ d => z.coeff v) h
  change (((2:ℤ):BRing ℤ d)*a).coeff v =
    (((2:ℤ):BRing ℤ d)*b).coeff v at h'
  rw [coeff_int_scalar,coeff_int_scalar] at h'
  omega

theorem halfSquare_spec {d : ℕ} (a : BRing ℤ d) (ha : augment a=0) :
    a^2=2*halfSquare a := by
  have hred : reduceInt 1 (a^2)=0 := by
    rw [map_pow,square_of_aug_zero (by decide : (2:ZMod 2)=0)]
    exact (augment_reduceInt 1 a).trans (by rw [ha,map_zero])
  obtain ⟨b,hb⟩ := (reduceInt_eq_zero_iff 1 _).mp hred
  rw [pow_one] at hb
  have heq : halfSquare a=b := by
    ext v
    change (coeffCoordinates.symm _ : BRing ℤ d).coeff v=b.coeff v
    rw [coeffCoordinates_symm_apply,hb,show (2:BRing ℤ d)*b=((2:ℤ):BRing ℤ d)*b by rfl,
      coeff_int_scalar]
    omega
  rw [heq]
  exact hb

theorem halfSquare_aug {d : ℕ} (a : BRing ℤ d) (ha : augment a=0) :
    augment (halfSquare a)=0 := by
  have h := congrArg (augment : BRing ℤ d →+* ℤ) (halfSquare_spec a ha)
  rw [map_pow,map_mul,map_ofNat,ha,zero_pow (by decide)] at h
  omega

def FInt {d : ℕ} (a : BRing ℤ d) : BRing ℤ d := a+halfSquare a

theorem FInt_aug {d : ℕ} (a : BRing ℤ d) (ha : augment a=0) :
    augment (FInt a)=0 := by simp [FInt,ha,halfSquare_aug a ha]

theorem reduceInt_FInt {d : ℕ} (a : BRing ℤ d) (ha : augment a=0) :
    reduceInt 1 (FInt a)=reduceInt 1 a+gamma (reduceInt 1 a) := by
  have h : (reduceInt 2 a)^2=2*reduceInt 2 (halfSquare a) := by
    rw [← map_pow,halfSquare_spec a ha,map_mul,map_ofNat]
  have hg := gamma_of_lift (reduceInt 1 a) (reduceInt 2 a)
    (reduceInt 2 (halfSquare a)) (red_reduceInt_two a) h
  rw [FInt,map_add,hg,red_reduceInt_two]

theorem halfSquare_change {d : ℕ} (P H m : BRing ℤ d) (hP : augment P=0)
    (hH : augment H=0) :
    halfSquare (P+m*H) = halfSquare P+m*P*H+m^2*halfSquare H := by
  have hs : augment (P+m*H)=0 := by simp [hP,hH]
  apply two_int_mul_injective d
  calc
    2*halfSquare (P+m*H) = (P+m*H)^2 := (halfSquare_spec _ hs).symm
    _ = P^2+2*m*P*H+m^2*H^2 := by ring
    _ = _ := by rw [halfSquare_spec P hP,halfSquare_spec H hH]; ring

theorem FInt_change {d : ℕ} (P H m : BRing ℤ d) (hP : augment P=0)
    (hH : augment H=0) :
    FInt (P+m*H) = FInt P + m*(1+P)*H + m^2*halfSquare H := by
  rw [FInt,halfSquare_change P H m hP hH,FInt]
  ring

theorem exists_int_lift_aug {d : ℕ} (u : BRing (ZMod 2) d) (hu : augment u=0) :
    ∃ P : BRing ℤ d, augment P=0 ∧ reduceInt 1 P=u := by
  refine ⟨ringLaplacian ℤ (weightsOfBinary u),ringLaplacian_aug _,?_⟩
  rw [reduceInt_laplacian]
  exact ringLap_weightsOfBinary u hu

theorem scaled_aug_zero (n : ℕ) {d : ℕ} (m a : BRing ℤ d)
    (h : m=(2:BRing ℤ d)^n*a) (hm : augment m=0) : augment a=0 := by
  rw [h,map_mul,map_pow,map_ofNat] at hm
  exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ (by decide))

theorem power_reduceInt_zero (n : ℕ) (d : ℕ) :
    reduceInt n ((2:BRing ℤ d)^n)=0 :=
  (reduceInt_eq_zero_iff _ _).mpr ⟨1,by simp⟩

theorem FInt_congr (n : ℕ) {d : ℕ} (P Q : BRing ℤ d) (hP : augment P=0)
    (hQ : augment Q=0) (h : reduceInt n P=reduceInt n Q) :
    reduceInt n (FInt P)=reduceInt n (FInt Q) := by
  have hz : reduceInt n (P-Q)=0 := by rw [map_sub,h,sub_self]
  obtain ⟨C,hC⟩ := (reduceInt_eq_zero_iff _ _).mp hz
  have hCa : augment C=0 := scaled_aug_zero n _ C hC (by simp [hP,hQ])
  have hP' : P=Q+(2:BRing ℤ d)^n*C := sub_eq_iff_eq_add'.mp hC
  have hm := power_reduceInt_zero n d
  have hm2 : reduceInt n (((2:BRing ℤ d)^n)^2)=0 := by rw [map_pow,hm,zero_pow (by decide)]
  rw [hP',FInt_change _ _ _ hQ hCa,map_add,map_add,map_mul,map_mul,map_mul,hm,hm2]
  simp

/-- Hensel lifting of the inverse divided-square transformation for
every finite binary precision, with integral augmentation-zero lifts. -/
theorem FInt_approx (d k : ℕ) (A : BRing ℤ d) (hA : augment A=0)
    (hQ : quadratic (ZMod 2) d (reduceInt 1 A)) :
    ∃ P : BRing ℤ d, augment P=0 ∧ quadratic (ZMod 2) d (reduceInt 1 P) ∧
      reduceInt (k+1) (FInt P)=reduceInt (k+1) A := by
  induction k with
  | zero =>
    obtain ⟨u,hu,hFu⟩ := gamma_plus_surjective d _ hQ
    obtain ⟨P,hP,hred⟩ := exists_int_lift_aug u (quadratic_aug d _ hu)
    refine ⟨P,hP,by rw [hred]; exact hu,?_⟩
    rw [reduceInt_FInt P hP,hred]
    exact hFu
  | succ k ih =>
    obtain ⟨P,hP,hQP,hFP⟩ := ih
    let m : BRing ℤ d := 2^(k+1)
    have h0 : reduceInt (k+1) (A-FInt P)=0 := by rw [map_sub,hFP,sub_self]
    obtain ⟨C,hC⟩ := (reduceInt_eq_zero_iff _ _).mp h0
    have hCa : augment C=0 := scaled_aug_zero (k+1) _ C hC (by simp [hA,FInt_aug P hP])
    let u := reduceInt 1 P
    let c := reduceInt 1 C
    let h := (1+u)*c
    have hh : augment h=0 := by
      dsimp [h,c]
      rw [map_mul,augment_reduceInt 1 C,hCa,map_zero,mul_zero]
    obtain ⟨H,hH,hred⟩ := exists_int_lift_aug h hh
    let P' := P+m*H
    have hP' : augment P'=0 := by simp [P',hP,hH]
    have hm0 : reduceInt 1 m=0 := by
      change reduceInt 1 ((2:BRing ℤ d)^(k+1))=0
      rw [map_pow,map_ofNat,two_zero_bring (by decide : (2:ZMod 2)=0),zero_pow (Nat.succ_ne_zero _)]
    have hP'red : reduceInt 1 P'=u := by simp [P',map_add,map_mul,hm0,u]
    refine ⟨P',hP',by rw [hP'red]; exact hQP,?_⟩
    have hdiff0 : reduceInt 1 (C-(1+P)*H)=0 := by
      rw [map_sub,map_mul,map_add,map_one,hred]
      change c-(1+u)*h=0
      rw [show (1+u)*h=c from by
        dsimp [h]
        rw [← mul_assoc,one_add_square (by decide) d u (quadratic_aug d _ hQP),one_mul],
        sub_self]
    obtain ⟨B,hB⟩ := (reduceInt_eq_zero_iff 1 _).mp hdiff0
    rw [pow_one] at hB
    have hm2 : m*2=(2:BRing ℤ d)^(k+2) := by simp [m,pow_succ]
    have hm_sq : m^2=(2:BRing ℤ d)^(k+2)*(2:BRing ℤ d)^k := by
      rw [pow_two]
      dsimp [m]
      rw [← pow_add,← pow_add]
      congr 1
      omega
    have hD : A-FInt P'=(2:BRing ℤ d)^(k+2)*(B-(2:BRing ℤ d)^k*halfSquare H) := by
      change A-FInt (P+m*H)=_
      rw [FInt_change P H m hP hH]
      calc
        _ = (A-FInt P)-m*(1+P)*H-m^2*halfSquare H := by ring
        _ = m*(C-(1+P)*H)-m^2*halfSquare H := by rw [hC]; change _ = _; ring
        _ = _ := by rw [hB,← mul_assoc,hm2,hm_sq]; ring
    have hzero := (reduceInt_eq_zero_iff (k+2) _).mpr ⟨_,hD⟩
    rw [map_sub,sub_eq_zero] at hzero
    exact hzero.symm

end TruthMines.Results.GenericCayleyOrderTwo
