module

public import TruthMines.Results.GenericCayleyOrderTwo.Quadratic
import Mathlib.Tactic.Ring

/-! Lift-independent divided squares and their triangular inversion on Q. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open scoped Classical BigOperators
open AddMonoidAlgebra

def redCoeff : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

@[simp] theorem redCoeff_natVal (x : ZMod 4) : redCoeff x = (x.val : ZMod 2) := by revert x; decide

def red {d : ℕ} : BRing (ZMod 4) d →+* BRing (ZMod 2) d :=
  AddMonoidAlgebra.mapRingHom (Vertex d) redCoeff

@[simp] theorem red_coeff {d : ℕ} (a : BRing (ZMod 4) d) (v : Vertex d) :
    (red a).coeff v = redCoeff (a.coeff v) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

def liftFour {d : ℕ} (a : BRing (ZMod 2) d) : BRing (ZMod 4) d :=
  coeffCoordinates.symm fun v => ((a.coeff v).val : ZMod 4)

@[simp] theorem red_liftFour {d : ℕ} (a : BRing (ZMod 2) d) : red (liftFour a) = a := by
  ext v
  rw [red_coeff]
  change redCoeff ((coeffCoordinates.symm _ : BRing (ZMod 4) d).coeff v) = _
  rw [coeffCoordinates_symm_apply]
  exact (show ∀ z : ZMod 2, redCoeff (z.val : ZMod 4)=z by decide) _

private theorem coeff_two_mul {d : ℕ} (a : BRing (ZMod 4) d) (v : Vertex d) :
    ((2*a : BRing (ZMod 4) d)).coeff v = 2*a.coeff v := by
  have h : (2 : BRing (ZMod 4) d) = single 0 (2 : ZMod 4) :=
    AddMonoidAlgebra.natCast_def (R := ZMod 4) (M := Vertex d) 2
  rw [h,mul_comm,AddMonoidAlgebra.coeff_mul_single_zero,mul_comm]

theorem four_zero (d : ℕ) : (4 : BRing (ZMod 4) d)=0 := by
  change ((4:ℕ):BRing (ZMod 4) d)=0
  rw [AddMonoidAlgebra.natCast_def,show ((4:ℕ):ZMod 4)=0 by decide,AddMonoidAlgebra.single_zero]

theorem red_eq_zero_iff {d : ℕ} (a : BRing (ZMod 4) d) :
    red a=0 ↔ ∃ b : BRing (ZMod 4) d, a=2*b := by
  constructor
  · intro h
    have hx (v : Vertex d) : ∃ c : ZMod 4, a.coeff v = 2*c := by
      have h' : redCoeff (a.coeff v) = 0 := by
        rw [← red_coeff,h,AddMonoidAlgebra.coeff_zero]
        rfl
      exact (show ∀ z : ZMod 4, redCoeff z=0 → ∃ c : ZMod 4,z=2*c by decide) _ h'
    choose b hb using hx
    refine ⟨coeffCoordinates.symm b,?_⟩
    ext v
    rw [coeff_two_mul,coeffCoordinates_symm_apply,hb]
  · rintro ⟨b,rfl⟩
    rw [map_mul,map_ofNat,two_zero_bring (by decide : (2:ZMod 2)=0),zero_mul]

def halfBinary {d : ℕ} (a : BRing (ZMod 4) d) : BRing (ZMod 2) d :=
  coeffCoordinates.symm fun v => ((a.coeff v).val/2 : ℕ)

theorem halfBinary_two_mul {d : ℕ} (a : BRing (ZMod 4) d) :
    halfBinary (2*a)=red a := by
  ext v
  change ((coeffCoordinates.symm _ : BRing (ZMod 2) d).coeff v) = _
  rw [coeffCoordinates_symm_apply,coeff_two_mul,red_coeff]
  exact (show ∀ x : ZMod 4, (((2*x).val/2 : ℕ) : ZMod 2)=redCoeff x by decide) _

theorem square_eq_of_red_eq {d : ℕ} (a b : BRing (ZMod 4) d) (h : red a=red b) :
    a^2=b^2 := by
  have hab : red (a-b)=0 := by rw [map_sub,h,sub_self]
  obtain ⟨c,hc⟩ := (red_eq_zero_iff _).mp hab
  have ha : a=b+2*c := sub_eq_iff_eq_add'.mp hc
  rw [ha,show (b+2*c)^2=b^2+4*(b*c+c^2) by ring,four_zero,zero_mul,add_zero]

/-- The divided square, defined using a lift on coefficients and the
binary reduction of a half. Its restriction to quadratic elements is
independent of the lift. -/
def gamma {d : ℕ} (u : BRing (ZMod 2) d) : BRing (ZMod 2) d :=
  halfBinary (liftFour u ^ 2)

theorem gamma_of_lift {d : ℕ} (u : BRing (ZMod 2) d) (U W : BRing (ZMod 4) d)
    (hu : red U=u) (hw : U^2=2*W) : gamma u=red W := by
  unfold gamma
  rw [square_eq_of_red_eq _ U (by rw [red_liftFour,hu]),hw,halfBinary_two_mul]

@[simp] theorem gamma_zero (d : ℕ) : gamma (0 : BRing (ZMod 2) d)=0 := by
  simpa using gamma_of_lift (0 : BRing (ZMod 2) d) 0 0 (by simp) (by simp)

theorem gamma_lift_square {d : ℕ} (u : BRing (ZMod 2) d) (hu : augment u=0)
    (U : BRing (ZMod 4) d) (hU : red U=u) :
    ∃ W : BRing (ZMod 4) d, U^2=2*W ∧ red W=gamma u := by
  have hzero : red (U^2)=0 := by
    rw [map_pow,hU,square_of_aug_zero (by decide) d u hu]
  obtain ⟨W,hW⟩ := (red_eq_zero_iff _).mp hzero
  exact ⟨W,hW,(gamma_of_lift u U W hU hW).symm⟩

/-- The binary divided-square recursion on the actual coordinates:
gamma(a + x b) = gamma(a) + x a b for a quadratic and b augmentation-zero. -/
theorem gamma_split (d : ℕ) (u : BRing (ZMod 2) (d+1))
    (hu : quadratic (ZMod 2) (d+1) u) :
    splitCoordinates (ZMod 2) d (gamma u) =
      (gamma (splitCoordinates (ZMod 2) d u).1,
        (splitCoordinates (ZMod 2) d u).1*(splitCoordinates (ZMod 2) d u).2) := by
  let U := liftFour u
  let A := (splitCoordinates (ZMod 4) d U).1
  let B := (splitCoordinates (ZMod 4) d U).2
  let a := (splitCoordinates (ZMod 2) d u).1
  let b := (splitCoordinates (ZMod 2) d u).2
  have hz : splitCoordinates (ZMod 2) d u = (red A,red B) := by
    have h := binaryCoordinates_map redCoeff (coordinateSplit d) U
    change splitCoordinates (ZMod 2) d (red U) = (red A,red B) at h
    rw [show red U=u from red_liftFour u] at h
    exact h
  have hA : red A=a := (congrArg Prod.fst hz).symm
  have hB : red B=b := (congrArg Prod.snd hz).symm
  have ha : augment a=0 := quadratic_aug d _ hu.1
  have hb : augment b=0 := hu.2
  obtain ⟨T,hT,hrT⟩ := gamma_lift_square a ha A hA
  let W := (splitCoordinates (ZMod 4) d).symm (T,A*B-B^2)
  have hW : U^2=2*W := by
    apply (splitCoordinates (ZMod 4) d).injective
    have he : splitCoordinates (ZMod 4) d W=(T,A*B-B^2) := LinearEquiv.apply_symm_apply _ _
    rw [pow_two]
    change binaryCoordinates (ZMod 4) (coordinateSplit d) (U*U) =
      splitCoordinates (ZMod 4) d (2*W)
    rw [binaryCoordinates_mul,show 2*W=W+W by rw [two_mul],map_add,he]
    apply Prod.ext
    · change A*A = T+T
      rw [← pow_two,hT,two_mul]
    · change B*A+(A-2*B)*B = (A*B-B^2)+(A*B-B^2)
      ring
  rw [gamma_of_lift u U W (red_liftFour u) hW]
  have h := binaryCoordinates_map redCoeff (coordinateSplit d) W
  change splitCoordinates (ZMod 2) d (red W) =
    (red (splitCoordinates (ZMod 4) d W).1,red (splitCoordinates (ZMod 4) d W).2) at h
  rw [h,show splitCoordinates (ZMod 4) d W = (T,A*B-B^2) from LinearEquiv.apply_symm_apply _ _]
  change (red T,red (A*B-B^2)) = (gamma a,a*b)
  rw [hrT,map_sub,map_mul,map_pow,hA,hB,square_of_aug_zero (by decide) d b hb,sub_zero]

theorem gamma_quadratic (d : ℕ) (u : BRing (ZMod 2) d) (hu : quadratic _ d u) :
    quadratic (ZMod 2) d (gamma u) := by
  induction d with
  | zero =>
    rw [aug_zero_base u hu,gamma_zero]
    exact quadratic_zero 0
  | succ d ih =>
    change quadratic _ d (splitCoordinates _ d (gamma u)).1 ∧
      augment (splitCoordinates _ d (gamma u)).2=0
    rw [gamma_split d u hu]
    refine ⟨ih _ hu.1,?_⟩
    change augment ((splitCoordinates _ d u).1*(splitCoordinates _ d u).2)=0
    rw [map_mul,hu.2,mul_zero]

/-- The triangular map u ↦ u + gamma(u) is onto the entire quadratic
subspace; induction uses the involutive unit 1+a of its first coordinate. -/
theorem gamma_plus_surjective (d : ℕ) (q : BRing (ZMod 2) d) (hq : quadratic _ d q) :
    ∃ u : BRing (ZMod 2) d, quadratic _ d u ∧ u+gamma u=q := by
  induction d with
  | zero =>
    rw [aug_zero_base q hq]
    exact ⟨0,quadratic_zero 0,by simp⟩
  | succ d ih =>
    let a' := (splitCoordinates _ d q).1
    let b' := (splitCoordinates _ d q).2
    obtain ⟨a,ha,ha'⟩ := ih a' hq.1
    let b := (1+a)*b'
    let u := (splitCoordinates (ZMod 2) d).symm (a,b)
    have he : splitCoordinates (ZMod 2) d u=(a,b) := LinearEquiv.apply_symm_apply _ _
    have hu : quadratic _ (d+1) u := by
      change quadratic _ d (splitCoordinates _ d u).1 ∧ augment (splitCoordinates _ d u).2=0
      rw [he]
      exact ⟨ha,by simp [b,show augment b'=0 from hq.2]⟩
    refine ⟨u,hu,?_⟩
    apply (splitCoordinates _ d).injective
    rw [map_add,gamma_split d u hu,he]
    change (a+gamma a,b+a*b) = (splitCoordinates _ d q)
    apply Prod.ext
    · exact ha'
    · change b+a*b=b'
      calc
        _ = (1+a)*b := by ring
        _ = b' := by
          change (1+a)*((1+a)*b')=b'
          rw [← mul_assoc,one_add_square (by decide) d a (quadratic_aug d a ha),one_mul]

theorem binary_square_eq_one {d : ℕ} (v : BRing (ZMod 2) d)
    (h : augment v=1) : v*v=1 := by
  have ha : augment (v-1)=0 := by simp [h]
  have hsq := one_add_square (by decide : (2:ZMod 2)=0) d (v-1) ha
  rw [show 1+(v-1)=v by ring] at hsq
  exact hsq

end TruthMines.Results.GenericCayleyOrderTwo
