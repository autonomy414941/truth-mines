module

public import TruthMines.Results.GerkoWeakTorIndependence.Statement
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open TrivSqZeroExt
open scoped RightActions

abbrev F := ZMod 2
abbrev D := TrivSqZeroExt F F
abbrev S := TrivSqZeroExt D D

def eps : D := inr 1

theorem eps_sq : eps * eps = 0 := by
  ext <;> simp [eps]

/-- The restriction to the diagonal y=x in the algebra of two dual
numbers. -/
def sigma : S →+* D where
  toFun a := a.fst + eps * a.snd
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp [mul_add, add_assoc, add_left_comm]
  map_mul' a b := by
    simp only [fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]
    calc
      _ = (a.fst + eps*a.snd)*(b.fst + eps*b.snd) -
          (eps*eps)*(a.snd*b.snd) := by ring
      _ = _ := by simp [eps_sq]

def sigmaOp : Sᵐᵒᵖ →+* D where
  toFun a := sigma a.unop
  map_zero' := map_zero sigma
  map_one' := map_one sigma
  map_add' a b := map_add sigma _ _
  map_mul' a b := by
    change sigma (b.unop * a.unop) = _
    rw [map_mul, mul_comm]

instance : Module S D := Module.compHom D sigma
instance : Module Sᵐᵒᵖ D := Module.compHom D sigmaOp
instance : IsCentralScalar S D := ⟨fun _ _ => rfl⟩
instance : SMulCommClass S Sᵐᵒᵖ D :=
  ⟨fun a b c => by
    change sigma a * (sigma b.unop * c) = sigma b.unop * (sigma a * c)
    ring⟩

@[simp] theorem sigma_smul (a : S) (v : D) : a • v = sigma a * v := rfl
@[simp] theorem sigma_op_smul (a : Sᵐᵒᵖ) (v : D) : a • v = sigma a.unop * v := rfl

/-- S ⋉ S/(x-y), using the actual square-zero extension. -/
abbrev R := TrivSqZeroExt S D

instance instRCommRing : CommRing R := TrivSqZeroExt.commRing

def mkD (a b : F) : D := (a,b)
def mkS (a b c d : F) : S := (mkD a b, mkD c d)
def mkR (a b c d e f : F) : R := (mkS a b c d, mkD e f)

def x : R := mkR 0 1 0 0 0 0
def y : R := mkR 0 0 1 0 0 0
def z : R := mkR 0 0 0 0 1 0

theorem mkR_surj (r : R) :
    r = mkR r.fst.fst.fst r.fst.fst.snd r.fst.snd.fst r.fst.snd.snd
      r.snd.fst r.snd.snd := by
  ext <;> rfl

theorem mkS_surj (s : S) :
    s = mkS s.fst.fst s.fst.snd s.snd.fst s.snd.snd := by
  ext <;> rfl

@[simp] theorem mkD_add (a b A B : F) :
    mkD a b + mkD A B = mkD (a+A) (b+B) := rfl

theorem mkD_mul (a b A B : F) :
    mkD a b * mkD A B = mkD (a*A) (a*B+b*A) := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [snd_mul,op_smul_eq_smul,smul_eq_mul,smul_eq_mul]
    change a*B+A*b = a*B+b*A
    ring

@[simp] theorem sigma_mkS (a b c d : F) :
    sigma (mkS a b c d) = mkD a (b+c) := by
  change mkD a b + mkD 0 1 * mkD c d = _
  rw [mkD_mul,mkD_add]
  simp

theorem mkS_mul (a b c d A B C D' : F) :
    mkS a b c d * mkS A B C D' =
      mkS (a*A) (a*B+b*A) (a*C+c*A) (a*D'+b*C+c*B+d*A) := by
  apply TrivSqZeroExt.ext
  · change mkD a b * mkD A B = _
    exact mkD_mul a b A B
  · rw [snd_mul,op_smul_eq_smul,smul_eq_mul,smul_eq_mul]
    change mkD a b * mkD C D' + mkD A B * mkD c d = _
    rw [mkD_mul,mkD_mul,mkD_add]
    apply TrivSqZeroExt.ext
    · change a*C+A*c=a*C+c*A
      ring
    · change a*D'+b*C+(A*d+B*c)=a*D'+b*C+c*B+d*A
      ring

theorem mkR_mul (a b c d e f A B C D' E G : F) :
    mkR a b c d e f * mkR A B C D' E G =
      mkR (a*A) (a*B+b*A) (a*C+c*A)
        (a*D'+b*C+c*B+d*A)
        (a*E+e*A) (a*G+(b+c)*E+A*f+(B+C)*e) := by
  apply TrivSqZeroExt.ext
  · change mkS a b c d * mkS A B C D' = _
    exact mkS_mul a b c d A B C D'
  · rw [snd_mul,sigma_smul,sigma_op_smul]
    change sigma (mkS a b c d) * mkD E G + sigma (mkS A B C D') * mkD e f = _
    rw [sigma_mkS,sigma_mkS,mkD_mul,mkD_mul,mkD_add]
    apply TrivSqZeroExt.ext
    · change a*E+A*e=a*E+e*A
      ring
    · change a*G+(b+c)*E+(A*f+(B+C)*e)=a*G+(b+c)*E+A*f+(B+C)*e
      ring

@[simp] theorem x_mul (a b c d e f : F) :
    x * mkR a b c d e f = mkR 0 a 0 c 0 e := by
  simp [x, mkR_mul]

@[simp] theorem y_mul (a b c d e f : F) :
    y * mkR a b c d e f = mkR 0 0 a b 0 e := by
  simp [y, mkR_mul]

@[simp] theorem x_sq : x*x=0 := by
  rw [show x = mkR 0 1 0 0 0 0 from rfl, mkR_mul]
  ext <;> rfl

@[simp] theorem y_sq : y*y=0 := by
  rw [show y = mkR 0 0 1 0 0 0 from rfl, mkR_mul]
  ext <;> rfl

theorem z_ann_relation : x*z = y*z := by
  rw [show z = mkR 0 0 0 0 1 0 from rfl, x_mul, y_mul]

theorem x_ne : x ≠ 0 := by
  intro h
  have := congrArg (fun q : R => q.fst.fst.snd) h
  change (1:F)=0 at this
  exact one_ne_zero this

theorem y_ne : y ≠ 0 := by
  intro h
  have := congrArg (fun q : R => q.fst.snd.fst) h
  change (1:F)=0 at this
  exact one_ne_zero this

theorem z_ne : z ≠ 0 := by
  intro h
  have := congrArg (fun q : R => q.snd.fst) h
  change (1:F)=0 at this
  exact one_ne_zero this

theorem ann_x (r : R) : x*r=0 ↔ ∃ t : R, x*t=r := by
  constructor
  · intro h
    rw [mkR_surj r, x_mul] at h
    have ha : r.fst.fst.fst=0 := congrArg (fun q : R => q.fst.fst.snd) h
    have hc : r.fst.snd.fst=0 := congrArg (fun q : R => q.fst.snd.snd) h
    have he : r.snd.fst=0 := congrArg (fun q : R => q.snd.snd) h
    refine ⟨mkR r.fst.fst.snd 0 r.fst.snd.snd 0 r.snd.snd 0, ?_⟩
    rw [x_mul]
    conv_rhs => rw [mkR_surj r,ha,hc,he]
  · rintro ⟨t,ht⟩
    rw [← ht, ← mul_assoc, x_sq, zero_mul]

theorem ann_y (r : R) : y*r=0 ↔ ∃ t : R, y*t=r := by
  constructor
  · intro h
    rw [mkR_surj r, y_mul] at h
    have ha : r.fst.fst.fst=0 := congrArg (fun q : R => q.fst.snd.fst) h
    have hb : r.fst.fst.snd=0 := congrArg (fun q : R => q.fst.snd.snd) h
    have he : r.snd.fst=0 := congrArg (fun q : R => q.snd.snd) h
    refine ⟨mkR r.fst.snd.fst r.fst.snd.snd 0 0 r.snd.snd 0, ?_⟩
    rw [y_mul]
    conv_rhs => rw [mkR_surj r,ha,hb,he]
  · rintro ⟨t,ht⟩
    rw [← ht, ← mul_assoc, y_sq, zero_mul]

instance : Finite D := inferInstanceAs (Finite (F × F))
instance : Finite S := inferInstanceAs (Finite (D × D))
instance : Finite R := inferInstanceAs (Finite (S × D))

instance : IsArtinianRing R := isArtinian_of_finite

theorem unit_iff (r : R) : IsUnit r ↔ r.fst.fst.fst ≠ 0 := by
  rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst,
    isUnit_iff_ne_zero]

instance : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun (r : R) => by
    rw [unit_iff, unit_iff]
    by_cases h : r.fst.fst.fst = 0
    · right
      simp [h]
    · exact Or.inl h

theorem max_mem (r : R) :
    r ∈ IsLocalRing.maximalIdeal R ↔ r.fst.fst.fst=0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, unit_iff, not_ne_iff]

theorem triple_mul_zero (r s t : R)
    (hr : r ∈ IsLocalRing.maximalIdeal R)
    (hs : s ∈ IsLocalRing.maximalIdeal R)
    (ht : t ∈ IsLocalRing.maximalIdeal R) : r*s*t=0 := by
  rw [max_mem] at hr hs ht
  rw [mkR_surj r, mkR_surj s, mkR_surj t, hr,hs,ht,mkR_mul,mkR_mul]
  simp only [zero_mul,mul_zero,zero_add,add_zero]
  rfl

theorem max_cube : (IsLocalRing.maximalIdeal R)^3 = ⊥ := by
  apply le_antisymm _ bot_le
  rw [pow_succ, pow_two]
  apply Ideal.mul_le.2
  intro u hu t ht
  rw [Ideal.mem_bot]
  refine Submodule.mul_induction_on hu (fun a ha b hb => triple_mul_zero a b t ha hb ht) ?_
  intro a b ha hb
  simp [add_mul,ha,hb]

end TruthMines.Results.GerkoWeakTorIndependence
