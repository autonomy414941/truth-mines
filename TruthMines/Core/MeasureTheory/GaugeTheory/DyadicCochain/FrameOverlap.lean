/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.CompactChains

/-!
# Actual compact Bianchi frame overlaps

Transport to each positively oriented coordinate plane is the literal
permutation of the four integer coordinates, with the orientation sign.
The Gram row is the convolution of the actual compact face coefficients
along even translations. Matching in a common fine-plane/parity class
is an exact integer reduction, proved before the finite norm check.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

def orientationMap : Fin 6 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,2,1,3],![0,3,1,2],
    ![1,2,0,3],![1,3,0,2],![2,3,0,1]]

def orientationInv : Fin 6 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,2,1,3],![0,2,3,1],
    ![2,0,1,3],![2,0,3,1],![2,3,0,1]]

theorem orientation_left : ∀ (p:Fin 6) (i:Fin 4),
    orientationInv p (orientationMap p i)=i := by decide

theorem orientation_right : ∀ (p:Fin 6) (i:Fin 4),
    orientationMap p (orientationInv p i)=i := by decide

def orientPerm (p : Fin 6) : Equiv.Perm (Fin 4) where
  toFun := orientationMap p
  invFun := orientationInv p
  left_inv := orientation_left p
  right_inv := orientation_right p

theorem orientPerm_base (p : Fin 6) :
    (orientPerm p 0, orientPerm p 1) = (planeCode p).val := by
  revert p
  decide

def permSite (σ : Equiv.Perm (Fin 4)) (x : SiteZ4) : SiteZ4 :=
  fun i => x (σ.symm i)

theorem permSite_shift (σ : Equiv.Perm (Fin 4)) (x : SiteZ4) (i : Fin 4) :
    permSite σ (shiftSiteZ4 x i) = shiftSiteZ4 (permSite σ x) (σ i) := by
  funext k
  by_cases h : k=σ i
  · subst k
    simp [permSite,shiftSiteZ4]
  · have hh : σ.symm k ≠ i := fun he => h (by rw [← he,σ.apply_symm_apply])
    simp [permSite,shiftSiteZ4,h,hh]

/-- Image of a signed positive face under the actual axis permutation.
If the two image directions are reversed, its coefficient changes sign. -/
def orientTerm (p : Fin 6) (t : FaceZ4 × ℤ) : FaceZ4 × ℤ :=
  let σ := orientPerm p
  let i := σ t.1.2.val.1
  let j := σ t.1.2.val.2
  let x := permSite σ t.1.1
  if h : i<j then ((x,⟨(i,j),h⟩),t.2)
  else ((x,⟨(j,i),lt_of_le_of_ne (le_of_not_gt h)
    (fun e => (ne_of_lt t.1.2.property) (σ.injective e.symm))⟩),-t.2)

def orientTerms (p : Fin 6) (t : Terms FaceZ4) : Terms FaceZ4 :=
  t.map (orientTerm p)

/-- Pull an arbitrary link field back through the orientation map. -/
def pullLinks (p : Fin 6) (a : LinkField ℚ) : LinkField ℚ :=
  fun e => a (permSite (orientPerm p) e.1,orientPerm p e.2)

theorem orientTerm_boundary (p : Fin 6) (t : FaceZ4 × ℤ) (a : LinkField ℚ) :
    (orientTerm p t).2 * d₁ a (orientTerm p t).1 =
      t.2 * d₁ (pullLinks p a) t.1 := by
  unfold orientTerm
  dsimp only
  split
  · simp [d₁,axisDiff,pullLinks,permSite_shift]
  · simp [d₁,axisDiff,pullLinks,permSite_shift]
    ring

theorem orientTerms_boundary (p : Fin 6) (t : Terms FaceZ4) (a : LinkField ℚ) :
    pair (boundary (orientTerms p t)) a = pair (boundary t) (pullLinks p a) := by
  rw [pair_boundary,pair_boundary]
  induction t with
  | nil => rfl
  | cons x t ih =>
    change pair (orientTerm p x::orientTerms p t) (d₁ a) = _
    rw [pair_cons,pair_cons,orientTerm_boundary,ih]

/-- Code of the actual fine-cell parity and positively oriented plane.
The code is used only for grouping equal classes. -/
def faceClass (p : FaceZ4) : Nat :=
  let ε := parity p.1
  (((ε 0).val*2+(ε 1).val)*2+(ε 2).val)*2*16+
    (ε 3).val*16+p.2.val.1.val*4+p.2.val.2.val

theorem faceClass_eq_iff (p q : FaceZ4) :
    faceClass p=faceClass q ↔ parity p.1 = parity q.1 ∧ p.2=q.2 := by
  constructor
  · intro h
    have h0 := (parity p.1 0).isLt
    have h1 := (parity p.1 1).isLt
    have h2 := (parity p.1 2).isLt
    have h3 := (parity p.1 3).isLt
    have k0 := (parity q.1 0).isLt
    have k1 := (parity q.1 1).isLt
    have k2 := (parity q.1 2).isLt
    have k3 := (parity q.1 3).isLt
    have hp0 := p.2.val.1.isLt
    have hp1 := p.2.val.2.isLt
    have hq0 := q.2.val.1.isLt
    have hq1 := q.2.val.2.isLt
    change (((parity p.1 0).val*2+(parity p.1 1).val)*2+(parity p.1 2).val)*2*16+
      (parity p.1 3).val*16+p.2.val.1.val*4+p.2.val.2.val =
      (((parity q.1 0).val*2+(parity q.1 1).val)*2+(parity q.1 2).val)*2*16+
      (parity q.1 3).val*16+q.2.val.1.val*4+q.2.val.2.val at h
    have e0 : (parity p.1 0).val=(parity q.1 0).val := by omega
    have e1 : (parity p.1 1).val=(parity q.1 1).val := by omega
    have e2 : (parity p.1 2).val=(parity q.1 2).val := by omega
    have e3 : (parity p.1 3).val=(parity q.1 3).val := by omega
    have ea : p.2.val.1.val=q.2.val.1.val := by omega
    have eb : p.2.val.2.val=q.2.val.2.val := by omega
    constructor
    · funext i
      fin_cases i
      · exact Fin.ext e0
      · exact Fin.ext e1
      · exact Fin.ext e2
      · exact Fin.ext e3
    · exact Subtype.ext (Prod.ext (Fin.ext ea) (Fin.ext eb))
  · rintro ⟨h,k⟩
    simp [faceClass,h,k]

/-- A true even translation match of two fine plaquettes, with integer
numerator product and the coarse displacement of the translated row. -/
def overlapTerm (p q : FaceZ4 × ℤ) : Terms SiteZ4 :=
  if faceClass p.1=faceClass q.1 then
    [((fun i => (p.1.1 i-q.1.1 i)/2),p.2*q.2)] else []

theorem overlapTerm_shift (p q : FaceZ4 × ℤ) (h : faceClass p.1=faceClass q.1) :
    ∀ i, 2*((p.1.1 i-q.1.1 i)/2)=p.1.1 i-q.1.1 i := by
  intro i
  have hh := congrArg Fin.val (congrFun ((faceClass_eq_iff _ _).mp h).1 i)
  simp only [parity] at hh
  omega

/-- Literal finite correlation before grouping. -/
def rawOverlap (s t : Terms FaceZ4) : Terms SiteZ4 :=
  s.flatMap fun p => t.flatMap (overlapTerm p)

def siteDecEq (x y : SiteZ4) : Decidable (x=y) :=
  decidable_of_iff (linkCode (x,0)=linkCode (y,0))
    ⟨fun h => congrArg Prod.fst (linkCode_injective h),fun h => by rw [h]⟩

def siteKey (x : SiteZ4) : Nat := linkKey (x,0)/4

def normalizeSite (t : Terms SiteZ4) : Terms SiteZ4 :=
  match t with
  | [] => []
  | [p] => if p.2=0 then [] else [p]
  | _::_::_ => @normalizeTerms SiteZ4 siteDecEq siteKey 12 t

theorem pair_normalizeSite (t : Terms SiteZ4) (f : SiteZ4 → ℚ) :
    pair (normalizeSite t) f = pair t f := by
  cases t with
  | nil => rfl
  | cons p t =>
    cases t with
    | nil => by_cases h : p.2=0 <;> simp [normalizeSite,h]
    | cons q t => exact @pair_normalizeTerms SiteZ4 siteDecEq siteKey 12 (p::q::t) f

private theorem pair_row_filter (b : FaceZ4 → Bool)
    (hb : ∀ p q,faceClass p=faceClass q → b p=b q)
    (p : FaceZ4 × ℤ) (t : Terms FaceZ4) (f : SiteZ4 → ℚ) :
    pair (t.flatMap (overlapTerm p)) f =
      pair ((t.filter fun q => b q.1 == b p.1).flatMap (overlapTerm p)) f := by
  induction t with
  | nil => rfl
  | cons q t ih =>
    by_cases h : b q.1=b p.1
    · simp [h,ih]
    · have hn : faceClass p.1≠faceClass q.1 := fun e => h (hb p.1 q.1 e).symm
      simp [h,overlapTerm,hn,ih]

private theorem pair_overlap_partition (b : FaceZ4 → Bool)
    (hb : ∀ p q,faceClass p=faceClass q → b p=b q)
    (s t : Terms FaceZ4) (f : SiteZ4 → ℚ) :
    pair (rawOverlap s t) f =
      pair (rawOverlap (s.filter fun p => !(b p.1)) (t.filter fun q => !(b q.1))) f+
      pair (rawOverlap (s.filter fun p => b p.1) (t.filter fun q => b q.1)) f := by
  induction s with
  | nil => simp [rawOverlap]
  | cons p s ih =>
    have hr := pair_row_filter b hb p t f
    simp only [rawOverlap] at ih
    cases hp : b p.1
    · simp [hp] at hr
      simp only [rawOverlap,List.flatMap_cons,pair_append,List.filter_cons, hp,
        Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
      rw [hr,ih]
      ring
    · simp [hp] at hr
      simp only [rawOverlap,List.flatMap_cons,pair_append,List.filter_cons,hp,
        Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
      rw [hr,ih]
      ring

/-- The kernel can partition matching pairs into parity/plane buckets
and normalize intermediate compact shift rows. This avoids constructing
the full Cartesian product of large sparse witnesses. -/
def groupedOverlap : Nat → Terms FaceZ4 → Terms FaceZ4 → Terms SiteZ4
  | 0,s,t => if s.isEmpty || t.isEmpty then [] else normalizeSite (rawOverlap s t)
  | n+1,s,t =>
    if s.isEmpty || t.isEmpty then [] else
    let b := fun p : FaceZ4 × ℤ => Nat.testBit (faceClass p.1) n
    normalizeSite
      (groupedOverlap n (s.filter fun p => !(b p)) (t.filter fun q => !(b q)) ++
       groupedOverlap n (s.filter b) (t.filter b))

theorem pair_groupedOverlap (n : Nat) (s t : Terms FaceZ4) (f : SiteZ4 → ℚ) :
    pair (groupedOverlap n s t) f = pair (rawOverlap s t) f := by
  have hempty (s : Terms FaceZ4) : rawOverlap s [] = [] := by
    induction s with
    | nil => rfl
    | cons p s ih => simp [rawOverlap]
  induction n generalizing s t with
  | zero =>
    cases s with
    | nil => rfl
    | cons p s =>
      cases t with
      | nil => simp [groupedOverlap,hempty]
      | cons q t =>
        simp only [groupedOverlap,List.isEmpty_cons,Bool.false_or,ite_false,
          Bool.false_eq_true,pair_normalizeSite]
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons p s =>
      cases t with
      | nil => simp [groupedOverlap,hempty]
      | cons q t =>
        simp only [groupedOverlap,List.isEmpty_cons,Bool.false_or,Bool.false_eq_true,
          ite_false,pair_normalizeSite,pair_append,ih]
        exact (pair_overlap_partition (fun p => Nat.testBit (faceClass p) n)
          (fun p q h => by rw [h]) _ _ f).symm

/-! ### Packed computation of the same finite correlation

Store only the four integer coordinates, the exact parity/plane
class and the signed numerator during matching. No coordinate is
taken modulo a finite box. Radix keys merely group terms; equality
of the actual four-integer tuples is checked before summation.
The decoded pairing is proved exactly equal to the original.
-/

abbrev PackedSite := ℤ × ℤ × ℤ × ℤ

def packSite (x : SiteZ4) : PackedSite := (x 0,x 1,x 2,x 3)

def unpackSite (x : PackedSite) : SiteZ4 := ![x.1,x.2.1,x.2.2.1,x.2.2.2]

theorem unpack_packSite (x : SiteZ4) : unpackSite (packSite x)=x := by
  funext i
  fin_cases i <;> rfl

structure PackedFaceTerm where
  site : PackedSite
  bucket : ℕ
  weight : ℤ
  deriving DecidableEq

def packFace (p : FaceZ4 × ℤ) : PackedFaceTerm :=
  ⟨packSite p.1.1,faceClass p.1,p.2⟩

def packedShift (x y : PackedSite) : PackedSite :=
  ((x.1-y.1)/2,(x.2.1-y.2.1)/2,(x.2.2.1-y.2.2.1)/2,(x.2.2.2-y.2.2.2)/2)

def packedOverlapTerm (p q : PackedFaceTerm) : Terms PackedSite :=
  if p.bucket=q.bucket then [(packedShift p.site q.site,p.weight*q.weight)] else []

def packedRawOverlap (s t : List PackedFaceTerm) : Terms PackedSite :=
  s.flatMap fun p => t.flatMap (packedOverlapTerm p)

def unpackTerms (t : Terms PackedSite) : Terms SiteZ4 :=
  t.map fun p=>(unpackSite p.1,p.2)

theorem pair_unpackTerms (t : Terms PackedSite) (f : SiteZ4 → ℚ) :
    pair (unpackTerms t) f = pair t (f ∘ unpackSite) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    change (p.2:ℚ)*f (unpackSite p.1)+pair (unpackTerms t) f =
      (p.2:ℚ)*f (unpackSite p.1)+pair t (f ∘ unpackSite)
    rw [ih]

theorem unpack_packedOverlapTerm (p q : FaceZ4 × ℤ) :
    unpackTerms (packedOverlapTerm (packFace p) (packFace q))=overlapTerm p q := by
  have hshift : unpackSite (packedShift (packSite p.1.1) (packSite q.1.1)) =
      (fun i=>(p.1.1 i-q.1.1 i)/2) := by
    funext i
    fin_cases i <;> rfl
  by_cases h : faceClass p.1=faceClass q.1 <;>
    simp [packedOverlapTerm,packFace,overlapTerm,h,unpackTerms,hshift]

theorem unpack_packedRawOverlap (s t : Terms FaceZ4) :
    unpackTerms (packedRawOverlap (s.map packFace) (t.map packFace))=rawOverlap s t := by
  have hrow (p : FaceZ4 × ℤ) :
      unpackTerms ((t.map packFace).flatMap (packedOverlapTerm (packFace p))) =
        t.flatMap (overlapTerm p) := by
    induction t with
    | nil => rfl
    | cons q t ih =>
      simp only [List.map_cons,List.flatMap_cons,unpackTerms,List.map_append] at ih ⊢
      rw [ih]
      exact congrArg (· ++ (t.flatMap (overlapTerm p))) (unpack_packedOverlapTerm p q)
  induction s with
  | nil => rfl
  | cons p s ih =>
    change unpackTerms ((t.map packFace).flatMap (packedOverlapTerm (packFace p)) ++
      packedRawOverlap (s.map packFace) (t.map packFace)) =
      t.flatMap (overlapTerm p) ++ rawOverlap s t
    simp only [unpackTerms,List.map_append] at ih ⊢
    rw [←hrow p,ih]
    rfl

/-- Radix sorting skips empty and singleton subproblems. -/
def sparseSiteRadix (key : PackedSite → ℕ) : ℕ → Terms PackedSite → Terms PackedSite
  | 0,t => t
  | _+1,[] => []
  | _+1,[p] => [p]
  | n+1,p::q::t =>
    let s := p::q::t
    sparseSiteRadix key n (s.filter fun a=> !(Nat.testBit (key a.1) n)) ++
      sparseSiteRadix key n (s.filter fun a=> Nat.testBit (key a.1) n)

private theorem pair_sparseSiteRadix (key : PackedSite → ℕ) (n : ℕ)
    (t : Terms PackedSite) (f : PackedSite→ℚ) :
    pair (sparseSiteRadix key n t) f=pair t f := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | nil => rfl
    | cons p t =>
      cases t with
      | nil => rfl
      | cons q t =>
        simp only [sparseSiteRadix,pair_append,ih]
        exact pair_filter_partition _ _ _

def packedSiteKey (x : PackedSite) : ℕ :=
  let d := fun a : ℤ => ((a+1)%8).toNat
  (((d x.1*8+d x.2.1)*8+d x.2.2.1)*8+d x.2.2.2)

def normalizePacked (t : Terms PackedSite) : Terms PackedSite :=
  (sparseSiteRadix packedSiteKey 12 (t.filter fun a => a.2 != 0)).foldl collectStep []

theorem pair_normalizePacked (t : Terms PackedSite) (f : PackedSite→ℚ) :
    pair (normalizePacked t) f=pair t f := by
  rw [normalizePacked,pair_collect,pair_nil,zero_add,pair_sparseSiteRadix,pair_filter_nonzero]

private theorem pair_packed_row_filter (b : ℕ→Bool) (p : PackedFaceTerm)
    (t : List PackedFaceTerm) (f : PackedSite→ℚ) :
    pair (t.flatMap (packedOverlapTerm p)) f =
      pair ((t.filter fun q=>b q.bucket == b p.bucket).flatMap (packedOverlapTerm p)) f := by
  induction t with
  | nil => rfl
  | cons q t ih =>
    by_cases h : b q.bucket=b p.bucket
    · simp [h,ih]
    · have hn : p.bucket≠q.bucket := fun e=>h (congrArg b e).symm
      simp [h,packedOverlapTerm,hn,ih]

private theorem pair_packed_partition (b : ℕ→Bool) (s t : List PackedFaceTerm)
    (f : PackedSite→ℚ) :
    pair (packedRawOverlap s t) f =
      pair (packedRawOverlap (s.filter fun p=> !(b p.bucket))
        (t.filter fun q=> !(b q.bucket))) f +
      pair (packedRawOverlap (s.filter fun p=> b p.bucket)
        (t.filter fun q=> b q.bucket)) f := by
  induction s with
  | nil => simp [packedRawOverlap]
  | cons p s ih =>
    have hr := pair_packed_row_filter b p t f
    simp only [packedRawOverlap] at ih
    cases hp : b p.bucket
    · simp [hp] at hr
      simp only [packedRawOverlap,List.flatMap_cons,pair_append,List.filter_cons,hp,
        Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
      rw [hr,ih]
      ring
    · simp [hp] at hr
      simp only [packedRawOverlap,List.flatMap_cons,pair_append,List.filter_cons,hp,
        Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
      rw [hr,ih]
      ring

/-- Normalize matching parity/plane buckets separately, and combine
them only once at the end. -/
def packedGroupedOverlap : ℕ → List PackedFaceTerm → List PackedFaceTerm → Terms PackedSite
  | 0,s,t => normalizePacked (packedRawOverlap s t)
  | n+1,s,t =>
    let b := fun p : PackedFaceTerm => Nat.testBit p.bucket n
    packedGroupedOverlap n (s.filter fun p=> !(b p)) (t.filter fun q=> !(b q)) ++
      packedGroupedOverlap n (s.filter b) (t.filter b)

theorem pair_packedGroupedOverlap (n : ℕ) (s t : List PackedFaceTerm) (f : PackedSite→ℚ) :
    pair (packedGroupedOverlap n s t) f=pair (packedRawOverlap s t) f := by
  induction n generalizing s t with
  | zero => exact pair_normalizePacked _ _
  | succ n ih =>
    simp only [packedGroupedOverlap,pair_append,ih]
    exact (pair_packed_partition (fun k=>Nat.testBit k n) _ _ f).symm

/-- Split the high class bits into independently normalizable blocks.
The concatenation still represents the same full-lattice pairing. -/
def packedSlices (depth : ℕ) : ℕ → List PackedFaceTerm → List PackedFaceTerm → List (Terms PackedSite)
  | 0,s,t => [normalizePacked (packedGroupedOverlap depth s t)]
  | n+1,s,t =>
    let b := fun p : PackedFaceTerm=>Nat.testBit p.bucket (depth+n)
    packedSlices depth n (s.filter fun p=> !(b p)) (t.filter fun q=> !(b q)) ++
      packedSlices depth n (s.filter b) (t.filter b)

theorem packedSlices_length (depth n : ℕ) (s t : List PackedFaceTerm) :
    (packedSlices depth n s t).length=2^n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih => simp only [packedSlices,List.length_append,ih,pow_succ];omega

theorem pair_packedSlices (depth n : ℕ) (s t : List PackedFaceTerm) (f : PackedSite→ℚ) :
    pair (packedSlices depth n s t).flatten f=pair (packedRawOverlap s t) f := by
  induction n generalizing s t with
  | zero => simp [packedSlices,pair_normalizePacked,pair_packedGroupedOverlap]
  | succ n ih =>
    simp only [packedSlices,List.flatten_append,pair_append,ih]
    exact (pair_packed_partition (fun k=>Nat.testBit k (depth+n)) _ _ f).symm

def packedOverlapSlices (t : Terms FaceZ4) (p q : Fin 6) : List (Terms PackedSite) :=
  packedSlices 5 3 ((orientTerms p t).map packFace) ((orientTerms q t).map packFace)

theorem packedOverlapSlices_length (t : Terms FaceZ4) (p q : Fin 6) :
    (packedOverlapSlices t p q).length=8 := by
  rw [packedOverlapSlices,packedSlices_length]
  decide

theorem packedOverlapSlices_eq_of_get (t : Terms FaceZ4) (p q : Fin 6)
    (cert : List (Terms PackedSite)) (hlen : cert.length=8)
    (h : ∀ j : Fin 8, (packedOverlapSlices t p q)[j.val]?=cert[j.val]?) :
    packedOverlapSlices t p q=cert := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j<8
  · exact h ⟨j,hj⟩
  · have H1 : (packedOverlapSlices t p q).length≤j := by
      rw [packedOverlapSlices_length]
      omega
    have H2 : cert.length≤j := by rw [hlen]; omega
    rw [List.getElem?_eq_none H1,List.getElem?_eq_none H2]

def packedOverlapNumerators (t : Terms FaceZ4) (p q : Fin 6) : Terms PackedSite :=
  normalizePacked (packedOverlapSlices t p q).flatten

private theorem pair_packedOverlapNumerators (t : Terms FaceZ4) (p q : Fin 6) (f : SiteZ4→ℚ) :
    pair (unpackTerms (packedOverlapNumerators t p q)) f =
      pair (rawOverlap (orientTerms p t) (orientTerms q t)) f := by
  rw [pair_unpackTerms,packedOverlapNumerators,packedOverlapSlices,pair_normalizePacked,
    pair_packedSlices,←pair_unpackTerms,unpack_packedRawOverlap]

/-- Negative shift corresponds to interchanging the two actual
fine-oriented support terms. -/
private theorem pair_overlapTerm_swap (p q : FaceZ4 × ℤ) (f : SiteZ4→ℚ) :
    pair (overlapTerm p q) f=pair (overlapTerm q p) (fun x=>f (-x)) := by
  by_cases h : faceClass p.1=faceClass q.1
  · have he : -(fun i=>(q.1.1 i-p.1.1 i)/2) = (fun i=>(p.1.1 i-q.1.1 i)/2) := by
      funext i
      change -((q.1.1 i-p.1.1 i)/2)=(p.1.1 i-q.1.1 i)/2
      have h1 := overlapTerm_shift p q h i
      have h2 := overlapTerm_shift q p h.symm i
      omega
    rw [overlapTerm,ite_eq_left h,overlapTerm,ite_eq_left h.symm]
    simp only [pair_cons,pair_nil,add_zero,Int.cast_mul,he]
    ring
  · rw [overlapTerm,ite_eq_right h,overlapTerm,ite_eq_right (Ne.symm h)]
    rfl

private theorem pair_rawOverlap_swap (s t : Terms FaceZ4) (f : SiteZ4→ℚ) :
    pair (rawOverlap s t) f=pair (rawOverlap t s) (fun x=>f (-x)) := by
  have hrow (p : FaceZ4 × ℤ) :
      pair (t.flatMap (overlapTerm p)) f =
        pair (t.flatMap (fun q=>overlapTerm q p)) (fun x=>f (-x)) := by
    induction t with
    | nil => rfl
    | cons q t ih =>
      simp only [List.flatMap_cons,pair_append,ih]
      rw [pair_overlapTerm_swap p q f]
  have hsplit (p : FaceZ4 × ℤ) (s : Terms FaceZ4) :
      pair (rawOverlap t (p::s)) (fun x=>f (-x)) =
        pair (t.flatMap (fun q=>overlapTerm q p)) (fun x=>f (-x)) +
          pair (rawOverlap t s) (fun x=>f (-x)) := by
    clear hrow
    induction t with
    | nil => simp [rawOverlap]
    | cons q t ih =>
      simp only [rawOverlap,List.flatMap_cons,pair_append] at ih ⊢
      rw [ih]
      ring
  induction s with
  | nil =>
    have H : rawOverlap t []=[] := by induction t with
      | nil => rfl
      | cons q t ih => simp [rawOverlap] at ih ⊢
    rw [H]
    rfl
  | cons p s ih =>
    change pair (t.flatMap (overlapTerm p)++rawOverlap s t) f=_
    rw [pair_append,hrow,ih,hsplit]

def reverseShifts (t : Terms SiteZ4) : Terms SiteZ4 := t.map fun p=>(-p.1,p.2)

theorem pair_reverseShifts (t : Terms SiteZ4) (f : SiteZ4→ℚ) :
    pair (reverseShifts t) f=pair t (fun x=>f (-x)) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    change (p.2:ℚ)*f (-p.1)+pair (reverseShifts t) f =
      (p.2:ℚ)*f (-p.1)+pair t (fun x=>f (-x))
    rw [ih]

/-- Compute only one direction of each overlap pair. The other
direction is its actual negative-shift correlation, not a sampled
or estimated row. -/
def overlapNumerators (t : Terms FaceZ4) (p q : Fin 6) : Terms SiteZ4 :=
  if p≤q then unpackTerms (packedOverlapNumerators t p q)
  else reverseShifts (unpackTerms (packedOverlapNumerators t q p))

theorem pair_overlapNumerators (t : Terms FaceZ4) (p q : Fin 6) (f : SiteZ4 → ℚ) :
    pair (overlapNumerators t p q) f=pair (rawOverlap (orientTerms p t) (orientTerms q t)) f := by
  unfold overlapNumerators
  split
  · exact pair_packedOverlapNumerators _ _ _ _
  · rw [pair_reverseShifts,pair_packedOverlapNumerators]
    exact (pair_rawOverlap_swap _ _ _).symm

theorem sumAbs_unpackTerms (t : Terms PackedSite) :
    sumAbsNumerator (unpackTerms t)=sumAbsNumerator t := by
  simp [unpackTerms,sumAbsNumerator,List.map_map,Function.comp_def]

theorem sumAbs_reverseShifts (t : Terms SiteZ4) :
    sumAbsNumerator (reverseShifts t)=sumAbsNumerator t := by
  simp [reverseShifts,sumAbsNumerator,List.map_map,Function.comp_def]

theorem sumAbs_overlapNumerators_symm (t : Terms FaceZ4) (p q : Fin 6) :
    sumAbsNumerator (overlapNumerators t p q)=sumAbsNumerator (overlapNumerators t q p) := by
  rcases lt_trichotomy p q with h|h|h
  · simp [overlapNumerators,h.le,h.not_ge,sumAbs_reverseShifts]
  · simp [h]
  · simp [overlapNumerators,h.le,h.not_ge,sumAbs_reverseShifts]

/-- Compact base-five certificate code for shifts in [-2,2]^4.
All numerical declarations check their actual packed term lists;
a certificate is not assumed to exhaust them. -/
def decodePackedShift (k : ℕ) : PackedSite :=
  ((k/125%5:ℕ)-(2:ℤ),(k/25%5:ℕ)-(2:ℤ),
    (k/5%5:ℕ)-(2:ℤ),(k%5:ℕ)-(2:ℤ))

def decodePackedCert (t : List ℤ) : Terms PackedSite :=
  t.map fun n=>(decodePackedShift ((n%625).toNat),n/625)

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
