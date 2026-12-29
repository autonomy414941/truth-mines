/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.Torsion
public import TruthMines.Core.GroupTheory.NaturalMultiples
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Basic

/-!
# Finite binary primary groups from multiples and finite quotients

The native subgroup of multiples and its quotient are transported along
additive equivalences using Mathlib. For finite additive abelian groups,
binary quotients see exactly the native 2-primary component; sufficiently
deep quotient correspondences recover the actual primary groups in either
direction. The full isomorphism type of a finite 2-primary group is recovered
from its double image and its mod-two quotient cardinality by counting
iterated images in the standard cyclic decomposition.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Core.GroupTheory.FiniteAbelianTwoPrimary
open scoped Classical BigOperators
open TruthMines.Core.GroupTheory.NaturalMultiples

/-- Quotient at binary precision, using the native subgroup of multiples. -/
abbrev ResidueGroup (k : ℕ) (A : Type*) [AddCommGroup A] := ModMultiple (2^k) A

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem residue_killed (n : ℕ) (x : ResidueGroup n A) : (2^n:ℕ) • x=0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩

/-- Binary reduction of a finite abelian group is exactly binary reduction of its 2-primary component. -/
def primary_mod_equiv (n : ℕ) [Finite A] :
    ResidueGroup n (AddCommGroup.primaryComponent A 2) ≃+ ResidueGroup n A := by
  let P := AddCommGroup.primaryComponent A 2
  let q := QuotientAddGroup.mk' (Multiple (2^n) A)
  let f := q.comp P.subtype
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    obtain ⟨k,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α:=A)).ne'
    have hkill : (2^k:ℕ) • (m • x)=0 := by
      rw [← mul_nsmul,Nat.mul_comm m,← hkm]
      exact card_nsmul_eq_zero'
    let y : P := ⟨m • x,⟨k,hkill⟩⟩
    have hcop : Nat.Coprime (2^n) m := hm.coprime_two_left.pow_left n
    have hb := Nat.gcd_eq_gcd_ab (2^n) m
    rw [hcop.gcd_eq_one,Nat.cast_one] at hb
    refine ⟨Nat.gcdB (2^n) m • y,?_⟩
    change q (Nat.gcdB (2^n) m • (m • x))=q x
    rw [map_zsmul,map_nsmul,← natCast_zsmul,← mul_zsmul]
    have hb' : (((2^n:ℕ):ℤ)*Nat.gcdA (2^n) m) • q x = 0 := by
      rw [mul_zsmul,natCast_zsmul,residue_killed]
    calc
      _ = (((2^n:ℕ):ℤ)*Nat.gcdA (2^n) m + (m:ℤ)*Nat.gcdB (2^n) m) • q x := by
        rw [add_zsmul,hb',zero_add,mul_comm (m:ℤ)]
      _ = _ := by rw [← hb,one_zsmul]
  have hk : f.ker=Multiple (2^n) P := by
    ext p
    constructor
    · intro hp
      change q p.val=0 at hp
      obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hp
      obtain ⟨k,hk⟩ := p.property
      change (2^n:ℕ) • a=p.val at ha
      have haz : (2^(k+n):ℕ) • a=0 := by rw [pow_add,Nat.mul_comm,mul_nsmul,ha,hk]
      exact ⟨⟨a,⟨k+n,haz⟩⟩,Subtype.ext ha⟩
    · rintro ⟨a,rfl⟩
      change f ((2^n:ℕ) • a)=0
      rw [map_nsmul,residue_killed]
  exact (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)

theorem primary_uniform_exponent [Finite A] :
    ∃ n : ℕ, ∀ x : AddCommGroup.primaryComponent A 2, (2^n:ℕ) • x=0 := by
  letI := Fintype.ofFinite (AddCommGroup.primaryComponent A 2)
  have h (x : AddCommGroup.primaryComponent A 2) : ∃ k : ℕ, (2^k:ℕ) • x=0 := by
    obtain ⟨k,hk⟩ := x.property
    exact ⟨k,Subtype.ext hk⟩
  choose k hk using h
  refine ⟨∑ x, k x,?_⟩
  intro x
  have hs : k x ≤ ∑ y, k y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hs
  rw [hj,pow_add,mul_nsmul,hk,nsmul_zero]

theorem killed_mono (m n : ℕ) (hmn : m≤n) (h : ∀ x : A, (2^m:ℕ) • x=0) :
    ∀ x : A, (2^n:ℕ) • x=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro x
  rw [pow_add,mul_nsmul,h,nsmul_zero]

def residue_stable (n : ℕ) (h : ∀ x : A, (2^n:ℕ) • x=0) : ResidueGroup n A ≃+ A := by
  have hr : Multiple (2^n) A = ⊥ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (AddSubgroup.mem_bot).2 (h y)
    · intro hx
      obtain rfl := (AddSubgroup.mem_bot).1 hx
      exact ⟨0, nsmul_zero _⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hr).trans QuotientAddGroup.quotientBot

/-- If one digit of the primary quotient vanishes, the same digit of
the entire finite-exponent primary group already vanishes. -/
theorem stabilize_one_digit (k : ℕ) (hfinite : ∃ n : ℕ, ∀ x : A, (2^n:ℕ) • x=0)
    (h : ∀ x : ResidueGroup (k+1) A, (2^k:ℕ) • x=0) : ∀ x : A, (2^k:ℕ) • x=0 := by
  obtain ⟨N,hN⟩ := hfinite
  let q := QuotientAddGroup.mk' (Multiple (2^(k+1)) A)
  have hstep (x : A) : ∃ y : A, (2^k:ℕ) • x=(2^(k+1):ℕ) • y := by
    have hz := h (q x)
    rw [← map_nsmul] at hz
    obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    exact ⟨y,hy.symm⟩
  have hiter (j : ℕ) (x : A) : ∃ y : A, (2^k:ℕ) • x=(2^(k+j):ℕ) • y := by
    induction j with
    | zero => exact ⟨x,by rw [add_zero]⟩
    | succ j ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := hstep y
      refine ⟨z,?_⟩
      rw [hy,pow_add,mul_nsmul,hz,← mul_nsmul,← pow_add]
      congr 2
      omega
  intro x
  obtain ⟨y,hy⟩ := hiter N x
  rw [hy,killed_mono N (k+N) (by omega) hN]

theorem killed_transfer (e : A ≃+ B) (k : ℕ) (h : ∀ x : A, (2^k:ℕ) • x=0) :
    ∀ y : B, (2^k:ℕ) • y=0 := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← map_nsmul,h,map_zero]

theorem double_killed (k : ℕ) (h : ∀ x : A, (2^(k+1):ℕ) • x=0) :
    ∀ y : Multiple 2 A, (2^k:ℕ) • y=0 := by
  rintro ⟨_,⟨x,rfl⟩⟩
  apply Subtype.ext
  change (2^k:ℕ) • (2 • x)=0
  rw [← mul_nsmul,← pow_succ',h]

theorem killed_of_double (k : ℕ) (h : ∀ x : Multiple 2 A, (2^k:ℕ) • x=0) :
    ∀ x : A, (2^(k+1):ℕ) • x=0 := by
  intro x
  have hz := congrArg Subtype.val (h ⟨2 • x,⟨x,rfl⟩⟩)
  change (2^k:ℕ) • (2 • x)=0 at hz
  rw [← mul_nsmul,← pow_succ'] at hz
  exact hz

/-- Interpret the finite precision correspondence on the 2-primary subgroups. -/
def primary_precision (n : ℕ) [Finite A] [Finite B]
    (e : Multiple 2 (ResidueGroup (n+1) A) ≃+ ResidueGroup n B) :
    Multiple 2 (ResidueGroup (n+1) (AddCommGroup.primaryComponent A 2)) ≃+ ResidueGroup n (AddCommGroup.primaryComponent B 2) :=
  (multipleCongr 2 (primary_mod_equiv (n+1))).trans
    (e.trans (primary_mod_equiv n).symm)

/-- Forward stabilization with a sufficiently deep precision for the input. -/
def primary_forward (k : ℕ) [Finite A] [Finite B]
    (h : ∀ x : AddCommGroup.primaryComponent A 2, (2^(k+1):ℕ) • x=0)
    (e : Multiple 2 (ResidueGroup (k+2) A) ≃+ ResidueGroup (k+1) B) :
    Multiple 2 (AddCommGroup.primaryComponent A 2) ≃+ AddCommGroup.primaryComponent B 2 := by
  let e' : Multiple 2 (AddCommGroup.primaryComponent A 2) ≃+ ResidueGroup (k+1) (AddCommGroup.primaryComponent B 2) :=
    (multipleCongr 2 (residue_stable (k+2) (killed_mono (k+1) (k+2) (by omega) h)).symm).trans
      (primary_precision (k+1) e)
  have hB := stabilize_one_digit k (primary_uniform_exponent (A:=B))
    (killed_transfer e' k (double_killed k h))
  exact e'.trans (residue_stable (k+1) (killed_mono k (k+1) (by omega) hB))

/-- Reverse stabilization: finite precision chosen from the target suffices
also for the unknown source group. -/
def primary_reverse (k : ℕ) [Finite A] [Finite B]
    (h : ∀ x : AddCommGroup.primaryComponent B 2, (2^k:ℕ) • x=0)
    (e : Multiple 2 (ResidueGroup (k+2) A) ≃+ ResidueGroup (k+1) B) :
    Multiple 2 (AddCommGroup.primaryComponent A 2) ≃+ AddCommGroup.primaryComponent B 2 := by
  let e' := (primary_precision (k+1) e).trans
    (residue_stable (k+1) (killed_mono k (k+1) (by omega) h))
  have hA := stabilize_one_digit (k+1) (primary_uniform_exponent (A:=A))
    (killed_of_double k (killed_transfer e'.symm k h))
  exact (multipleCongr 2 (residue_stable (k+2) (killed_mono (k+1) (k+2) (by omega) hA)).symm).trans e'


/-- The native finite abelian group structure theorem, restricted to positive powers of two. -/
theorem primary_decomposition (A : Type*) [AddCommGroup A] [Finite A]
    (hA : ∀ a : A, ∃ k : ℕ, (2^k:ℕ) • a=0) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ i, 0<e i) ∧ Nonempty (A ≃+ (∀ i, ZMod (2^e i))) := by
  obtain ⟨ι,inst,n,hn,⟨E⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let E' := E.trans (DirectSum.addEquivProd _)
  have hpow (i : ι) : ∃ k : ℕ, 0<k ∧ n i=2^k := by
    let a := E'.symm (Pi.single i (1:ZMod (n i)))
    obtain ⟨k,hk⟩ := hA a
    have h := congrFun (congrArg E' hk) i
    rw [map_nsmul,E'.apply_symm_apply,map_zero] at h
    change (2^k:ℕ) • ((Pi.single i (1:ZMod (n i)) : ∀ j : ι, ZMod (n j)) i)=0 at h
    rw [Pi.single_eq_same] at h
    have hd : n i ∣ 2^k := by
      rw [← ZMod.addOrderOf_one (n i)]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    refine ⟨j,?_ ,hj⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hj
    exact (Nat.ne_of_gt (hn i)) hj
  choose e he hmatch using hpow
  exact ⟨ι,inst,e,he,⟨E'.trans (AddEquiv.piCongrRight fun i =>
    (ZMod.ringEquivCongr (hmatch i)).toAddEquiv)⟩⟩

def multipleNestedEquiv (m n : ℕ) : Multiple m (Multiple n A) ≃+ Multiple (n*m) A := by
  let f : Multiple m (Multiple n A) →+ Multiple (n*m) A :=
    { toFun x := ⟨x.val.val,by
        obtain ⟨y,hy⟩ := x.property
        obtain ⟨a,ha⟩ := y.property
        refine ⟨a,?_⟩
        change (n*m:ℕ) • a=x.val.val
        rw [mul_nsmul]
        change n • a=y.val at ha
        rw [ha]
        exact congrArg Subtype.val hy⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    have hh := congrArg Subtype.val h
    change x.val.val=y.val.val at hh
    exact Subtype.ext (Subtype.ext hh)
  · rintro ⟨x,⟨a,rfl⟩⟩
    refine ⟨⟨m • (⟨n • a,⟨a,rfl⟩⟩ : Multiple n A),⟨_,rfl⟩⟩,?_⟩
    apply Subtype.ext
    change m • n • a=(n*m:ℕ) • a
    rw [mul_nsmul]

/-- The exact cardinality of a power-of-two image in a cyclic factor,
using the native finite cyclic group cardinality theorem. -/
theorem card_multiple_cyclic (k e : ℕ) :
    Nat.card (Multiple (2^k) (ZMod (2^e)))=2^(e-k) := by
  letI : NeZero (2^e) := ⟨by positivity⟩
  rw [IsAddCyclic.card_nsmulAddMonoidHom_range, Nat.card_zmod]
  by_cases h : k≤e
  · rw [Nat.gcd_eq_right (pow_dvd_pow 2 h),Nat.pow_div h (by decide : 0<2)]
  · have he : e≤k := by omega
    rw [Nat.gcd_eq_left (pow_dvd_pow 2 he),Nat.div_self (by positivity),Nat.sub_eq_zero_of_le he,pow_zero]

theorem card_multiple_product {ι : Type*} [Fintype ι] (e : ι → ℕ) (k : ℕ) :
    Nat.card (Multiple (2^k) (∀ i, ZMod (2^e i)))=2^(∑ i, (e i-k)) := by
  rw [multiple_pi]
  have E : (AddSubgroup.pi Set.univ (fun i => Multiple (2^k) (ZMod (2^e i)))) ≃
      (∀ i, Multiple (2^k) (ZMod (2^e i))) :=
    Equiv.Set.univPi (fun i => (Multiple (2^k) (ZMod (2^e i)) : Set (ZMod (2^e i))))
  rw [Nat.card_congr E, Nat.card_pi]
  simp only [card_multiple_cyclic,Finset.prod_pow_eq_pow_sum]

theorem iterated_image_card_eq [Finite A] [Finite B]
    (e : Multiple 2 A ≃+ Multiple 2 B) (h : Nat.card (ModMultiple 2 A)=Nat.card (ModMultiple 2 B)) :
    ∀ k : ℕ, Nat.card (Multiple (2^k) A)=Nat.card (Multiple (2^k) B) := by
  intro k
  cases k with
  | zero =>
    have hA : Multiple 1 A=⊤ := by ext x; exact ⟨fun _ => trivial,fun _ => ⟨x,one_nsmul x⟩⟩
    have hB : Multiple 1 B=⊤ := by ext x; exact ⟨fun _ => trivial,fun _ => ⟨x,one_nsmul x⟩⟩
    rw [pow_zero,hA,hB]
    simp only [AddSubgroup.card_top]
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Multiple 2 A),
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Multiple 2 B),h,Nat.card_congr e.toEquiv]
  | succ k =>
    rw [pow_succ']
    exact Nat.card_congr ((multipleNestedEquiv (A:=A) (2^k) 2).symm.trans
      ((multipleCongr (2^k) e).trans (multipleNestedEquiv (A:=B) (2^k) 2))).toEquiv

theorem exponent_sum_step {γ : Type*} [Fintype γ] (f : γ → ℕ) (k : ℕ) :
      (∑ i, (f i-k))=(∑ i, (f i-(k+1)))+∑ i, (if k<f i then 1 else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

theorem exponent_count_step {γ : Type*} [Fintype γ] (f : γ → ℕ) (k : ℕ) :
      (∑ i, (if k<f i then 1 else 0))=(∑ i, (if k+1<f i then 1 else 0))+∑ i, (if f i=k+1 then 1 else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> split <;> split <;> omega

theorem exponent_fibers_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℕ) (b : κ → ℕ)
    (ha : ∀ i, 0<a i) (hb : ∀ j, 0<b j)
    (h : ∀ k : ℕ, (∑ i, (a i-k))=∑ j, (b j-k)) :
    ∀ t : ℕ, Fintype.card {i // a i=t}=Fintype.card {j // b j=t} := by
  have htail (k : ℕ) : (∑ i, (if k<a i then 1 else 0))=∑ j, (if k<b j then 1 else 0) := by
    have h₁ := exponent_sum_step a k
    have h₂ := exponent_sum_step b k
    rw [h k,h (k+1)] at h₁
    omega
  intro t
  cases t with
  | zero =>
    haveI : IsEmpty {i // a i=0} := ⟨fun i => (Nat.ne_of_gt (ha i.val)) i.property⟩
    haveI : IsEmpty {j // b j=0} := ⟨fun j => (Nat.ne_of_gt (hb j.val)) j.property⟩
    simp
  | succ t =>
    have h₁ := exponent_count_step a t
    have h₂ := exponent_count_step b t
    rw [htail t,htail (t+1)] at h₁
    have count : (∑ i, (if a i=t+1 then 1 else 0))=∑ j, (if b j=t+1 then 1 else 0) := by omega
    simpa [Fintype.card_subtype,Finset.sum_boole] using count

def exponentProductEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℕ) (b : κ → ℕ)
    (h : ∀ t : ℕ, Fintype.card {i // a i=t}=Fintype.card {j // b j=t}) :
    (∀ i, ZMod (2^a i)) ≃+ (∀ j, ZMod (2^b j)) := by
  let e : ι ≃ κ := Equiv.ofFiberEquiv (fun t => Fintype.equivOfCardEq (h t))
  have he (i : ι) : b (e i)=a i := Equiv.ofFiberEquiv_map _ i
  let F : (∀ i, ZMod (2^a i)) ≃+ (∀ j, ZMod (2^a (e.symm j))) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (2^a i)) e
      map_add' _ _ := rfl }
  exact F.trans (AddEquiv.piCongrRight fun j =>
    (ZMod.ringEquivCongr (congrArg (fun x : ℕ => 2^x) (by simpa using (he (e.symm j)).symm : a (e.symm j)=b j))).toAddEquiv)

/-- A finite abelian 2-group is determined up to isomorphism by its doubled image and the cardinality of its mod-two quotient. -/
theorem primary_type_unique [Finite A] [Finite B]
    (hA : ∀ x : A, ∃ n : ℕ, (2^n:ℕ) • x=0)
    (hB : ∀ x : B, ∃ n : ℕ, (2^n:ℕ) • x=0)
    (e : Multiple 2 A ≃+ Multiple 2 B) (h : Nat.card (ModMultiple 2 A)=Nat.card (ModMultiple 2 B)) :
    Nonempty (A ≃+ B) := by
  obtain ⟨ι,_,a,ha,⟨EA⟩⟩ := primary_decomposition A hA
  obtain ⟨κ,_,b,hb,⟨EB⟩⟩ := primary_decomposition B hB
  have hs (k : ℕ) : (∑ i, (a i-k))=∑ j, (b j-k) := by
    apply Nat.pow_right_injective (by decide : 2≤2)
    change (2:ℕ)^(∑ i, (a i-k))=2^(∑ j, (b j-k))
    rw [← card_multiple_product a k,← card_multiple_product b k,
      ← Nat.card_congr (multipleCongr (2^k) EA).toEquiv,
      ← Nat.card_congr (multipleCongr (2^k) EB).toEquiv]
    exact iterated_image_card_eq e h k
  exact ⟨EA.trans ((exponentProductEquiv a b (exponent_fibers_eq a b ha hb hs)).trans EB.symm)⟩


end TruthMines.Core.GroupTheory.FiniteAbelianTwoPrimary
