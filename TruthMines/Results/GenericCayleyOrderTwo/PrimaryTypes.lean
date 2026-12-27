module

public import TruthMines.Results.GenericCayleyOrderTwo.GenericCount
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Basic

/-! The full isomorphism type of a finite binary primary group is
recoverable from its double image and its number of cyclic factors.
The argument uses the standard existence of cyclic decompositions and
recovers uniqueness by counting all iterated images. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open scoped Classical BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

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

def multiplePiEquiv {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (m : ℕ) : Multiple m (∀ i, G i) ≃+ (∀ i, Multiple m (G i)) := by
  let F : Multiple m (∀ i, G i) →+ (∀ i, Multiple m (G i)) :=
    { toFun x i := ⟨x.val i,by
        obtain ⟨y,hy⟩ := x.property
        exact ⟨y i,congrFun hy i⟩⟩
      map_zero' := by ext i; rfl
      map_add' _ _ := by ext i; rfl }
  apply AddEquiv.ofBijective F
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  · intro y
    have h i : ∃ a : G i, m • a=(y i).val := (y i).property
    choose a ha using h
    refine ⟨⟨m • a,⟨a,rfl⟩⟩,?_⟩
    ext i
    exact ha i

theorem multiple_zmod_eq_zmultiples (m n : ℕ) [NeZero n] :
    Multiple m (ZMod n) = AddSubgroup.zmultiples (m : ZMod n) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨(y.val : ℤ),?_⟩
    change (y.val : ℤ) • (m : ZMod n)=m • y
    rw [zsmul_eq_mul,nsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm]
  · rintro ⟨z,rfl⟩
    refine ⟨(z : ZMod n),?_⟩
    change m • (z : ZMod n)=z • (m : ZMod n)
    rw [nsmul_eq_mul,zsmul_eq_mul,mul_comm]

theorem card_multiple_cyclic (k e : ℕ) :
    Nat.card (Multiple (2^k) (ZMod (2^e)))=2^(e-k) := by
  letI : NeZero (2^e) := ⟨by positivity⟩
  rw [multiple_zmod_eq_zmultiples,Nat.card_zmultiples,ZMod.addOrderOf_coe _ (by positivity)]
  by_cases h : k≤e
  · rw [Nat.gcd_eq_right (pow_dvd_pow 2 h),Nat.pow_div h (by decide : 0<2)]
  · have he : e≤k := by omega
    rw [Nat.gcd_eq_left (pow_dvd_pow 2 he),Nat.div_self (by positivity),Nat.sub_eq_zero_of_le he,pow_zero]

theorem card_multiple_product {ι : Type*} [Fintype ι] (e : ι → ℕ) (k : ℕ) :
    Nat.card (Multiple (2^k) (∀ i, ZMod (2^e i)))=2^(∑ i, (e i-k)) := by
  rw [Nat.card_congr (multiplePiEquiv (fun i => ZMod (2^e i)) (2^k)).toEquiv,Nat.card_pi]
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

end TruthMines.Results.GenericCayleyOrderTwo
