module

public import TruthMines.Results.GenericCayleyOrderTwo.IntegralCritical
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement

/-! Passing from sufficiently deep finite quotients to the actual
2-primary groups without invoking classification or cancellation of groups. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open scoped Classical BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem residue_killed (n : ℕ) (x : ResidueGroup n A) : (2^n:ℕ) • x=0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩

def primary_mod_equiv (n : ℕ) [Finite A] :
    ResidueGroup n (TwoPrimary A) ≃+ ResidueGroup n A := by
  let P := TwoPrimary A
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
    ∃ n : ℕ, ∀ x : TwoPrimary A, (2^n:ℕ) • x=0 := by
  letI := Fintype.ofFinite (TwoPrimary A)
  have h (x : TwoPrimary A) : ∃ k : ℕ, (2^k:ℕ) • x=0 := by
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
  let q := QuotientAddGroup.mk' (Multiple (2^n) A)
  have hker : q.ker=⊥ := by
    ext x
    change q x=0 ↔ x=0
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
      exact hy.symm.trans (h y)
    · rintro rfl
      exact map_zero _
  exact (AddEquiv.ofBijective q ⟨(AddMonoidHom.ker_eq_bot_iff _).mp hker,
    QuotientAddGroup.mk'_surjective _⟩).symm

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
    Multiple 2 (ResidueGroup (n+1) (TwoPrimary A)) ≃+ ResidueGroup n (TwoPrimary B) :=
  (multipleCongr 2 (primary_mod_equiv (n+1))).trans
    (e.trans (primary_mod_equiv n).symm)

/-- Forward stabilization with a sufficiently deep precision for the input. -/
def primary_forward (k : ℕ) [Finite A] [Finite B]
    (h : ∀ x : TwoPrimary A, (2^(k+1):ℕ) • x=0)
    (e : Multiple 2 (ResidueGroup (k+2) A) ≃+ ResidueGroup (k+1) B) :
    TwicePrimary A ≃+ TwoPrimary B := by
  let e' : Multiple 2 (TwoPrimary A) ≃+ ResidueGroup (k+1) (TwoPrimary B) :=
    (multipleCongr 2 (residue_stable (k+2) (killed_mono (k+1) (k+2) (by omega) h)).symm).trans
      (primary_precision (k+1) e)
  have hB := stabilize_one_digit k (primary_uniform_exponent (A:=B))
    (killed_transfer e' k (double_killed k h))
  exact e'.trans (residue_stable (k+1) (killed_mono k (k+1) (by omega) hB))

/-- Reverse stabilization: finite precision chosen from the target suffices
also for the unknown larger critical group. -/
def primary_reverse (k : ℕ) [Finite A] [Finite B]
    (h : ∀ x : TwoPrimary B, (2^k:ℕ) • x=0)
    (e : Multiple 2 (ResidueGroup (k+2) A) ≃+ ResidueGroup (k+1) B) :
    TwicePrimary A ≃+ TwoPrimary B := by
  let e' := (primary_precision (k+1) e).trans
    (residue_stable (k+1) (killed_mono k (k+1) (by omega) h))
  have hA := stabilize_one_digit (k+1) (primary_uniform_exponent (A:=A))
    (killed_of_double k (killed_transfer e'.symm k h))
  exact (multipleCongr 2 (residue_stable (k+2) (killed_mono (k+1) (k+2) (by omega) hA)).symm).trans e'

end TruthMines.Results.GenericCayleyOrderTwo
