module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.RestrictedRamification
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Unramified classes with trivial coefficients

Let `G_K` act trivially on a finite module `A` killed by a positive integer `n`. A class in
`H¹(G_K, A)` is represented by a continuous homomorphism `G_K → A`, and the coordinates of this
homomorphism under an embedding `A ↪ (ℤ/n)^ι` give Galois characters of exponent `n`. If the class
is unramified outside a finite set of primes `s`, so are these characters. Hence the classes
unramified outside `s` are at most `C ^ #ι`, where `C` counts the characters `χ` with `χ ^ n = 1`
unramified outside `s`.

## Main statements

* `card_unramifiedOutside_le_of_injective`: the bound `C ^ #ι` for an embedding `A ↪ (ℤ/n)^ι`.
* `exists_injective_pi_zmod`: if `p` is the least prime factor of `n`, a finite abelian group `A`
  killed by `n` with `#A ≤ p ^ d` embeds into `(ℤ/n)^ι` for some finite `ι` with `#ι ≤ d`.
* `card_unramifiedOutside_le_of_trivial`: the bound `C ^ d` whenever `#A ≤ p ^ d`.

For prime `n = p` and `A ≅ (ℤ/p)²` this gives the exponent `2`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Section VIII.1, Lemma X.4.3,
  Corollary X.4.4 and Example X.4.5.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open scoped TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CategoryTheory groupCohomology

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- **Classes with trivial coefficients.** Let `G_K` act trivially on a finite module `A`, let
`A ↪ (ℤ/n)^ι` be an embedding with `ι` finite, and let `s` be a finite set of primes. The classes
in `H¹(G_K, A)` unramified outside `s` are at most `C ^ #ι`, where `C` is the number of Galois
characters `χ` with `χ ^ n = 1` unramified at every finite place above a prime outside `s`. -/
theorem card_unramifiedOutside_le_of_injective (A : Rep ℤ (GK K)) [Finite A]
    (hA : ∀ (g : GK K) (a : A), A.ρ g a = a) {n : ℕ} [NeZero n] {ι : Type*} [Finite ι]
    (f : A →+ (ι → ZMod n)) (hf : Function.Injective f) {s : Set Nat.Primes} (hs : s.Finite) :
    Nat.card (unramifiedOutside A s) ≤
      Nat.card {χ : GalChar K // χ ^ n = 1 ∧
        ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} ^ Nat.card ι := by
  classical
  set X := {χ : GalChar K // χ ^ n = 1 ∧ ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v}
  have : Finite X := (finite_galChar_unramifiedOutside hs n).to_subtype
  -- a primitive `n`-th root of unity in `qbar`
  have : NeZero (n : qbar) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot qbar n
  have hmod : ∀ m : ℕ, ω ^ (m % n) = ω ^ m := fun m ↦ by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hω.pow_eq_one, one_pow, mul_one]
  -- a locally constant cocycle for each class; it is a homomorphism
  have hAc : ∀ a : A, IsLocallyConstant fun g : GK K ↦ A.ρ g a :=
    fun a ↦ IsLocallyConstant.of_constant _ fun g g' ↦ (hA g a).trans (hA g' a).symm
  have hrep : ∀ x : nativeH1 A, ∃ z : cocycles₁ A, IsLocallyConstant (z : GK K → A) ∧
      H1π A z = (discreteH1Comparison A hAc x).val :=
    fun x ↦ (mem_continuousClasses_iff A _).mp (discreteH1Comparison A hAc x).2
  choose z hzc hz using hrep
  have hzadd : ∀ x g h, z x (g * h) = z x g + z x h := fun x g h ↦ by
    rw [(mem_cocycles₁_iff (z x)).mp (z x).2, hA, add_comm]
  -- the coordinates of a cocycle are characters of exponent `n`
  let e : ZMod n → qbar := fun c ↦ ω ^ c.val
  have he : ∀ c c' : ZMod n, e (c + c') = e c * e c' := fun c c' ↦ by
    simp only [e]
    rw [ZMod.val_add, hmod, pow_add]
  have he0 : e 0 = 1 := by simp [e]
  let χ : nativeH1 A → ι → GalChar K := fun x i ↦
    { toFun := fun g ↦ e (f (z x g) i)
      map_one' := by
        change e (f (z x 1) i) = 1
        rw [cocycles₁_map_one, map_zero, Pi.zero_apply, he0]
      map_mul' := fun g h ↦ by
        change e (f (z x (g * h)) i) = e (f (z x g) i) * e (f (z x h) i)
        rw [hzadd, map_add, Pi.add_apply, he]
      isOpen_ker := by
        rw [MonoidHom.coe_ker]
        exact ((hzc x).comp fun a ↦ e (f a i)).isOpen_fiber 1 }
  have hχ : ∀ x i g, χ x i g = e (f (z x g) i) := fun _ _ _ ↦ rfl
  have hpow : ∀ x i, χ x i ^ n = 1 := fun x i ↦ CFT.Char.ext fun g ↦ by
    rw [CFT.Char.pow_apply, CFT.Char.one_apply, hχ]
    simp only [e]
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hunr : ∀ x : unramifiedOutside A s, ∀ i, ∀ v : FinPlace K, v.resPrime ∉ s →
      (χ x i).IsUnramified v := by
    intro x i v hv g hg
    obtain ⟨a, ha⟩ := (nativeRestriction_eq_zero_iff A hAc (inertiaAt K (pointAt v)) x.1 (z x.1)
      (hz x.1)).mp (x.2 v.resPrime hv (pointAt v))
    have hg0 : z x.1 g = 0 := (ha ⟨g, hg⟩).trans (by rw [hA, sub_self])
    change χ x.1 i g = 1
    rw [hχ, hg0, map_zero, Pi.zero_apply, he0]
  -- classes with the same characters are equal
  let φ : unramifiedOutside A s → (ι → X) := fun x i ↦ ⟨χ x i, hpow x i, hunr x i⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hzz : ∀ g, z x.1 g = z y.1 g := fun g ↦ hf (funext fun i ↦ by
      have h := congrArg (fun ψ : ι → X ↦ ((ψ i).1 : GalChar K) g) hxy
      simp only [φ, hχ, e] at h
      exact ZMod.val_injective n (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
    refine Subtype.ext ((discreteH1Comparison A hAc).injective (Subtype.ext ?_))
    rw [← hz, ← hz, cocycles₁_ext hzz]
  calc Nat.card (unramifiedOutside A s)
      ≤ Nat.card (ι → X) := Nat.card_le_card_of_injective φ hinj
    _ = Nat.card X ^ Nat.card ι := Nat.card_fun

/-- **Embedding a finite group of exponent dividing `n`.** Let `p` be the least prime factor of a
positive integer `n`. A finite abelian group `A` killed by `n` with at most `p ^ d` elements embeds
into `(ℤ/n)^ι` for some finite type `ι` with `#ι ≤ d`. -/
theorem exists_injective_pi_zmod (A : Type*) [AddCommGroup A] [Finite A] {n : ℕ} [NeZero n]
    (hn : ∀ a : A, n • a = 0) {d : ℕ} (hd : Nat.card A ≤ n.minFac ^ d) :
    ∃ (ι : Type) (_ : Finite ι) (f : A →+ (ι → ZMod n)),
      Function.Injective f ∧ Nat.card ι ≤ d := by
  classical
  obtain ⟨ι, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨(zero_lt_one.trans (hm i)).ne'⟩
  -- each cyclic factor has order dividing `n`
  have hdvd : ∀ i, m i ∣ n := fun i ↦ by
    have h : e.symm (DirectSum.of (fun i ↦ ZMod (m i)) i (n • 1)) = 0 := by
      rw [map_nsmul, map_nsmul]
      exact hn _
    have h' := congrArg (fun x : DirectSum ι (fun i ↦ ZMod (m i)) ↦ x i)
      ((AddEquiv.map_eq_zero_iff e.symm).mp h)
    simp only [DirectSum.of_eq_same, DirectSum.zero_apply, nsmul_eq_mul, mul_one] at h'
    exact (ZMod.natCast_eq_zero_iff n (m i)).mp h'
  choose c hc using hdvd
  -- the embeddings `ℤ/m ↪ ℤ/n`, `x ↦ (n / m) x`
  let g : ∀ i, ZMod (m i) →+ ZMod n := fun i ↦ ZMod.lift (m i)
    ⟨(c i : ℤ) • Int.castAddHom (ZMod n), by
      change (c i : ℤ) • (((m i : ℕ) : ℤ) : ZMod n) = 0
      rw [zsmul_eq_mul, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_mul, mul_comm, ← hc,
        ZMod.natCast_self]⟩
  have hg : ∀ i, Function.Injective (g i) := fun i ↦ by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [ZMod.lift_coe] at hx
    change (c i : ℤ) • (k : ZMod n) = 0 at hx
    rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, hc i, Nat.cast_mul,
      mul_comm (c i : ℤ) k] at hx
    have hc0 : (c i : ℤ) ≠ 0 := by
      have := NeZero.ne n
      rw [hc i] at this
      exact_mod_cast right_ne_zero_of_mul this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k (m i)).mpr ((mul_dvd_mul_iff_right hc0).mp hx)
  let f : A →+ (ι → ZMod n) := AddMonoidHom.mk' (fun a i ↦ g i (e a i)) fun a b ↦ by
    funext i
    simp only [map_add, DirectSum.add_apply, Pi.add_apply]
  have hf : Function.Injective f := fun a b hab ↦ e.injective (DFinsupp.ext fun i ↦
    hg i (congrFun hab i))
  refine ⟨ι, inferInstance, f, hf, ?_⟩
  -- each cyclic factor has at least `max 2 p` elements
  have hcard : Nat.card A = ∏ i, m i := by
    rw [Nat.card_congr (e.toEquiv.trans DFinsupp.equivFunOnFintype), Nat.card_pi]
    simp only [Nat.card_zmod]
  have hq : ∀ i, max 2 n.minFac ≤ m i := fun i ↦
    max_le (hm i) (Nat.minFac_le_of_dvd (hm i) ⟨c i, hc i⟩)
  have h1 : max 2 n.minFac ^ Nat.card ι ≤ Nat.card A := by
    rw [hcard, Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.pow_card_le_prod _ _ _ fun i _ ↦ hq i
  exact (Nat.pow_le_pow_iff_right (one_lt_two.trans_le (le_max_left _ _))).mp
    (h1.trans (hd.trans (Nat.pow_le_pow_left (le_max_right _ _) d)))

/-- **Classes with trivial coefficients of exponent `n`.** Let `G_K` act trivially on a finite
module `A` killed by a positive integer `n` with at most `p ^ d` elements, where `p` is the least
prime factor of `n`, and let `s` be a finite set of primes. The classes in `H¹(G_K, A)` unramified
outside `s` are at most `C ^ d`, where `C` is the number of Galois characters `χ` with `χ ^ n = 1`
unramified at every finite place above a prime outside `s`. -/
theorem card_unramifiedOutside_le_of_trivial (A : Rep ℤ (GK K)) [Finite A]
    (hA : ∀ (g : GK K) (a : A), A.ρ g a = a) {n : ℕ} [NeZero n] (hn : ∀ a : A, n • a = 0)
    {d : ℕ} (hd : Nat.card A ≤ n.minFac ^ d) {s : Set Nat.Primes} (hs : s.Finite) :
    Nat.card (unramifiedOutside A s) ≤
      Nat.card {χ : GalChar K // χ ^ n = 1 ∧
        ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} ^ d := by
  have : Finite {χ : GalChar K // χ ^ n = 1 ∧
      ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} :=
    (finite_galChar_unramifiedOutside hs n).to_subtype
  have : Nonempty {χ : GalChar K // χ ^ n = 1 ∧
      ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} :=
    ⟨⟨1, one_pow n, fun _ _ _ _ ↦ rfl⟩⟩
  obtain ⟨ι, _, f, hf, hι⟩ := exists_injective_pi_zmod A hn hd
  exact (card_unramifiedOutside_le_of_injective A hA f hf hs).trans
    (Nat.pow_le_pow_right Nat.card_pos hι)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
