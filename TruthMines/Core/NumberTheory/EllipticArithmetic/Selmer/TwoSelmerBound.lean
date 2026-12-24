module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.KummerBound
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Unramified
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.RankBound

/-!
# The 2-Selmer group of a curve with full rational 2-torsion

Let `W : y² = (x - e₁)(x - e₂)(x - e₃)` be a split model of an elliptic curve over a number field
`F`, and let `s` be a finite set of rational primes that contains `2` and the primes below the
finite places where the given equation does not have integral coefficients and unit
discriminant. Let `S` be the set of primes of `𝓞 F` above `s`. This file bounds the Core
`2`-Selmer group and `Ш(W/F)[2]` explicitly:

`#Sel_2(W/F) ≤ #F⟮S, 2⟯² ≤ (2 ^ (#S + r_F + 1) · #Cl(F)[2])²`,

`2 ^ (rank W(F) + 2) · #Ш(W/F)[2] ≤ (2 ^ (#S + r_F + 1) · #Cl(F)[2])²`,

where `r_F` is the unit rank of `F`.

## Main statements

* `card_unramifiedOutside_le_of_trivial`: if `G_K` acts trivially on a finite module `A` killed
  by `2` with at most `2 ^ d` elements, the classes in `H¹(G_K, A)` unramified outside `s` are at
  most `C ^ d`, where `C` counts the quadratic characters unramified outside `s`.
* `card_pointSelmerN_two_le`, `card_pointSelmerN_two_le_pow`: the bounds for `Sel_2(W/F)`.
* `two_pow_finrank_add_two_mul_card_pointShaN_le`: the bound for the rank and `Ш(W/F)[2]`.

## Proof

The geometric two-torsion points of a split model are `0` and the three points `(eᵢ, 0)`. So
`G_F` acts trivially on `W[2]`, which has at most four elements. A cocycle with values in a
trivial module is a homomorphism, and its coordinates in an `𝔽₂`-basis of `W[2]` are quadratic
characters. The Selmer classes are unramified outside `s` (`pointSelmerN_le_unramifiedOutside`),
so these characters are unramified outside `s`, and the quadratic characters unramified outside
`s` inject into `F⟮S, 2⟯` (`card_quadraticChar_unramifiedOutside_le_pow`). The bound for `Ш[2]`
follows from `#Sel_2 = 2 ^ rank · #W(F)[2] · #Ш[2]` (`card_pointSelmerN`) and `#W(F)[2] ≥ 4`.

This refines `IsSplitModel.two_pow_finrank_add_two_le` by the factor `#Ш(W/F)[2]`, with a
different set `S`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Proposition X.1.4 and the proof
  of Theorem X.4.2(b).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Module NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open scoped TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CategoryTheory groupCohomology WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

attribute [local instance] qbAlg

section Trivial

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem neg_one_pow_val_injective :
    Function.Injective fun a : ZMod 2 ↦ (-1 : qbar) ^ a.val := by
  have h : (-1 : qbar) ≠ 1 := by norm_num
  intro a b hab
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  refine ZMod.val_injective 2 ?_
  rcases (by omega : a.val = 0 ∨ a.val = 1) with ha' | ha' <;>
    rcases (by omega : b.val = 0 ∨ b.val = 1) with hb' | hb' <;>
    simp only [ha', hb', pow_zero, pow_one] at hab ⊢
  · exact absurd hab.symm h
  · exact absurd hab h

/-- **Classes in a trivial module of exponent two.** Let `G_K` act trivially on a finite module
`A` killed by `2` with at most `2 ^ d` elements, and let `s` be a finite set of primes. The
classes in `H¹(G_K, A)` unramified outside `s` are at most `C ^ d`, where `C` is the number of
Galois characters `χ` with `χ ^ 2 = 1` unramified at every finite place above a prime outside
`s`. -/
theorem card_unramifiedOutside_le_of_trivial (A : Rep ℤ (GK K)) [Finite A]
    (hA : ∀ (g : GK K) (a : A), A.ρ g a = a) (h2 : ∀ a : A, 2 • a = 0) {d : ℕ}
    (hd : Nat.card A ≤ 2 ^ d) {s : Set Nat.Primes} (hs : s.Finite) :
    Nat.card (unramifiedOutside A s) ≤
      Nat.card {χ : GalChar K // χ ^ 2 = 1 ∧
        ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} ^ d := by
  classical
  set X := {χ : GalChar K // χ ^ 2 = 1 ∧ ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v}
  have : Finite X := (finite_galChar_unramifiedOutside hs 2).to_subtype
  have : Nonempty X := ⟨⟨1, one_pow 2, fun _ _ _ _ ↦ rfl⟩⟩
  -- an `𝔽₂`-basis of `A`
  let : Module (ZMod 2) A := AddCommGroup.zmodModule h2
  have : Module.Finite (ZMod 2) A := Module.Finite.of_finite
  set r := finrank (ZMod 2) A
  have hr : r ≤ d := by
    have hcard : Nat.card A = 2 ^ r := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp (hcard ▸ hd)
  let b := Module.finBasis (ZMod 2) A
  -- a locally constant cocycle for each class; it is a homomorphism
  have hAc : ∀ a : A, IsLocallyConstant fun g : GK K ↦ A.ρ g a :=
    fun a ↦ IsLocallyConstant.of_constant _ fun g g' ↦ (hA g a).trans (hA g' a).symm
  have hrep : ∀ x : nativeH1 A, ∃ z : cocycles₁ A, IsLocallyConstant (z : GK K → A) ∧
      H1π A z = (discreteH1Comparison A hAc x).val :=
    fun x ↦ (mem_continuousClasses_iff A _).mp (discreteH1Comparison A hAc x).2
  choose z hzc hz using hrep
  have hzadd : ∀ x g h, z x (g * h) = z x g + z x h := fun x g h ↦ by
    rw [(mem_cocycles₁_iff (z x)).mp (z x).2, hA, add_comm]
  -- the coordinates of a cocycle are quadratic characters
  let sgn : ZMod 2 → qbar := fun c ↦ (-1 : qbar) ^ c.val
  have hsgn : ∀ c c' : ZMod 2, sgn (c + c') = sgn c * sgn c' := fun c c' ↦ by
    simp only [sgn]
    rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]
  have hsgn0 : sgn 0 = 1 := by simp [sgn]
  let χ : nativeH1 A → Fin r → GalChar K := fun x i ↦
    { toFun := fun g ↦ sgn (b.coord i (z x g))
      map_one' := by
        change sgn (b.coord i (z x 1)) = 1
        rw [cocycles₁_map_one, map_zero, hsgn0]
      map_mul' := fun g h ↦ by
        change sgn (b.coord i (z x (g * h))) = sgn (b.coord i (z x g)) * sgn (b.coord i (z x h))
        rw [hzadd, map_add, hsgn]
      isOpen_ker := by
        rw [MonoidHom.coe_ker]
        exact ((hzc x).comp fun a ↦ sgn (b.coord i a)).isOpen_fiber 1 }
  have hχ : ∀ x i g, χ x i g = sgn (b.coord i (z x g)) := fun _ _ _ ↦ rfl
  have hpow : ∀ x i, χ x i ^ 2 = 1 := fun x i ↦ CFT.Char.ext fun g ↦ by
    rw [CFT.Char.pow_apply, CFT.Char.one_apply, hχ]
    simp only [sgn]
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hunr : ∀ x : unramifiedOutside A s, ∀ i, ∀ v : FinPlace K, v.resPrime ∉ s →
      (χ x i).IsUnramified v := by
    intro x i v hv g hg
    obtain ⟨a, ha⟩ := (nativeRestriction_eq_zero_iff A hAc (inertiaAt K (pointAt v)) x.1 (z x.1)
      (hz x.1)).mp (x.2 v.resPrime hv (pointAt v))
    have hg0 : z x.1 g = 0 := (ha ⟨g, hg⟩).trans (by rw [hA, sub_self])
    change χ x.1 i g = 1
    rw [hχ, hg0, map_zero, hsgn0]
  -- classes with the same characters are equal
  let f : unramifiedOutside A s → (Fin r → X) := fun x i ↦ ⟨χ x i, hpow x i, hunr x i⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hzz : ∀ g, z x.1 g = z y.1 g := fun g ↦ b.ext_elem fun i ↦ by
      have h := congrArg (fun φ : Fin r → X ↦ ((φ i).1 : GalChar K) g) hxy
      simp only [f, hχ] at h
      exact neg_one_pow_val_injective h
    refine Subtype.ext ((discreteH1Comparison A hAc).injective (Subtype.ext ?_))
    rw [← hz, ← hz, cocycles₁_ext hzz]
  calc Nat.card (unramifiedOutside A s)
      ≤ Nat.card (Fin r → X) := Nat.card_le_card_of_injective f hinj
    _ = Nat.card X ^ r := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ Nat.card X ^ d := Nat.pow_le_pow_right Nat.card_pos hr

end Trivial

section Split

variable (F : IntermediateField ℚ ℂ) [NumberField F]

private theorem isSplitModel_baseChange {L M : Type*} [Field L] [Field M] [Algebra L M]
    {W : WeierstrassCurve L} {e₁ e₂ e₃ : L} (h : IsSplitModel W e₁ e₂ e₃) :
    IsSplitModel (W.baseChange M) (algebraMap L M e₁) (algebraMap L M e₂)
      (algebraMap L M e₃) where
  a₁ := by simp [h.a₁]
  a₃ := by simp [h.a₃]
  a₂ := by simp [h.a₂]
  a₄ := by simp [h.a₄]
  a₆ := by simp [h.a₆]
  ne₁₂ := (algebraMap L M).injective.ne h.ne₁₂
  ne₁₃ := (algebraMap L M).injective.ne h.ne₁₃
  ne₂₃ := (algebraMap L M).injective.ne h.ne₂₃

private theorem isSplitModel_swap₁₃ {L : Type*} [Field L] {W : WeierstrassCurve L}
    {e₁ e₂ e₃ : L} (h : IsSplitModel W e₁ e₂ e₃) : IsSplitModel W e₃ e₂ e₁ where
  a₁ := h.a₁
  a₃ := h.a₃
  a₂ := by rw [h.a₂]; ring
  a₄ := by rw [h.a₄]; ring
  a₆ := by rw [h.a₆]; ring
  ne₁₂ := h.ne₂₃.symm
  ne₁₃ := h.ne₁₃.symm
  ne₂₃ := h.ne₁₂.symm

variable {F} {W : WeierstrassCurve F} {e₁ e₂ e₃ : F}

/-- The geometric two-torsion points of a split model are `0` and the three points `(eᵢ, 0)`. -/
private theorem two_torsion_cases (h : IsSplitModel W e₁ e₂ e₃) {P : GeometricPoints W}
    (hP : 2 • P = 0) :
    P = 0 ∨ P = (isSplitModel_baseChange (M := qbar) h).torsionPoint ∨
      P = (isSplitModel_baseChange (M := qbar) h).swap₁₂.torsionPoint ∨
      P = (isSplitModel_swap₁₃ (isSplitModel_baseChange (M := qbar) h)).torsionPoint := by
  set h' := isSplitModel_baseChange (M := qbar) h
  cases P with
  | zero => exact Or.inl rfl
  | some x y hxy =>
    right
    have hneg : (Point.some x y hxy : GeometricPoints W) = -Point.some x y hxy :=
      eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact hP)
    rw [Point.neg_some, Point.some.injEq] at hneg
    have hy : y = 0 := by
      have e : y = -y := hneg.2.trans (h'.negY_eq x y)
      have e2 : (2 : qbar) * y = 0 := by linear_combination e
      exact (mul_eq_zero.mp e2).resolve_left two_ne_zero
    have he := (h'.equation_iff x y).mp hxy.1
    rw [hy] at he
    have h0 : (x - algebraMap F qbar e₁) * (x - algebraMap F qbar e₂) *
        (x - algebraMap F qbar e₃) = 0 := by rw [← he]; ring
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (h'.some_eq_torsionPoint hxy (sub_eq_zero.mp h1))
      · exact Or.inr (Or.inl (h'.swap₁₂.some_eq_torsionPoint hxy (sub_eq_zero.mp h2)))
    · exact Or.inr (Or.inr ((isSplitModel_swap₁₃ h').some_eq_torsionPoint hxy (sub_eq_zero.mp h3)))

/-- `G_F` fixes the geometric two-torsion points of a split model. -/
private theorem pointGaloisMap_eq_of_two_nsmul (h : IsSplitModel W e₁ e₂ e₃) (g : GK F)
    {P : GeometricPoints W} (hP : 2 • P = 0) : pointGaloisMap W g P = P := by
  rcases two_torsion_cases h hP with rfl | rfl | rfl | rfl
  · exact map_zero _
  all_goals simp only [pointGaloisMap, IsSplitModel.torsionPoint, Point.map_some, AlgHom.commutes,
    map_zero]

/-- A split model has at most four geometric two-torsion points. -/
private theorem card_wTorsion_two_le (h : IsSplitModel W e₁ e₂ e₃) :
    Nat.card (WTorsion W 2) ≤ 2 ^ 2 := by
  set h' := isSplitModel_baseChange (M := qbar) h
  let S : Finset (GeometricPoints W) := {0, h'.torsionPoint, h'.swap₁₂.torsionPoint,
    (isSplitModel_swap₁₃ h').torsionPoint}
  have hS : ∀ P : GeometricPoints W, 2 • P = 0 → P ∈ S := fun P hP ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    exact two_torsion_cases h hP
  calc Nat.card (WTorsion W 2)
      ≤ Nat.card S := Nat.card_le_card_of_injective (fun a ↦ ⟨a.val, hS a.val a.2⟩)
        fun a b hab ↦ Subtype.ext (congrArg (fun q : S ↦ (q : GeometricPoints W)) hab)
    _ = S.card := Nat.card_eq_finsetCard S
    _ ≤ 2 ^ 2 := Finset.card_le_four

variable (F) in
/-- **The 2-Selmer group of a split model.** Let `W` be a split model of an elliptic curve over
a number field `F`, and let `s` be a finite set of primes containing `2` and the primes below the
finite places where the given equation does not have integral coefficients and unit
discriminant. Then `#Sel_2(W/F) ≤ #F⟮S, 2⟯²` for the set `S` of primes of `𝓞 F` above `s`. -/
theorem card_pointSelmerN_two_le (W : WeierstrassCurve F) [W.IsElliptic]
    (h : IsSplitModel W e₁ e₂ e₃) {s : Set Nat.Primes} (hs : s.Finite)
    (h2 : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    Nat.card (pointSelmerN F W 2) ≤
      Nat.card (selmerGroup (R := 𝓞 F) (K := F) (S := {v : FinPlace F | v.resPrime ∈ s})
        (n := 2)) ^ 2 := by
  have hn : ∀ p : Nat.Primes, p ∉ s → ¬(p : ℕ) ∣ 2 := fun p hp hd ↦
    hp (by rwa [show p = ⟨2, Nat.prime_two⟩ from
      Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp hd)])
  have hle := pointSelmerN_le_unramifiedOutside F W hn hW
  have : Finite (WTorsion W 2) := finite_wTorsion W two_ne_zero
  have := finite_unramifiedOutside (WTorsion W 2)
    (repTorsion_locallyConstant (WModule W) 2 (locallyConstant_pointOrbit W)) hs
  have hA : ∀ (g : GK F) (a : WTorsion W 2), (WTorsion W 2).ρ g a = a := fun g a ↦
    Subtype.ext (pointGaloisMap_eq_of_two_nsmul h g (P := a.val) a.2)
  have h2A : ∀ a : WTorsion W 2, 2 • a = 0 := fun a ↦ Subtype.ext a.2
  calc Nat.card (pointSelmerN F W 2)
      ≤ Nat.card (unramifiedOutside (WTorsion W 2) s) :=
        Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hle)
    _ ≤ _ := card_unramifiedOutside_le_of_trivial _ hA h2A (card_wTorsion_two_le h) hs
    _ ≤ _ := Nat.pow_le_pow_left
        (card_galChar_unramifiedOutside_le (IsPrimitiveRoot.neg_one 0 (by decide)) hs) 2

variable (F) in
/-- **An explicit bound for the 2-Selmer group of a split model.** Under the hypotheses of
`card_pointSelmerN_two_le`, `#Sel_2(W/F) ≤ (2 ^ (#S + r + 1) · #Cl(F)[2])²`, where `r` is the unit
rank of `F`. -/
theorem card_pointSelmerN_two_le_pow (W : WeierstrassCurve F) [W.IsElliptic]
    (h : IsSplitModel W e₁ e₂ e₃) {s : Set Nat.Primes} (hs : s.Finite)
    (h2 : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    Nat.card (pointSelmerN F W 2) ≤
      (2 ^ ({v : FinPlace F | v.resPrime ∈ s}.ncard + Units.rank F + 1) *
        Nat.card (powMonoidHom 2 : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F)).ker) ^ 2 :=
  (card_pointSelmerN_two_le F W h hs h2 hW).trans
    (Nat.pow_le_pow_left (card_selmerGroup_le (finite_setOf_resPrime_mem hs) two_pos) 2)

variable (F) in
/-- **An explicit bound for the rank and `Ш[2]` of a split model.** Under the hypotheses of
`card_pointSelmerN_two_le`,
`2 ^ (rank W(F) + 2) · #Ш(W/F)[2] ≤ (2 ^ (#S + r + 1) · #Cl(F)[2])²`, where `r` is the unit rank
of `F`. -/
theorem two_pow_finrank_add_two_mul_card_pointShaN_le (W : WeierstrassCurve F) [W.IsElliptic]
    (h : IsSplitModel W e₁ e₂ e₃) {s : Set Nat.Primes} (hs : s.Finite)
    (h2 : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    2 ^ (finrank ℤ (BasePoints W) + 2) * Nat.card (pointShaN F W 2) ≤
      (2 ^ ({v : FinPlace F | v.resPrime ∈ s}.ncard + Units.rank F + 1) *
        Nat.card (powMonoidHom 2 : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F)).ker) ^ 2 := by
  classical
  have h4 : 4 ≤ Nat.card (nsmulAddMonoidHom (α := BasePoints W) 2).ker :=
    (isSplitModel_baseChange (M := F) h).four_le_card_two_torsion
  calc 2 ^ (finrank ℤ (BasePoints W) + 2) * Nat.card (pointShaN F W 2)
      = 2 ^ finrank ℤ (BasePoints W) * 4 * Nat.card (pointShaN F W 2) := by ring
    _ ≤ 2 ^ finrank ℤ (BasePoints W) * Nat.card (nsmulAddMonoidHom (α := BasePoints W) 2).ker *
          Nat.card (pointShaN F W 2) := by gcongr
    _ = Nat.card (pointSelmerN F W 2) := (card_pointSelmerN F W two_ne_zero).symm
    _ ≤ _ := card_pointSelmerN_two_le_pow F W h hs h2 hW

end Split

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
