module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.RationalTorsionBound
public import TruthMines.Core.NumberTheory.Arith.Relative

/-!
# Selmer groups bounded over a field that trivializes the torsion

Let `W` be an elliptic curve over a number field `F` and let `n` be a positive integer. Let
`L ⊇ F` be a number field that contains a primitive `n`-th root of unity and over which `G_L`
fixes every geometric `n`-torsion point; such fields exist (`exists_le_trivializing`). Let `s` be a
finite set of rational primes containing the prime divisors of `n` and the primes below the finite
places where the given equation does not have integral coefficients and unit discriminant, and let
`S_L` be the set of primes of `𝓞 L` above `s`. If `#W[n] ≤ p ^ d` for the least prime factor `p`
of `n`, this file proves

`#Sel_n(W/F) ≤ #W[n] ^ [G_F : G_L] · #L⟮S_L, n⟯ ^ d`,

`#L⟮S_L, n⟯ ≤ n ^ (#S_L + r_L + 1) · #Cl(L)[n]`,

where `[G_F : G_L] = [L : F]` (`index_GKrel`) and `r_L` is the unit rank of `L`. Unlike
`RationalTorsionBound.lean`, there is no hypothesis on the torsion of `W` or on the roots of unity
in `F`.

## Main statements

* `card_unramifiedOutside_le_of_le`: let `G_L ≤ G_K` act trivially on a finite `G_K`-module `A`
  with an embedding `A ↪ (ℤ/n)^ι`. The classes in `H¹(G_K, A)` unramified outside `s` are at most
  `#A ^ [G_K : G_L] · C_L ^ #ι`, where `C_L` counts the characters `χ` of `L` with `χ ^ n = 1`
  unramified outside `s`.
* `exists_le_trivializing`: a number field `L ⊇ F` containing a primitive `n`-th root of unity on
  which `G_L` fixes `W[n]`.
* `card_pointSelmerN_le_of_le`, `card_pointSelmerN_le_of_le_pow`: the bounds displayed above.
* `pow_finrank_mul_card_mul_card_pointShaN_le_of_le`: the same bound for
  `n ^ rank W(F) · #W(F)[n] · #Ш(W/F)[n]`, via `card_pointSelmerN`.
* `exists_card_pointSelmerN_le`: for every elliptic curve and every `n`, some number field `L ⊇ F`
  gives the last bound.

## Proof

Restricted to `G_L`, a cocycle with values in `A` is a homomorphism, and its coordinates in
`(ℤ/n)^ι` give characters of `L` of exponent `n`. Inertia of `L` at an embedding `ι` maps into
inertia of `K` at `ι`, so these characters are unramified outside `s` when the class is. Two
classes with the same characters have cocycles that agree on `G_L`; such cocycles agree on `G_K`
once they agree on a set of representatives of `G_K / G_L`. This gives the factor
`#A ^ [G_K : G_L]`. The field `L` is the fixed field of the open subgroup of `G_F` fixing a
primitive `n`-th root of unity and the finitely many points of `W[n]` (`exists_GKrel_eq`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Section VIII.1 (the reduction to
  a field containing `E[m]`) and the proof of Theorem X.4.2(b).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open scoped TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CategoryTheory groupCohomology WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

attribute [local instance] qbAlg

section Relative

variable {K L : IntermediateField ℚ ℂ} [NumberField L]

omit [NumberField L] in
/-- Inertia of the larger field at an embedding lies in inertia of the smaller field. -/
private theorem inclusion_mem_inertiaAt (h : K ≤ L) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Local.Qpbar p) {g : GK L} (hg : g ∈ inertiaAt L ι) :
    Subgroup.inclusion (GK_antitone h) g ∈ inertiaAt K ι := by
  obtain ⟨y, hy, rfl⟩ := hg
  exact ⟨⟨y.1, GK_antitone h y.2⟩, hy, rfl⟩

/-- **Classes trivialized by a finite extension.** Let `K ≤ L` be number fields, let `G_K` act on
a finite module `A` through a locally constant action that is trivial on `G_L`, let
`A ↪ (ℤ/n)^ι` be an embedding with `ι` finite, and let `s` be a finite set of primes. The classes
in `H¹(G_K, A)` unramified outside `s` are at most `#A ^ [G_K : G_L] · C_L ^ #ι`, where `C_L` is
the number of Galois characters `χ` of `L` with `χ ^ n = 1` unramified at every finite place above
a prime outside `s`. -/
theorem card_unramifiedOutside_le_of_le (A : Rep ℤ (GK K)) [Finite A]
    (hAc : ∀ a : A, IsLocallyConstant fun g : GK K ↦ A.ρ g a) (h : K ≤ L)
    (hA : ∀ g ∈ GKrel K L, ∀ a : A, A.ρ g a = a) {n : ℕ} [NeZero n] {ι : Type*} [Finite ι]
    (f : A →+ (ι → ZMod n)) (hf : Function.Injective f) {s : Set Nat.Primes} (hs : s.Finite) :
    Nat.card (unramifiedOutside A s) ≤
      Nat.card A ^ (GKrel K L).index *
        Nat.card {χ : GalChar L // χ ^ n = 1 ∧
          ∀ v : FinPlace L, v.resPrime ∉ s → χ.IsUnramified v} ^ Nat.card ι := by
  classical
  set X := {χ : GalChar L // χ ^ n = 1 ∧ ∀ v : FinPlace L, v.resPrime ∉ s → χ.IsUnramified v}
  set U := GKrel K L
  have : Finite X := (finite_galChar_unramifiedOutside hs n).to_subtype
  have : U.FiniteIndex := inferInstance
  -- the inclusion `G_L → G_K`, with image `U`
  set j : GK L →* GK K := Subgroup.inclusion (GK_antitone h)
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjU : ∀ g, j g ∈ U := fun g ↦ mem_GKrel.mpr g.2
  have hUj : ∀ u ∈ U, ∃ g, j g = u := fun u hu ↦ ⟨⟨u, mem_GKrel.mp hu⟩, rfl⟩
  -- a primitive `n`-th root of unity in `qbar`
  have : NeZero (n : qbar) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot qbar n
  have hmod : ∀ m : ℕ, ω ^ (m % n) = ω ^ m := fun m ↦ by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hω.pow_eq_one, one_pow, mul_one]
  let e : ZMod n → qbar := fun c ↦ ω ^ c.val
  have he : ∀ c c' : ZMod n, e (c + c') = e c * e c' := fun c c' ↦ by
    simp only [e]
    rw [ZMod.val_add, hmod, pow_add]
  have he0 : e 0 = 1 := by simp [e]
  -- a locally constant cocycle for each class
  have hrep : ∀ x : nativeH1 A, ∃ z : cocycles₁ A, IsLocallyConstant (z : GK K → A) ∧
      H1π A z = (discreteH1Comparison A hAc x).val :=
    fun x ↦ (mem_continuousClasses_iff A _).mp (discreteH1Comparison A hAc x).2
  choose z hzc hz using hrep
  have hcoc : ∀ x g g', z x (g * g') = z x g + A.ρ g (z x g') := fun x g g' ↦ by
    rw [(mem_cocycles₁_iff (z x)).mp (z x).2, add_comm]
  -- on `G_L` a cocycle is a homomorphism; its coordinates are characters of exponent `n`
  have hzadd : ∀ x g g', z x (j (g * g')) = z x (j g) + z x (j g') := fun x g g' ↦ by
    rw [map_mul, hcoc, hA _ (hjU g)]
  let χ : nativeH1 A → ι → GalChar L := fun x i ↦
    { toFun := fun g ↦ e (f (z x (j g)) i)
      map_one' := by
        change e (f (z x (j 1)) i) = 1
        rw [map_one, cocycles₁_map_one, map_zero, Pi.zero_apply, he0]
      map_mul' := fun g g' ↦ by
        change e (f (z x (j (g * g'))) i) = e (f (z x (j g)) i) * e (f (z x (j g')) i)
        rw [hzadd, map_add, Pi.add_apply, he]
      isOpen_ker := by
        rw [MonoidHom.coe_ker]
        exact (((hzc x).comp_continuous hj).comp fun a ↦ e (f a i)).isOpen_fiber 1 }
  have hχ : ∀ x i g, χ x i g = e (f (z x (j g)) i) := fun _ _ _ ↦ rfl
  have hpow : ∀ x i, χ x i ^ n = 1 := fun x i ↦ CFT.Char.ext fun g ↦ by
    rw [CFT.Char.pow_apply, CFT.Char.one_apply, hχ]
    simp only [e]
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hunr : ∀ x : unramifiedOutside A s, ∀ i, ∀ v : FinPlace L, v.resPrime ∉ s →
      (χ x i).IsUnramified v := by
    intro x i v hv g hg
    obtain ⟨a, ha⟩ := (nativeRestriction_eq_zero_iff A hAc (inertiaAt K (pointAt v)) x.1 (z x.1)
      (hz x.1)).mp (x.2 v.resPrime hv (pointAt v))
    have hg0 : z x.1 (j g) = 0 :=
      (ha ⟨j g, inclusion_mem_inertiaAt h (pointAt v) hg⟩).trans
        (by rw [hA _ (hjU g), sub_self])
    change χ x.1 i g = 1
    rw [hχ, hg0, map_zero, Pi.zero_apply, he0]
  -- classes with the same characters have cocycles that agree on `U`
  let φ : unramifiedOutside A s → (ι → X) := fun x i ↦ ⟨χ x i, hpow x i, hunr x i⟩
  have hφ : ∀ x y, φ x = φ y → ∀ u ∈ U, z x.1 u = z y.1 u := by
    intro x y hxy u hu
    obtain ⟨g, rfl⟩ := hUj u hu
    refine hf (funext fun i ↦ ?_)
    have h' := congrArg (fun ψ : ι → X ↦ ((ψ i).1 : GalChar L) g) hxy
    simp only [φ, hχ, e] at h'
    exact ZMod.val_injective n (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h')
  -- record the values on coset representatives relative to a chosen class with the same characters
  have : Nonempty (unramifiedOutside A s) := ⟨0⟩
  let r : unramifiedOutside A s → unramifiedOutside A s := fun x ↦ Function.invFun φ (φ x)
  have hr : ∀ x, φ (r x) = φ x := fun x ↦ Function.invFun_eq ⟨x, rfl⟩
  let ψ : unramifiedOutside A s → (ι → X) × (GK K ⧸ U → A) :=
    fun x ↦ (φ x, fun q ↦ z x.1 q.out - z (r x).1 q.out)
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have h1 : φ x = φ y := congrArg Prod.fst hxy
    have hrr : r x = r y := by simp only [r, h1]
    have h2 : ∀ q : GK K ⧸ U, z x.1 q.out = z y.1 q.out := fun q ↦ by
      have := congrFun (congrArg Prod.snd hxy) q
      simp only [ψ, hrr] at this
      exact sub_left_injective this
    have hzz : ∀ g, z x.1 g = z y.1 g := fun g ↦ by
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
      have hq := h2 (g : GK K ⧸ U)
      rw [hu, hcoc, hcoc, hφ x y h1 u u.2] at hq
      exact add_right_cancel hq
    refine Subtype.ext ((discreteH1Comparison A hAc).injective (Subtype.ext ?_))
    rw [← hz, ← hz, cocycles₁_ext hzz]
  calc Nat.card (unramifiedOutside A s)
      ≤ Nat.card ((ι → X) × (GK K ⧸ U → A)) := Nat.card_le_card_of_injective ψ hψ
    _ = Nat.card A ^ U.index * Nat.card X ^ Nat.card ι := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, mul_comm, Subgroup.index]

end Relative

section Curve

variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]

variable (F) in
/-- **A field trivializing the `n`-torsion.** For an elliptic curve `W` over a number field `F`
and a positive integer `n`, there is a number field `L ⊇ F` containing a primitive `n`-th root of
unity such that `G_L` fixes every geometric `n`-torsion point of `W`. -/
theorem exists_le_trivializing (W : WeierstrassCurve F) [W.IsElliptic] (n : ℕ) [NeZero n] :
    ∃ L : IntermediateField ℚ ℂ, ∃ _ : NumberField L, F ≤ L ∧
      (∃ ζ : L, IsPrimitiveRoot ζ n) ∧
      ∀ g ∈ GKrel F L, ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P := by
  have : NeZero (n : qbar) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot qbar n
  have : (W.toAffine⁄qbar).IsElliptic := inferInstanceAs (W.map (algebraMap F qbar)).IsElliptic
  have hfin : {P : GeometricPoints W | n • P = 0}.Finite :=
    finite_torsion_algebraicallyClosed (W.toAffine⁄qbar) (NeZero.ne n)
  -- the subgroup of `G_F` fixing `ω` and `W[n]`
  let U : Subgroup (GK F) :=
    { carrier := {g | (g : GQ) ω = ω ∧
        ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P}
      mul_mem' := fun {a b} ha hb ↦ ⟨by rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hb.1, ha.1],
        fun P hP ↦ by rw [pointGaloisMap_mul, hb.2 P hP, ha.2 P hP]⟩
      one_mem' := ⟨rfl, fun P _ ↦ pointGaloisMap_one W P⟩
      inv_mem' := fun {a} ha ↦ ⟨by
          conv_lhs => rw [← ha.1]
          rw [Subgroup.coe_inv, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply],
        fun P hP ↦ by
          conv_lhs => rw [← ha.2 P hP]
          rw [← pointGaloisMap_mul, inv_mul_cancel, pointGaloisMap_one]⟩ }
  have hω' : IsOpen {g : GK F | (g : GQ) ω = ω} := by
    have : IsLocallyConstant fun g : GK F ↦ (g : GQ) ω := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      exact (continuous_subtype_val.tendsto g).eventually
        (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic ω) (g : GQ))
    exact this.isOpen_fiber ω
  have hU : IsOpen (U : Set (GK F)) := by
    have hset : (U : Set (GK F)) = {g : GK F | (g : GQ) ω = ω} ∩
        ⋂ P ∈ {P : GeometricPoints W | n • P = 0}, {g : GK F | pointGaloisMap W g P = P} := by
      ext g
      simp only [U, Subgroup.coe_set_mk, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [hset]
    exact hω'.inter (hfin.isOpen_biInter fun P _ ↦ (locallyConstant_pointOrbit W P).isOpen_fiber P)
  obtain ⟨L, hL, hFL, hLU⟩ := exists_GKrel_eq U hU
  refine ⟨L, hL, hFL, ?_, fun g hg ↦ (hLU.le hg).2⟩
  have hωL : ((ω : qbar) : ℂ) ∈ L := (forall_GK_apply_eq_iff L).mp fun g hg ↦
    (hLU.le (show (⟨g, GK_antitone hFL hg⟩ : GK F) ∈ GKrel F L from hg)).1
  refine ⟨⟨ω, hωL⟩, (IsPrimitiveRoot.map_iff_of_injective (f := inclAlg L)
    (inclAlg L).injective).mp ?_⟩
  rw [show inclAlg L ⟨ω, hωL⟩ = ω from Subtype.ext rfl]
  exact hω

variable (F) in
/-- **An explicit bound for the `n`-Selmer group of every elliptic curve.** Let `L ⊇ F` be a number
field containing a primitive `n`-th root of unity such that `G_L` fixes every geometric `n`-torsion
point of `W`, and let `s` be a finite set of primes containing the prime divisors of `n` such that
`W` has an integral good model at every finite place above a prime outside `s`. If
`#W[n] ≤ p ^ d` for the least prime factor `p` of `n`, then
`#Sel_n(W/F) ≤ #W[n] ^ [G_F : G_L] · #L⟮S_L, n⟯ ^ d`, where `S_L` is the set of primes of `𝓞 L`
above `s` and `[G_F : G_L] = [L : F]`. -/
theorem card_pointSelmerN_le_of_le (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} [NeZero n]
    (h : F ≤ L) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (htriv : ∀ g ∈ GKrel F L, ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (WTorsion W n) ≤ n.minFac ^ d) :
    Nat.card (pointSelmerN F W n) ≤
      Nat.card (WTorsion W n) ^ (GKrel F L).index *
        Nat.card (selmerGroup (R := 𝓞 L) (K := L) (S := {v : FinPlace L | v.resPrime ∈ s})
          (n := n)) ^ d := by
  have : Finite (WTorsion W n) := finite_wTorsion W (NeZero.ne n)
  have := finite_selmerGroup (K := L) (finite_setOf_resPrime_mem hs) (Nat.pos_of_neZero n)
  obtain ⟨ι, _, f, hf, hιd⟩ := exists_injective_pi_zmod (WTorsion W n) (n := n)
    (fun a ↦ Subtype.ext a.2) hd
  calc Nat.card (pointSelmerN F W n)
      ≤ Nat.card (unramifiedOutside (WTorsion W n) s) :=
        card_pointSelmerN_le_card_unramifiedOutside F W hs hn hW
    _ ≤ _ := card_unramifiedOutside_le_of_le _
        (repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W)) h
        (fun g hg a ↦ Subtype.ext (htriv g hg a.val a.2)) f hf hs
    _ ≤ _ := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (card_galChar_unramifiedOutside_le hζ hs) _).trans
          (Nat.pow_le_pow_right Nat.card_pos hιd))

variable (F) in
/-- **An explicit bound for the `n`-Selmer group of every elliptic curve.** Under the hypotheses
of `card_pointSelmerN_le_of_le`,
`#Sel_n(W/F) ≤ #W[n] ^ [G_F : G_L] · (n ^ (#S_L + r_L + 1) · #Cl(L)[n]) ^ d`, where `r_L` is the
unit rank of `L`. -/
theorem card_pointSelmerN_le_of_le_pow (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    [NeZero n] (h : F ≤ L) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (htriv : ∀ g ∈ GKrel F L, ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (WTorsion W n) ≤ n.minFac ^ d) :
    Nat.card (pointSelmerN F W n) ≤
      Nat.card (WTorsion W n) ^ (GKrel F L).index *
        (n ^ ({v : FinPlace L | v.resPrime ∈ s}.ncard + Units.rank L + 1) *
          Nat.card (powMonoidHom n : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker) ^ d :=
  (card_pointSelmerN_le_of_le F W h hζ htriv hs hn hW hd).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (card_selmerGroup_le (finite_setOf_resPrime_mem hs)
      (Nat.pos_of_neZero n)) d))

variable (F) in
/-- **An explicit bound for the rank and `Ш[n]` of every elliptic curve.** Under the hypotheses of
`card_pointSelmerN_le_of_le`, `n ^ rank W(F) · #W(F)[n] · #Ш(W/F)[n]` is at most
`#W[n] ^ [G_F : G_L] · (n ^ (#S_L + r_L + 1) · #Cl(L)[n]) ^ d`. -/
theorem pow_finrank_mul_card_mul_card_pointShaN_le_of_le (W : WeierstrassCurve F)
    [W.IsElliptic] {n : ℕ} [NeZero n] (h : F ≤ L) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (htriv : ∀ g ∈ GKrel F L, ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (WTorsion W n) ≤ n.minFac ^ d) :
    n ^ Module.finrank ℤ (BasePoints W) *
        Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker * Nat.card (pointShaN F W n) ≤
      Nat.card (WTorsion W n) ^ (GKrel F L).index *
        (n ^ ({v : FinPlace L | v.resPrime ∈ s}.ncard + Units.rank L + 1) *
          Nat.card (powMonoidHom n : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker) ^ d :=
  (card_pointSelmerN F W (NeZero.ne n)).symm.trans_le
    (card_pointSelmerN_le_of_le_pow F W h hζ htriv hs hn hW hd)

variable (F) in
/-- **The `n`-Selmer group of every elliptic curve is explicitly bounded over some field.** For
every elliptic curve `W` over a number field `F`, every positive integer `n`, every finite set `s`
of primes as in `card_pointSelmerN_le_of_le` and every `d` with `#W[n] ≤ p ^ d`, where `p` is the
least prime factor of `n`, there is a number field `L ⊇ F` with
`#Sel_n(W/F) ≤ #W[n] ^ [G_F : G_L] · (n ^ (#S_L + r_L + 1) · #Cl(L)[n]) ^ d`. -/
theorem exists_card_pointSelmerN_le (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} [NeZero n]
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (WTorsion W n) ≤ n.minFac ^ d) :
    ∃ L : IntermediateField ℚ ℂ, ∃ _ : NumberField L, F ≤ L ∧
      Nat.card (pointSelmerN F W n) ≤
        Nat.card (WTorsion W n) ^ (GKrel F L).index *
          (n ^ ({v : FinPlace L | v.resPrime ∈ s}.ncard + Units.rank L + 1) *
            Nat.card (powMonoidHom n : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker) ^ d := by
  obtain ⟨L, _, h, ⟨ζ, hζ⟩, htriv⟩ := exists_le_trivializing F W n
  exact ⟨L, inferInstance, h, card_pointSelmerN_le_of_le_pow F W h hζ htriv hs hn hW hd⟩

end Curve

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
