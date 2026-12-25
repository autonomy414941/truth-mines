import TruthMines.MixedAbelianGroupDeterminants.LevelTwoCyclotomicTelescoping

/-!
# Prime-`3` All-`t` Level-2 Frobenius Linearization and `ℤ_{25} × ℤ_5` Two-Level Telescoping

Using the level-`s` mixed-quotient reduction and universal two-level Fourier telescoping formula
from `LevelTwoCyclotomicTelescoping.lean`, this module constructs and verifies in pure-kernel
Lean 4 (`0 sorry`, `0 native_decide`) two new determinant witness families advancing
Michael J. Mossinghoff and Christopher Pinner, *The integer group determinants for `ℤ_p^n`*
(`arXiv:2609.21224v1`, September 2026, Theorems 3.2(i) and 3.3, Equations (14) and (22)):

1. **Prime-`3` All-`t` (`t ≥ 3`) Level-2 Frobenius Group-Ring Linearization (`exists_mixed_zmod3_vec`)**:
   Because `ℤ[ζ_3]ˣ` has unit rank `0`, level-1 pullback `ℤ_{3^t} × ℤ_3 → ℤ_3 × ℤ_3` carries no
   non-torsion circular units. Ascending to the level-2 quotient `ℤ_{3^t} × ℤ_3 → ℤ_9 × ℤ_3`
   (`s = 2`) and applying `3^{t - 3}`-Frobenius linearization in `ℤ[ℤ_9]`
   (`TruthMines.Core.GroupTheory.addMonoidAlgebra_frobenius_pow_iter`) to the circular unit
   `G₉ = 1 + X^3 - X^4 + X^5 - X^6 + X^7 - X^8 ∈ ℤ[ℤ_9]` — which satisfies `π_{9 → 3}(G₉) = 1`
   identically and `∏_{u ∈ (ℤ/9ℤ)ˣ} σ_u(G₉) = 1` in `ℤ[ℤ_9]` — eliminates all level-1 obstruction
   terms and constructs `v_{t, k} : ZMod (3 ^ t) × ZMod 3 → ℤ` for all `t ≥ 3` and `k : ℤ` with
   `∑ v_{t, k} = 3^t * k` and `groupDet v_{t, k} = 3^{6 t - 1} * k`.
2. **Prime-`5` Two-Level Cyclotomic Telescoping on `ℤ_{25} × ℤ_5`
   (`exists_zmod25_prod_zmod5_telescoping_vec`)**:
   Coupling level-1 circular units on `ℤ_5` with the `9` real level-2 circular units
   `X^{-(a - 1)·13} (1 + X + ⋯ + X^{a - 1}) ∈ ℤ[ℤ_{25}]` (`a ∈ {2, 3, 4, 6, 7, 8, 9, 11, 12}`) and
   their closed-form cyclotomic inverses `X^{(a - 1)·13} (1 + X^a + ⋯ + X^{(a' - 1)a})`
   (`a · a' ≡ 1 (mod 25)`) inside `twoLevelNumerator 5` eliminates both the `5^4` vertical-line
   pullback penalty and the `+1` augmentation-matching penalty, constructing
   `v_k : ZMod 25 × ZMod 5 → ℤ` for all `k : ℤ` with `∑ v_k = 125 * k` and
   `groupDet v_k = 5^{16} * k`.
-/

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open scoped BigOperators
open Finset TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Shared Strata Factorization on `ZMod (p ^ 2) × ZMod p` -/

private theorem prod_zmod_sq_prod_zmod_strata {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (χ : ZMod (p ^ 2) × ZMod p → K) :
    (∏ g : ZMod (p ^ 2) × ZMod p, χ g) =
      χ (0, 0) *
        (∏ β ∈ Finset.univ.erase (0 : ZMod p), χ (0, β)) *
        (∏ b : ZMod p, ∏ c ∈ Finset.univ.erase (0 : ZMod p), χ (zmodLiftMulP p c, c * b)) *
        (∏ b : ZMod p,
          ∏ α ∈ Finset.univ.filter (fun α : ZMod (p ^ 2) => zmodModP p α ≠ 0),
            χ (α, zmodModP p α * b)) := by
  classical
  have hp : p.Prime := Fact.out
  let S_top : Finset (ZMod (p ^ 2)) :=
    Finset.univ.filter (fun α : ZMod (p ^ 2) => zmodModP p α ≠ 0)
  let S_mid : Finset (ZMod (p ^ 2)) :=
    (Finset.univ.erase (0 : ZMod p)).image (zmodLiftMulP p)
  have hlift_inj : Function.Injective (zmodLiftMulP p) := fun c₁ c₂ h => by
    have hv := congrArg ZMod.val h
    rw [zmodLiftMulP_val, zmodLiftMulP_val] at hv
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos hv)
  have hzero_iff : ∀ α : ZMod (p ^ 2),
      zmodModP p α = 0 ↔ ∃ c : ZMod p, zmodLiftMulP p c = α := by
    intro α
    constructor
    · intro h0
      let c : ZMod p := ((α.val / p : ℕ) : ZMod p)
      have hmod0 : α.val % p = 0 := by
        rw [zmodModP_eq_natCast_val] at h0
        have hv := congrArg ZMod.val h0
        rwa [ZMod.val_natCast, ZMod.val_zero] at hv
      have hq_lt : α.val / p < p := by
        rw [Nat.div_lt_iff_lt_mul hp.pos, ← sq]
        exact ZMod.val_lt α
      refine ⟨c, ?_⟩
      apply ZMod.val_injective (p ^ 2)
      rw [zmodLiftMulP_val]
      dsimp only [c]
      rw [ZMod.val_natCast_of_lt hq_lt]
      have hdiv := Nat.div_add_mod α.val p
      omega
    · rintro ⟨c, rfl⟩
      exact zmodModP_zmodLiftMulP p c
  have hdisj_0_mid : Disjoint ({(0 : ZMod (p ^ 2))} : Finset (ZMod (p ^ 2))) S_mid := by
    rw [Finset.disjoint_singleton_left]
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨c, hc, hc0⟩
    have h0 : zmodLiftMulP p 0 = 0 := by simp [zmodLiftMulP]
    exact (Finset.mem_erase.mp hc).1 (hlift_inj (hc0.trans h0.symm))
  have hdisj_low_top :
      Disjoint (({(0 : ZMod (p ^ 2))} : Finset (ZMod (p ^ 2))) ∪ S_mid) S_top := by
    rw [Finset.disjoint_left]
    intro α hlow htop
    have hne : zmodModP p α ≠ 0 := (Finset.mem_filter.mp htop).2
    rcases Finset.mem_union.mp hlow with h0 | hmid
    · rw [Finset.mem_singleton.mp h0, map_zero] at hne
      exact hne rfl
    · rcases Finset.mem_image.mp hmid with ⟨c, _, rfl⟩
      exact hne (zmodModP_zmodLiftMulP p c)
  have huniv : (Finset.univ : Finset (ZMod (p ^ 2))) =
      (({(0 : ZMod (p ^ 2))} : Finset (ZMod (p ^ 2))) ∪ S_mid) ∪ S_top := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff]
    by_cases hα : zmodModP p α = 0
    · left
      rcases (hzero_iff α).mp hα with ⟨c, rfl⟩
      by_cases hc0 : c = 0
      · subst hc0; left; simp [zmodLiftMulP]
      · right
        exact Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩, rfl⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
  rw [Fintype.prod_prod_type]
  conv_lhs =>
    rw [huniv, Finset.prod_union hdisj_low_top, Finset.prod_union hdisj_0_mid,
      Finset.prod_singleton]
  have h0_split : (∏ β : ZMod p, χ (0, β)) =
      χ (0, 0) * ∏ β ∈ Finset.univ.erase (0 : ZMod p), χ (0, β) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun β => χ (0, β)) (Finset.mem_univ 0)]
  have hmid_eq : (∏ α ∈ S_mid, ∏ β : ZMod p, χ (α, β)) =
      ∏ b : ZMod p, ∏ c ∈ Finset.univ.erase (0 : ZMod p), χ (zmodLiftMulP p c, c * b) := by
    dsimp only [S_mid]
    rw [Finset.prod_image (fun c₁ _ c₂ _ h => hlift_inj h)]
    have hbij_c : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
        (∏ β : ZMod p, χ (zmodLiftMulP p c, β)) =
          ∏ b : ZMod p, χ (zmodLiftMulP p c, c * b) := fun c hc => by
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      symm
      refine Finset.prod_bij (fun b _ => c * b) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro b₁ _ b₂ _ h; exact mul_left_cancel₀ hc0 h
      · intro β _
        exact ⟨c⁻¹ * β, Finset.mem_univ _, by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩
    rw [Finset.prod_congr rfl hbij_c, Finset.prod_comm]
  have htop_eq : (∏ α ∈ S_top, ∏ β : ZMod p, χ (α, β)) =
      ∏ b : ZMod p, ∏ α ∈ S_top, χ (α, zmodModP p α * b) := by
    have hbij_α : ∀ α ∈ S_top,
        (∏ β : ZMod p, χ (α, β)) =
          ∏ b : ZMod p, χ (α, zmodModP p α * b) := fun α hα => by
      have hα0 : zmodModP p α ≠ 0 := (Finset.mem_filter.mp hα).2
      symm
      refine Finset.prod_bij (fun b _ => zmodModP p α * b)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro b₁ _ b₂ _ h; exact mul_left_cancel₀ hα0 h
      · intro β _
        exact ⟨(zmodModP p α)⁻¹ * β, Finset.mem_univ _,
          by rw [← mul_assoc, mul_inv_cancel₀ hα0, one_mul]⟩
    rw [Finset.prod_congr rfl hbij_α, Finset.prod_comm]
  rw [h0_split, hmid_eq, htop_eq]

private theorem prod_one_sub_pow_top {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    {ω : K} (hω : IsPrimitiveRoot ω (p ^ 2)) :
    (∏ α ∈ Finset.univ.filter (fun α : ZMod (p ^ 2) => zmodModP p α ≠ 0), (1 - ω ^ α.val)) =
      (p : K) := by
  classical
  have hp : p.Prime := Fact.out
  let ζ : K := ω ^ p
  have hζ : IsPrimitiveRoot ζ p := hω.pow (pow_pos hp.pos 2) (sq p)
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply mul_left_cancel₀ hp_ne
  let S_top : Finset (ZMod (p ^ 2)) :=
    Finset.univ.filter (fun α : ZMod (p ^ 2) => zmodModP p α ≠ 0)
  let S_mid : Finset (ZMod (p ^ 2)) :=
    (Finset.univ.erase (0 : ZMod p)).image (zmodLiftMulP p)
  have hlift_inj : Function.Injective (zmodLiftMulP p) := fun c₁ c₂ h => by
    have hv := congrArg ZMod.val h
    rw [zmodLiftMulP_val, zmodLiftMulP_val] at hv
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos hv)
  have hprod_ζ : (∏ c ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ c.val)) = (p : K) :=
    prod_one_sub_pow_primitiveRoot hp hζ
  have hmid_prod : (∏ α ∈ S_mid, (1 - ω ^ α.val)) = (p : K) := by
    dsimp only [S_mid]
    rw [Finset.prod_image (fun c₁ _ c₂ _ h => hlift_inj h), ← hprod_ζ]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [zmodLiftMulP_val, pow_mul]
  have hdisj : Disjoint S_mid S_top := by
    rw [Finset.disjoint_left]
    intro α hm ht
    rcases Finset.mem_image.mp hm with ⟨c, _, rfl⟩
    exact (Finset.mem_filter.mp ht).2 (zmodModP_zmodLiftMulP p c)
  have hunion : S_mid ∪ S_top = Finset.univ.erase (0 : ZMod (p ^ 2)) := by
    ext α
    simp only [S_mid, S_top, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro (⟨c, hc0, rfl⟩ | hne)
      · intro h0
        have hz : zmodLiftMulP p 0 = 0 := by simp [zmodLiftMulP]
        exact hc0 (hlift_inj (h0.trans hz.symm))
      · intro h0; rw [h0, map_zero] at hne; exact hne rfl
    · intro hα0
      by_cases hmod : zmodModP p α = 0
      · left
        have hrem0 : α.val % p = 0 := by
          rw [zmodModP_eq_natCast_val] at hmod
          have hv := congrArg ZMod.val hmod
          rwa [ZMod.val_natCast, ZMod.val_zero] at hv
        have hq_lt : α.val / p < p := by
          rw [Nat.div_lt_iff_lt_mul hp.pos, ← sq]
          exact ZMod.val_lt α
        let c : ZMod p := ((α.val / p : ℕ) : ZMod p)
        have hlift_c : zmodLiftMulP p c = α := by
          apply ZMod.val_injective (p ^ 2)
          rw [zmodLiftMulP_val]
          dsimp only [c]
          rw [ZMod.val_natCast_of_lt hq_lt]
          have hdiv := Nat.div_add_mod α.val p
          omega
        refine ⟨c, ?_, hlift_c⟩
        intro hc0; rw [hc0] at hlift_c
        exact hα0 (hlift_c.symm.trans (by simp [zmodLiftMulP]))
      · exact Or.inr hmod
  have hprod_ω : (∏ α ∈ Finset.univ.erase (0 : ZMod (p ^ 2)), (1 - ω ^ α.val)) =
      ((p ^ 2 : ℕ) : K) := by
    rw [← prod_one_sub_pow_isPrimitiveRoot (pow_pos hp.pos 2) hω]
    refine Finset.prod_bij (fun (α : ZMod (p ^ 2)) _ => α.val) ?_ ?_ ?_ ?_
    · intro α hα
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (ZMod.val_lt α)⟩
      intro hv0; exact (Finset.mem_erase.mp hα).1 ((ZMod.val_eq_zero α).mp hv0)
    · intro α₁ _ α₂ _ h; exact ZMod.val_injective _ h
    · intro j hj
      have hj0 := (Finset.mem_erase.mp hj).1
      have hjlt := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      refine ⟨(j : ZMod (p ^ 2)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        ZMod.val_natCast_of_lt hjlt⟩
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_zero] at hv
      exact hj0 hv
    · intro _ _; rfl
  calc
    (p : K) * ∏ α ∈ S_top, (1 - ω ^ α.val)
      = (∏ α ∈ S_mid, (1 - ω ^ α.val)) * ∏ α ∈ S_top, (1 - ω ^ α.val) := by rw [hmid_prod]
    _ = ∏ α ∈ Finset.univ.erase (0 : ZMod (p ^ 2)), (1 - ω ^ α.val) := by
        rw [← Finset.prod_union hdisj, hunion]
    _ = ((p ^ 2 : ℕ) : K) := hprod_ω
    _ = (p : K) * (p : K) := by push_cast; ring

/-! ## Structural Eager List Evaluation Bridge for Fast Kernel Verification (`0 native_decide`) -/

private theorem zmod_sub_val_eq {N : ℕ} [NeZero N] (t z : ZMod N) :
    (t - z).val = (t.val + N - z.val) % N := by
  have ht := ZMod.val_lt t
  have hz := ZMod.val_lt z
  have hcast : (((t.val + N - z.val : ℕ) : ZMod N)) = t - z := by
    have hle : z.val ≤ t.val + N := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast]

private theorem foldr_add_acc_monoid {R : Type*} [AddCommMonoid R] (l : List ℕ)
    (f : ℕ → R) (init : R) :
    l.foldr (fun x acc => f x + acc) init =
      l.foldr (fun x acc => f x + acc) 0 + init := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    dsimp only [List.foldr]
    rw [ih, add_assoc]

private theorem foldr_range_eq_sum_zmod {R : Type*} [AddCommMonoid R]
    (N : ℕ) [NeZero N] (f : ℕ → R) :
    (List.range N).foldr (fun x acc => f x + acc) 0 =
      ∑ z : ZMod N, f z.val := by
  have hrange : ∀ m : ℕ, (List.range m).foldr (fun x acc => f x + acc) 0 =
      ∑ i ∈ Finset.range m, f i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldr_append, Finset.sum_range_succ]
      dsimp only [List.foldr]
      rw [add_zero, foldr_add_acc_monoid, ih]
  rw [hrange N]
  refine Finset.sum_bij (fun (i : ℕ) _ => (i : ZMod N)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ h₁ i₂ h₂ h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp h₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp h₂)] at hv
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro i hi
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]

private theorem list_map_range_getD {α : Type*} (N : ℕ) (f : ℕ → α) (d : α)
    {i : ℕ} (hi : i < N) :
    (List.map f (List.range N)).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem natCast_foldr_add {M : ℕ} (l : List ℕ) (g : ℕ → ℕ) :
    (((l.foldr (fun x acc => g x + acc) 0 : ℕ)) : ZMod M) =
      l.foldr (fun x acc => ((g x : ℕ) : ZMod M) + acc) 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih]

private def RepresentsInt {N : ℕ} [NeZero N] (a : CycGroupRing N) (xs : List ℤ) : Prop :=
  ∀ z : ZMod N, a.fn z = xs.getD z.val 0

private def eagerIntOf (N : ℕ) [NeZero N] (a : CycGroupRing N) : List ℤ :=
  List.map (fun i : ℕ => a.fn (Nat.cast i)) (List.range N)

private theorem representsInt_eagerIntOf (N : ℕ) [NeZero N] (a : CycGroupRing N) :
    RepresentsInt a (eagerIntOf N a) := by
  intro z
  unfold eagerIntOf
  rw [list_map_range_getD N (fun i : ℕ => a.fn (Nat.cast i)) 0 (ZMod.val_lt z),
    ZMod.natCast_zmod_val]

private def eagerIntMul (N : ℕ) (xs ys : List ℤ) : List ℤ :=
  (List.range N).map (fun t =>
    (List.range N).foldr
      (fun x acc => xs.getD x 0 * ys.getD ((t + N - x) % N) 0 + acc)
      0)

private theorem representsInt_mul {N : ℕ} [NeZero N] {a b : CycGroupRing N} {xs ys : List ℤ}
    (ha : RepresentsInt a xs) (hb : RepresentsInt b ys) :
    RepresentsInt (a * b) (eagerIntMul N xs ys) := by
  intro t
  unfold eagerIntMul
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (ZMod.val_lt t)]
  dsimp only [Option.map_some, Option.getD_some]
  rw [foldr_range_eq_sum_zmod N
    (fun x => xs.getD x 0 * ys.getD ((t.val + N - x) % N) 0), CycGroupRing.mul_fn]
  unfold cycMul
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ha z, hb (t - z), zmod_sub_val_eq]

private theorem ext_of_representsInt {N : ℕ} [NeZero N] {a b : CycGroupRing N} {xs ys : List ℤ}
    (ha : RepresentsInt a xs) (hb : RepresentsInt b ys) (heq : xs = ys) : a = b := by
  ext z
  rw [ha z, hb z, heq]

/-- Pure-`Nat` mod-`M` representation of `a : CycGroupRing N` so kernel `decide` uses only
structural recursion and GMP `Nat` primitives (zero `WellFounded.fix`, zero `ZMod` closures). -/
private def RepresentsNatMod (N M : ℕ) [NeZero N] (a : CycGroupRing N) (xs : List ℕ) : Prop :=
  ∀ z : ZMod N, (a.fn z : ZMod M) = ((xs.getD z.val 0 : ℕ) : ZMod M)

private def eagerNatOne (N : ℕ) : List ℕ :=
  (List.range N).map (fun i => if i == 0 then 1 else 0)

private theorem representsNatMod_one (N M : ℕ) [NeZero N] :
    RepresentsNatMod N M (1 : CycGroupRing N) (eagerNatOne N) := by
  intro z
  unfold eagerNatOne
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (ZMod.val_lt z)]
  dsimp only [Option.map_some, Option.getD_some, CycGroupRing.one_fn, cycOne]
  by_cases hz : z = 0
  · subst hz; simp
  · have hzv : (z.val == 0) = false := beq_false_of_ne fun h0 => hz ((ZMod.val_eq_zero z).mp h0)
    simp [hz, hzv]

private def eagerNatOfInt (N M : ℕ) [NeZero N] (a : CycGroupRing N) : List ℕ :=
  List.map (fun i : ℕ => ((a.fn (Nat.cast i)).emod (M : ℤ)).toNat) (List.range N)

private theorem representsNatMod_ofInt (N M : ℕ) [NeZero N] (hM : 0 < M) (a : CycGroupRing N) :
    RepresentsNatMod N M a (eagerNatOfInt N M a) := by
  intro z
  unfold eagerNatOfInt
  rw [list_map_range_getD N
    (fun i : ℕ => ((a.fn (Nat.cast i)).emod (M : ℤ)).toNat) 0 (ZMod.val_lt z),
    ZMod.natCast_zmod_val]
  have hnn : 0 ≤ (a.fn z).emod (M : ℤ) := Int.emod_nonneg (a.fn z) (by omega)
  have htoNat : ((((a.fn z).emod (M : ℤ)).toNat : ℕ) : ZMod M) =
      (((a.fn z).emod (M : ℤ) : ℤ) : ZMod M) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [htoNat]
  have hdiv := Int.mul_ediv_add_emod (a.fn z) (M : ℤ)
  conv_lhs => rw [← hdiv]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
  rfl

private def eagerNatMul (N M : ℕ) (xs ys : List ℕ) : List ℕ :=
  (List.range N).map (fun t =>
    ((List.range N).foldr
      (fun x acc => xs.getD x 0 * ys.getD ((t + N - x) % N) 0 + acc)
      0) % M)

private theorem representsNatMod_mul {N M : ℕ} [NeZero N] {a b : CycGroupRing N} {xs ys : List ℕ}
    (ha : RepresentsNatMod N M a xs) (hb : RepresentsNatMod N M b ys) :
    RepresentsNatMod N M (a * b) (eagerNatMul N M xs ys) := by
  intro t
  unfold eagerNatMul
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (ZMod.val_lt t)]
  dsimp only [Option.map_some, Option.getD_some]
  rw [ZMod.natCast_mod, natCast_foldr_add,
    foldr_range_eq_sum_zmod N
      (fun x => (((xs.getD x 0 * ys.getD ((t.val + N - x) % N) 0 : ℕ)) : ZMod M)),
    CycGroupRing.mul_fn]
  unfold cycMul
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Int.cast_mul, ha z, hb (t - z), zmod_sub_val_eq, Nat.cast_mul]

private def eagerNatPowFuel : ℕ → ℕ → ℕ → List ℕ → ℕ → List ℕ
  | 0, N, _, _, _ => eagerNatOne N
  | fuel + 1, N, M, xs, n =>
    if n = 0 then
      eagerNatOne N
    else
      let half := eagerNatPowFuel fuel N M xs (n / 2)
      let sq := eagerNatMul N M half half
      if n % 2 = 0 then sq else eagerNatMul N M sq xs

private theorem representsNatMod_powFuel {N M : ℕ} [NeZero N] {a : CycGroupRing N} {xs : List ℕ}
    (ha : RepresentsNatMod N M a xs) :
    ∀ (fuel n : ℕ), n ≤ fuel → RepresentsNatMod N M (a ^ n) (eagerNatPowFuel fuel N M xs n)
  | 0, n, hn => by
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    simpa [eagerNatPowFuel] using representsNatMod_one N M
  | fuel + 1, n, hn => by
    unfold eagerNatPowFuel
    by_cases h0 : n = 0
    · subst h0
      simpa using representsNatMod_one N M
    · simp only [h0, ↓reduceIte]
      have hhalf_le : n / 2 ≤ fuel := by omega
      have hhalf := representsNatMod_powFuel ha fuel (n / 2) hhalf_le
      have hsq := representsNatMod_mul hhalf hhalf
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hn_eq : n = n / 2 + n / 2 := by omega
        conv_lhs => rw [hn_eq, pow_add]
        exact hsq
      · simp only [heven, ↓reduceIte]
        have hn_eq : n = (n / 2 + n / 2) + 1 := by omega
        conv_lhs => rw [hn_eq, pow_add, pow_add, pow_one]
        exact representsNatMod_mul hsq ha

/-! ## Part 1: Prime-`3` All-`t` (`t ≥ 3`) Level-2 Frobenius Linearization on `ℤ_{3^t} × ℤ_3` -/

private def oneSubXCyc (N : ℕ) [NeZero N] : CycGroupRing N :=
  ⟨fun z => (if z = 0 then 1 else 0) - (if z = 1 then 1 else 0)⟩

private theorem evalRingHom_oneSubXCyc {N : ℕ} [NeZero N] (hN : 1 < N) {R : Type*} [CommRing R]
    (ξ : R) (hξ : ξ ^ N = 1) :
    CycGroupRing.evalRingHom ξ hξ (oneSubXCyc N) = 1 - ξ := by
  have hval1 : (1 : ZMod N).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN]
  dsimp only [CycGroupRing.evalRingHom, oneSubXCyc, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  simp_rw [Int.cast_sub, sub_mul]
  rw [Finset.sum_sub_distrib]
  have h0 : (∑ z : ZMod N, ((if z = 0 then (1 : ℤ) else 0 : ℤ) : R) * ξ ^ z.val) = 1 := by
    rw [Finset.sum_eq_single (0 : ZMod N)]
    · simp
    · intro z _ hz; simp [hz]
    · intro hm; exact False.elim (hm (Finset.mem_univ 0))
  have h1 : (∑ z : ZMod N, ((if z = 1 then (1 : ℤ) else 0 : ℤ) : R) * ξ ^ z.val) = ξ := by
    rw [Finset.sum_eq_single (1 : ZMod N)]
    · simp [hval1]
    · intro z _ hz; simp [hz]
    · intro hm; exact False.elim (hm (Finset.mem_univ 1))
  rw [h0, h1]

/-- Base level-2 circular unit `G₉ = [1, 0, 0, 1, -1, 1, -1, 1, -1] ∈ ℤ[ℤ_9]`. -/
private def baseUnit9 : CycGroupRing 9 :=
  ⟨fun z =>
    if z = 0 then 1
    else if z = 3 then 1
    else if z = 4 then -1
    else if z = 5 then 1
    else if z = 6 then -1
    else if z = 7 then 1
    else if z = 8 then -1
    else 0⟩

/-- Exact Witt derivative `d₀ = (G₉^3 - 1) / 3 = [-12, 11, -9, 6, -2, -2, 6, -9, 11] ∈ ℤ[ℤ_9]`. -/
private def baseDeriv9 : CycGroupRing 9 :=
  ⟨fun z =>
    if z = 0 then -12
    else if z = 1 then 11
    else if z = 2 then -9
    else if z = 3 then 6
    else if z = 4 then -2
    else if z = 5 then -2
    else if z = 6 then 6
    else if z = 7 then -9
    else 11⟩

private theorem projLevel2RingHom_baseUnit9 :
    projLevel2RingHom 3 baseUnit9 = (1 : CycGroupRing 3) := by
  refine ext_of_representsInt
    (representsInt_eagerIntOf 3 (projLevel2RingHom 3 baseUnit9))
    (representsInt_eagerIntOf 3 (1 : CycGroupRing 3)) ?_
  decide

private theorem baseUnit9_cubed_eq :
    baseUnit9 ^ 3 = 1 + ((3 : ℤ) : CycGroupRing 9) * baseDeriv9 := by
  have hlhs : RepresentsInt (baseUnit9 ^ 3)
      (eagerIntMul 9 (eagerIntMul 9 (eagerIntOf 9 baseUnit9) (eagerIntOf 9 baseUnit9))
        (eagerIntOf 9 baseUnit9)) := by
    rw [show baseUnit9 ^ 3 = baseUnit9 * baseUnit9 * baseUnit9 by ring]
    exact representsInt_mul
      (representsInt_mul (representsInt_eagerIntOf 9 baseUnit9)
        (representsInt_eagerIntOf 9 baseUnit9))
      (representsInt_eagerIntOf 9 baseUnit9)
  refine ext_of_representsInt hlhs
    (representsInt_eagerIntOf 9 (1 + ((3 : ℤ) : CycGroupRing 9) * baseDeriv9)) ?_
  decide

private theorem prod_galoisConj_baseUnit9_eq_one :
    CycGroupRing.galoisConj 9 1 baseUnit9 *
      CycGroupRing.galoisConj 9 2 baseUnit9 *
      CycGroupRing.galoisConj 9 4 baseUnit9 *
      CycGroupRing.galoisConj 9 5 baseUnit9 *
      CycGroupRing.galoisConj 9 7 baseUnit9 *
      CycGroupRing.galoisConj 9 8 baseUnit9 = (1 : CycGroupRing 9) := by
  let c1 := eagerIntOf 9 (CycGroupRing.galoisConj 9 1 baseUnit9)
  let c2 := eagerIntOf 9 (CycGroupRing.galoisConj 9 2 baseUnit9)
  let c4 := eagerIntOf 9 (CycGroupRing.galoisConj 9 4 baseUnit9)
  let c5 := eagerIntOf 9 (CycGroupRing.galoisConj 9 5 baseUnit9)
  let c7 := eagerIntOf 9 (CycGroupRing.galoisConj 9 7 baseUnit9)
  let c8 := eagerIntOf 9 (CycGroupRing.galoisConj 9 8 baseUnit9)
  have hlhs : RepresentsInt
      (CycGroupRing.galoisConj 9 1 baseUnit9 *
        CycGroupRing.galoisConj 9 2 baseUnit9 *
        CycGroupRing.galoisConj 9 4 baseUnit9 *
        CycGroupRing.galoisConj 9 5 baseUnit9 *
        CycGroupRing.galoisConj 9 7 baseUnit9 *
        CycGroupRing.galoisConj 9 8 baseUnit9)
      (eagerIntMul 9 (eagerIntMul 9 (eagerIntMul 9 (eagerIntMul 9 (eagerIntMul 9 c1 c2) c4) c5) c7) c8) :=
    representsInt_mul
      (representsInt_mul
        (representsInt_mul
          (representsInt_mul
            (representsInt_mul
              (representsInt_eagerIntOf 9 _)
              (representsInt_eagerIntOf 9 _))
            (representsInt_eagerIntOf 9 _))
          (representsInt_eagerIntOf 9 _))
        (representsInt_eagerIntOf 9 _))
      (representsInt_eagerIntOf 9 _)
  refine ext_of_representsInt hlhs (representsInt_eagerIntOf 9 (1 : CycGroupRing 9)) ?_
  decide

private theorem prod_evalRingHom_baseUnit9_eq_one {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω 9) :
    (∏ α ∈ Finset.univ.filter (fun α : ZMod 9 => zmodModP 3 α ≠ 0),
      CycGroupRing.evalRingHom (ω ^ α.val)
        (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
        baseUnit9) = 1 := by
  have hS : (Finset.univ.filter (fun α : ZMod 9 => zmodModP 3 α ≠ 0)) =
      ({1, 2, 4, 5, 7, 8} : Finset (ZMod 9)) := by decide
  rw [hS]
  have hev := congrArg (CycGroupRing.evalRingHom ω hω.pow_eq_one) prod_galoisConj_baseUnit9_eq_one
  simp only [map_mul, map_one, CycGroupRing.evalRingHom_galoisConj] at hev
  have hlist :
      (∏ α ∈ ({1, 2, 4, 5, 7, 8} : Finset (ZMod 9)),
        CycGroupRing.evalRingHom (ω ^ α.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
          baseUnit9) =
        CycGroupRing.evalRingHom (ω ^ (1 : ZMod 9).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) baseUnit9 *
        CycGroupRing.evalRingHom (ω ^ (2 : ZMod 9).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) baseUnit9 *
        CycGroupRing.evalRingHom (ω ^ (4 : ZMod 9).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) baseUnit9 *
        CycGroupRing.evalRingHom (ω ^ (5 : ZMod 9).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) baseUnit9 *
        CycGroupRing.evalRingHom (ω ^ (7 : ZMod 9).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) baseUnit9 *
        CycGroupRing.evalRingHom (ω ^ (8 : ZMod 9).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) baseUnit9 := by
    simp only [Finset.mem_insert, Finset.mem_singleton,
      show (1 : ZMod 9) ≠ 2 ∧ (1 : ZMod 9) ≠ 4 ∧ (1 : ZMod 9) ≠ 5 ∧
        (1 : ZMod 9) ≠ 7 ∧ (1 : ZMod 9) ≠ 8 by decide,
      show (2 : ZMod 9) ≠ 4 ∧ (2 : ZMod 9) ≠ 5 ∧ (2 : ZMod 9) ≠ 7 ∧ (2 : ZMod 9) ≠ 8 by decide,
      show (4 : ZMod 9) ≠ 5 ∧ (4 : ZMod 9) ≠ 7 ∧ (4 : ZMod 9) ≠ 8 by decide,
      show (5 : ZMod 9) ≠ 7 ∧ (5 : ZMod 9) ≠ 8 by decide,
      show (7 : ZMod 9) ≠ 8 by decide,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    ring
  rw [hlist, hev]

private noncomputable def cycGroupRingEquivAddMonoidAlgebra (N : ℕ) [NeZero N] :
    CycGroupRing N ≃+* AddMonoidAlgebra ℤ (ZMod N) :=
  have hcoeff : ∀ (f : ZMod N → ℤ) (z : ZMod N),
      (∑ y : ZMod N, AddMonoidAlgebra.single y (f y)).coeff z = f z := fun f z => by
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  { toFun := fun a => ∑ z : ZMod N, AddMonoidAlgebra.single z (a.fn z)
    invFun := fun x => ⟨x.coeff⟩
    left_inv := fun a => by ext z; exact hcoeff a.fn z
    right_inv := fun x => by ext z; exact hcoeff x.coeff z
    map_mul' := fun a b => by
      ext z
      change (∑ y : ZMod N, AddMonoidAlgebra.single y ((a * b).fn y)).coeff z =
        ((∑ y : ZMod N, AddMonoidAlgebra.single y (a.fn y)) *
         (∑ y : ZMod N, AddMonoidAlgebra.single y (b.fn y))).coeff z
      rw [hcoeff (a * b).fn z, TruthMines.Core.GroupTheory.addMonoidAlgebra_coeff_mul_fintype]
      simp_rw [hcoeff]
      rfl
    map_add' := fun a b => by
      simp [CycGroupRing.add_fn, AddMonoidAlgebra.single_add, Finset.sum_add_distrib] }

private theorem frobenius_pow_iter_zmod9 (d₀ : CycGroupRing 9) (r : ℕ) :
    ∃ dr : CycGroupRing 9,
      (1 + ((3 : ℤ) : CycGroupRing 9) * d₀) ^ (3 ^ r) =
        1 + (((3 : ℤ) ^ (r + 1) : ℤ) : CycGroupRing 9) * dr ∧
      ∀ z : ZMod 9, (dr.fn z : ZMod 3) = (d₀.fn z : ZMod 3) := by
  let e := cycGroupRingEquivAddMonoidAlgebra 9
  obtain ⟨drA, hpowA, hmodA⟩ :=
    TruthMines.Core.GroupTheory.addMonoidAlgebra_frobenius_pow_iter Nat.prime_three le_rfl r (e d₀)
  refine ⟨e.symm drA, ?_, fun z => ?_⟩
  · apply e.injective
    have he3 : e ((3 : ℤ) : CycGroupRing 9) = ((3 : ℕ) : AddMonoidAlgebra ℤ (ZMod 9)) := by
      rw [map_intCast]; norm_num
    have he3r : e (((3 : ℤ) ^ (r + 1) : ℤ) : CycGroupRing 9) =
        ((3 : ℕ) : AddMonoidAlgebra ℤ (ZMod 9)) ^ (r + 1) := by
      rw [map_intCast, Int.cast_pow]; norm_num
    simpa only [map_pow, map_add, map_mul, map_one, e.apply_symm_apply, he3, he3r] using hpowA
  · have hsymm : (e.symm drA).fn z = drA.coeff z := rfl
    have hdz : (e d₀).coeff z = d₀.fn z := by
      change (e.symm (e d₀)).fn z = d₀.fn z
      rw [e.symm_apply_apply]
    rw [hsymm, ← hdz]
    exact hmodA z

private theorem linearize_small_pow_zmod9 (d : CycGroupRing 9) :
    ∀ e : ℕ, ∃ de : CycGroupRing 9,
      (1 + ((3 : ℤ) : CycGroupRing 9) * d) ^ e =
        1 + ((3 : ℤ) : CycGroupRing 9) * de ∧
      ∀ z : ZMod 9, (de.fn z : ZMod 3) = (e : ZMod 3) * (d.fn z : ZMod 3)
  | 0 => ⟨0, by simp, fun _ => by simp⟩
  | e + 1 => by
    obtain ⟨de, hde_eq, hde_mod⟩ := linearize_small_pow_zmod9 d e
    let de' : CycGroupRing 9 := de + d + ((3 : ℤ) : CycGroupRing 9) * (de * d)
    refine ⟨de', ?_, fun z => ?_⟩
    · rw [pow_succ, hde_eq]; dsimp only [de']; ring
    · dsimp only [de']
      rw [CycGroupRing.add_fn, CycGroupRing.add_fn, CycGroupRing.intCast_mul_fn]
      simp only [Int.cast_add, Int.cast_mul, show ((3 : ℤ) : ZMod 3) = 0 by decide,
        zero_mul, add_zero, hde_mod z, Nat.cast_succ]
      ring

private def uDiv3Profile (rk y : ZMod 3) : ℤ :=
  (if y = rk + 2 then 1 else 0) - (if y = rk + 1 then 1 else 0)

private theorem sum_uDiv3Profile (r : ZMod 3) :
    ∑ y : ZMod 3, uDiv3Profile r y = 0 := by
  fin_cases r <;> decide

private def mod3CheckNat : Bool :=
  let q0 := eagerNatMul 9 3 (eagerNatOfInt 9 3 (oneSubXCyc 9)) (eagerNatOfInt 9 3 baseDeriv9)
  (List.range 3).all fun r =>
    (List.range 9).all fun x =>
      (List.range 3).all fun y =>
        let u : ℕ :=
          if y == (r + 2) % 3 then 1
          else if y == (r + 1) % 3 then 2
          else 0
        let s : ℕ :=
          (List.range 3).foldr
            (fun b acc => b * q0.getD ((x + 3 * ((b * y) % 3)) % 9) 0 + acc)
            0
        (u + 3 - r + s) % 3 == 0

private theorem mod3CheckNat_eq_true : mod3CheckNat = true := by
  decide

private theorem uDiv3Profile_mod3_eq (r y : ZMod 3) :
    (uDiv3Profile r y : ZMod 3) =
      (((if y.val == (r.val + 2) % 3 then 1
        else if y.val == (r.val + 1) % 3 then 2
        else 0 : ℕ)) : ZMod 3) := by
  fin_cases r <;> fin_cases y <;> decide

private theorem zmod3_erase_zero_prod_rk {K : Type*} [CommRing K] (ζ : K)
    (hζ_mod : ∀ n : ℕ, ζ ^ (n % 3) = ζ ^ n) (rk : ZMod 3) :
    (∏ β ∈ Finset.univ.erase (0 : ZMod 3), ζ ^ (β * rk).val) = 1 := by
  have hset3 : Finset.univ.erase (0 : ZMod 3) = ({1, 2} : Finset (ZMod 3)) := by decide
  have hmem12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) + 2 = 0 := by decide
  rw [hset3, Finset.prod_insert hmem12, Finset.prod_singleton, ← pow_add, ← hζ_mod,
    ← ZMod.val_add, ← add_mul, h12, zero_mul, ZMod.val_zero, pow_zero]

/-- **Prime-`3` All-`t` (`t ≥ 3`) Level-2 Frobenius Linearization Witness Theorem**:
For every `t ≥ 3` and every `k : ℤ`, there exists `v : ZMod (3 ^ t) × ZMod 3 → ℤ` satisfying
`∑ u, v u = 3^t * k` and `groupDet v = 3^{6 t - 1} * k`. -/
theorem exists_mixed_zmod3_vec {t : ℕ} (ht : 3 ≤ t) (k : ℤ) :
    ∃ v : ZMod (3 ^ t) × ZMod 3 → ℤ,
      (∑ u : ZMod (3 ^ t) × ZMod 3, v u = (3 : ℤ) ^ t * k) ∧
      groupDet v = (3 : ℤ) ^ (6 * t - 1) * k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hexp_t2 : (t - 3) + 1 = t - 2 := by omega
  have hchoose_b : ∀ b : ZMod 3, ∃ db : CycGroupRing (3 ^ 2),
      baseUnit9 ^ (3 * b.val * 3 ^ (t - 3)) =
        1 + (((3 : ℤ) ^ (t - 2) : ℤ) : CycGroupRing (3 ^ 2)) * db ∧
      (∀ z : ZMod (3 ^ 2), (db.fn z : ZMod 3) = b * (baseDeriv9.fn z : ZMod 3)) ∧
      projLevel2RingHom 3 db = 0 := by
    intro b
    obtain ⟨db0, hdb0_eq, hdb0_mod⟩ := linearize_small_pow_zmod9 baseDeriv9 b.val
    obtain ⟨db, hdb_eq, hdb_mod⟩ := frobenius_pow_iter_zmod9 db0 (t - 3)
    rw [hexp_t2] at hdb_eq
    have hw_eq : baseUnit9 ^ (3 * b.val * 3 ^ (t - 3)) =
        1 + (((3 : ℤ) ^ (t - 2) : ℤ) : CycGroupRing 9) * db := by
      rw [pow_mul, pow_mul, baseUnit9_cubed_eq, hdb0_eq, hdb_eq]
    refine ⟨db, hw_eq, fun z => ?_, ?_⟩
    · rw [hdb_mod z, hdb0_mod z, ZMod.natCast_zmod_val]
    · have hproj := congrArg (projLevel2RingHom 3) hw_eq
      rw [map_pow, projLevel2RingHom_baseUnit9, one_pow, map_add, map_one, map_mul,
        map_intCast] at hproj
      ext a
      have ha := congrArg (fun x : CycGroupRing 3 => x.fn a) hproj
      simp only [CycGroupRing.add_fn, CycGroupRing.intCast_mul_fn] at ha
      have hmul0 : ((3 : ℤ) ^ (t - 2)) * (projLevel2RingHom 3 db).fn a = 0 := by linarith
      have hpow_ne : ((3 : ℤ) ^ (t - 2)) ≠ 0 := pow_ne_zero _ (by decide)
      exact (mul_eq_zero.mp hmul0).resolve_left hpow_ne
  choose db hdb_pow hdb_mod hdb_proj using hchoose_b
  let Q₂ : ZMod 3 → CycGroupRing (3 ^ 2) := fun b => oneSubXCyc 9 * db b
  have hQ₂_proj : ∀ b : ZMod 3, projLevel2RingHom 3 (Q₂ b) = 0 := fun b => by
    dsimp only [Q₂]
    rw [map_mul, hdb_proj b, mul_zero]
  let rk : ZMod 3 := -(k : ZMod 3)
  let U : ZMod 3 → ℤ := fun y => 3 * (uDiv3Profile rk y + k)
  let Q₁ : ZMod 3 → CycGroupRing 3 := fun _ => 0
  have hQ₁_zero : ∀ b : ZMod 3, ∑ z : ZMod 3, (Q₁ b).fn z = 0 := fun _ => by simp [Q₁]
  have hdvd9 : ∀ g : ZMod (3 ^ 2) × ZMod 3, 9 ∣ twoLevelNumerator 3 U Q₁ Q₂ g := by
    rintro ⟨x, y⟩
    let inner : ℤ :=
      uDiv3Profile rk y + k + ∑ b : ZMod 3, (Q₂ b).fn (x + zmodLiftMulP 3 (b * y))
    have hnum_eq : twoLevelNumerator 3 U Q₁ Q₂ (x, y) = 3 * inner := by
      unfold twoLevelNumerator
      dsimp only [U, Q₁, CycGroupRing.zero_fn, inner]
      simp_rw [hQ₂_proj, CycGroupRing.zero_fn, sub_zero, Finset.sum_const_zero, add_zero,
        ← Finset.mul_sum]
      ring
    have hmod3_zero : (inner : ZMod 3) = 0 := by
      let q0 := eagerNatMul 9 3 (eagerNatOfInt 9 3 (oneSubXCyc 9)) (eagerNatOfInt 9 3 baseDeriv9)
      have hq0_rep : RepresentsNatMod 9 3 (oneSubXCyc 9 * baseDeriv9) q0 :=
        representsNatMod_mul (representsNatMod_ofInt 9 3 (by decide) (oneSubXCyc 9))
          (representsNatMod_ofInt 9 3 (by decide) baseDeriv9)
      have hQb_mod : ∀ (b : ZMod 3) (z : ZMod 9),
          ((Q₂ b).fn z : ZMod 3) = b * ((oneSubXCyc 9 * baseDeriv9).fn z : ZMod 3) := by
        intro b z
        dsimp only [Q₂]
        simp only [CycGroupRing.mul_fn, cycMul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hdb_mod b (z - w)]
        ring
      have hall := mod3CheckNat_eq_true
      unfold mod3CheckNat at hall
      rw [List.all_eq_true] at hall
      have hr := hall rk.val (List.mem_range.mpr (ZMod.val_lt rk))
      rw [List.all_eq_true] at hr
      have hx := hr x.val (List.mem_range.mpr (ZMod.val_lt x))
      rw [List.all_eq_true] at hx
      have hy : ((
          (if y.val == (rk.val + 2) % 3 then 1
           else if y.val == (rk.val + 1) % 3 then 2
           else 0) + 3 - rk.val +
          (List.range 3).foldr
            (fun b acc => b * q0.getD ((x.val + 3 * ((b * y.val) % 3)) % 9) 0 + acc) 0) % 3 == 0) =
          true := hx y.val (List.mem_range.mpr (ZMod.val_lt y))
      have hmod0 : (((
          (if y.val == (rk.val + 2) % 3 then 1
           else if y.val == (rk.val + 1) % 3 then 2
           else 0) + 3 - rk.val +
          (List.range 3).foldr
            (fun b acc => b * q0.getD ((x.val + 3 * ((b * y.val) % 3)) % 9) 0 + acc) 0 : ℕ)) :
          ZMod 3) = 0 := by
        rw [← ZMod.natCast_mod, eq_of_beq hy, Nat.cast_zero]
      dsimp only [inner]
      rw [Int.cast_add, Int.cast_add, Int.cast_sum]
      have hk_rk : (k : ZMod 3) = (((3 - rk.val : ℕ)) : ZMod 3) := by
        rw [Nat.cast_sub (le_of_lt (ZMod.val_lt rk)), ZMod.natCast_self, zero_sub,
          ZMod.natCast_zmod_val]
        dsimp only [rk]
        ring
      rw [uDiv3Profile_mod3_eq rk y, hk_rk]
      have hsum_eq : (∑ b : ZMod 3, ((Q₂ b).fn (x + zmodLiftMulP 3 (b * y)) : ZMod 3)) =
          ((((List.range 3).foldr
            (fun b acc => b * q0.getD ((x.val + 3 * ((b * y.val) % 3)) % 9) 0 + acc) 0 : ℕ)) :
            ZMod 3) := by
        rw [natCast_foldr_add, foldr_range_eq_sum_zmod 3]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hidx : (x + zmodLiftMulP 3 (b * y)).val = (x.val + 3 * ((b.val * y.val) % 3)) % 9 := by
          rw [ZMod.val_add, zmodLiftMulP_val, ZMod.val_mul]; rfl
        rw [hQb_mod b, hq0_rep (x + zmodLiftMulP 3 (b * y)), hidx, Nat.cast_mul,
          ZMod.natCast_zmod_val]
      rw [hsum_eq]
      have hsub_le : rk.val ≤
          (if y.val == (rk.val + 2) % 3 then 1
           else if y.val == (rk.val + 1) % 3 then 2
           else 0) + 3 := by
        have := ZMod.val_lt rk; omega
      have hadd_sub :
          (if y.val == (rk.val + 2) % 3 then 1
           else if y.val == (rk.val + 1) % 3 then 2
           else 0) + 3 - rk.val =
          (if y.val == (rk.val + 2) % 3 then 1
           else if y.val == (rk.val + 1) % 3 then 2
           else 0) + (3 - rk.val) := by
        have := ZMod.val_lt rk; omega
      rw [hadd_sub, Nat.cast_add, Nat.cast_add] at hmod0
      exact hmod0
    have hdvd3 : ((3 : ℕ) : ℤ) ∣ inner := (ZMod.intCast_zmod_eq_zero_iff_dvd inner 3).mp hmod3_zero
    rcases hdvd3 with ⟨m, hm⟩
    exact ⟨m, by rw [hnum_eq, hm]; ring⟩
  let F : ZMod (3 ^ 2) × ZMod 3 → ℤ := fun g => twoLevelNumerator 3 U Q₁ Q₂ g / 9
  have hF_mul : ∀ g : ZMod (3 ^ 2) × ZMod 3, 9 * F g = twoLevelNumerator 3 U Q₁ Q₂ g :=
    fun g => Int.mul_ediv_cancel' (hdvd9 g)
  have hsum_U : ∑ y : ZMod 3, U y = 9 * k := by
    dsimp only [U]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_uDiv3Profile rk, zero_add,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hsum_F : ∑ g : ZMod (3 ^ 2) × ZMod 3, F g = 9 * k := by
    apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
    rw [Finset.mul_sum]
    simp_rw [hF_mul]
    rw [sum_twoLevelNumerator 3 U Q₁ hQ₁_zero Q₂, hsum_U]
    ring
  refine ⟨mixedLevelPullbackVec 3 t 2 F, ?_, ?_⟩
  · rw [sum_mixedLevelPullbackVec (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) (by omega : 2 ≤ t) F,
      hsum_F]
    simp only [Nat.cast_ofNat]
    conv_rhs => rw [show t = (t - 2) + 2 by omega, pow_add]
    ring
  · rw [groupDet_mixedLevelPullbackVec_eq Nat.prime_three (by decide : 1 ≤ 2) (by omega : 2 ≤ t) F]
    have hcomp_det : groupDet (mixedLevelCompanionVec 3 t 2 F) = (3 : ℤ) ^ (3 * t + 5) * k := by
      have hover_field : ∀ {K : Type} [Field K] [CharZero K] {ω : K},
          IsPrimitiveRoot ω (3 ^ 2) →
          ((groupDet (mixedLevelCompanionVec 3 t 2 F) : ℤ) : K) =
            (((3 : ℤ) ^ (3 * t + 5) * k : ℤ) : K) := by
        intro K _ _ ω hω
        let ζ : K := ω ^ 3
        have hω9 : ∀ α : ZMod (3 ^ 2), (ω ^ α.val) ^ 9 = 1 := fun α => by
          rw [← pow_mul, mul_comm, pow_mul]
          change (ω ^ (3 ^ 2)) ^ α.val = 1
          rw [hω.pow_eq_one, one_pow]
        have hζ : IsPrimitiveRoot ζ 3 := hω.pow (by decide) (by decide)
        have hζ_mod : ∀ n : ℕ, ζ ^ (n % 3) = ζ ^ n := fun n => by
          conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        let χ_c : ZMod (3 ^ 2) × ZMod 3 → K := fun χ =>
          ∑ g : ZMod (3 ^ 2) × ZMod 3,
            (mixedLevelCompanionVec 3 t 2 F g : K) * ω ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val
        obtain ⟨hF_top, hF_mid, hF_vert⟩ :=
          fourier_twoLevelNumerator (p := 3) hω U Q₁ hQ₁_zero Q₂
        have hχ_split : ∀ (α : ZMod (3 ^ 2)) (β : ZMod 3),
            (9 : K) * χ_c (α, β) =
              (9 : K) * (1 - ω ^ α.val) +
                (3 : K) ^ (t - 2) *
                  (∑ g : ZMod (3 ^ 2) × ZMod 3,
                    (twoLevelNumerator 3 U Q₁ Q₂ g : K) * ω ^ (α * g.1).val *
                      (ω ^ 3) ^ (β * g.2).val) := by
          intro α β
          dsimp only [χ_c, mixedLevelCompanionVec, ζ]
          simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hd0 : (∑ g : ZMod (3 ^ 2) × ZMod 3,
              ((if g.1 = 0 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
                ω ^ (α * g.1).val * (ω ^ 3) ^ (β * g.2).val) = 1 := by
            rw [Finset.sum_eq_single ((0, 0) : ZMod (3 ^ 2) × ZMod 3)]
            · simp
            · rintro ⟨x, y⟩ _ hne
              have hnot : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
              simp [hnot]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          have hd1 : (∑ g : ZMod (3 ^ 2) × ZMod 3,
              ((if g.1 = 1 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
                ω ^ (α * g.1).val * (ω ^ 3) ^ (β * g.2).val) = ω ^ α.val := by
            rw [Finset.sum_eq_single ((1, 0) : ZMod (3 ^ 2) × ZMod 3)]
            · dsimp only
              simp only [and_self, ↓reduceIte, Int.cast_one, mul_one, mul_zero, ZMod.val_zero,
                pow_zero, one_mul]
            · rintro ⟨x, y⟩ _ hne
              have hnot : ¬ (x = 1 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
              simp [hnot]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          rw [hd0, hd1, mul_add, Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          have h9g : (9 : K) * (F g : K) = (twoLevelNumerator 3 U Q₁ Q₂ g : K) := by
            have hc := congrArg (Int.cast : ℤ → K) (hF_mul g)
            push_cast at hc
            exact hc
          simp only [Int.cast_mul, Int.cast_pow, Nat.cast_ofNat, Int.cast_ofNat]
          calc
            (9 : K) * ((3 : K) ^ (t - 2) * (F g : K) * ω ^ (α * g.1).val * (ω ^ 3) ^ (β * g.2).val)
              = (3 : K) ^ (t - 2) * (((9 : K) * (F g : K)) * ω ^ (α * g.1).val *
                  (ω ^ 3) ^ (β * g.2).val) := by ring
            _ = (3 : K) ^ (t - 2) *
                  ((twoLevelNumerator 3 U Q₁ Q₂ g : K) * ω ^ (α * g.1).val *
                    (ω ^ 3) ^ (β * g.2).val) := by rw [h9g]
        have h9_ne : (9 : K) ≠ 0 := by norm_num
        have hχ_00 : χ_c (0, 0) = (3 : K) ^ t * (k : K) := by
          apply mul_left_cancel₀ h9_ne
          rw [hχ_split 0 0, hF_vert 0]
          simp only [zero_mul, ZMod.val_zero, pow_zero, sub_self, mul_zero, zero_add, mul_one,
            Nat.cast_ofNat]
          have hsum_UK : (∑ y : ZMod 3, (U y : K)) = 9 * (k : K) := by
            rw [← Int.cast_sum, hsum_U]; push_cast; ring
          rw [hsum_UK]
          have hpow_t : (3 : K) ^ t = (3 : K) ^ (t - 2) * 9 := by
            conv_lhs => rw [show t = (t - 2) + 2 by omega, pow_add]
            norm_num
          rw [hpow_t]; ring
        have hχ_vert : ∀ β ∈ Finset.univ.erase (0 : ZMod 3),
            χ_c (0, β) = (3 : K) ^ (t - 2) * (ζ ^ (β * rk).val * (1 - ζ ^ β.val) ^ 3) := by
          intro β hβ
          have hβ0 : β ≠ 0 := (Finset.mem_erase.mp hβ).1
          apply mul_left_cancel₀ h9_ne
          rw [hχ_split 0 β, hF_vert β]
          simp only [ZMod.val_zero, pow_zero, sub_self, mul_zero, zero_add, Nat.cast_ofNat]
          change (3 : K) ^ (t - 2) * ((3 : K) ^ 2 * ∑ y : ZMod 3, (U y : K) * ζ ^ (β * y).val) = _
          have hU_eval : (∑ y : ZMod 3, (U y : K) * ζ ^ (β * y).val) =
              ζ ^ (β * rk).val * (1 - ζ ^ β.val) ^ 3 := by
            dsimp only [U]
            simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, mul_add, add_mul]
            rw [Finset.sum_add_distrib]
            have hk0 : (∑ y : ZMod 3, 3 * (k : K) * ζ ^ (β * y).val) = 0 := by
              rw [← Finset.mul_sum, sum_zmod_pow_isPrimitiveRoot hζ β]
              simp [hβ0]
            rw [hk0, add_zero]
            dsimp only [uDiv3Profile]
            simp only [Int.cast_sub, mul_sub, sub_mul]
            rw [Finset.sum_sub_distrib]
            have hp2 : (∑ y : ZMod 3,
                3 * ((if y = rk + 2 then (1 : ℤ) else 0 : ℤ) : K) * ζ ^ (β * y).val) =
                3 * ζ ^ (β * (rk + 2)).val := by
              rw [Finset.sum_eq_single (rk + 2)]
              · simp
              · intro y _ hy; simp [hy]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            have hp1 : (∑ y : ZMod 3,
                3 * ((if y = rk + 1 then (1 : ℤ) else 0 : ℤ) : K) * ζ ^ (β * y).val) =
                3 * ζ ^ (β * (rk + 1)).val := by
              rw [Finset.sum_eq_single (rk + 1)]
              · simp
              · intro y _ hy; simp [hy]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            rw [hp2, hp1]
            have he2 : ζ ^ (β * (rk + 2)).val = ζ ^ (β * rk).val * (ζ ^ β.val) ^ 2 := by
              rw [mul_add, ZMod.val_add, hζ_mod, pow_add,
                show β * (2 : ZMod 3) = β + β by ring, ZMod.val_add, hζ_mod, pow_add]; ring
            have he1 : ζ ^ (β * (rk + 1)).val = ζ ^ (β * rk).val * ζ ^ β.val := by
              rw [mul_add, mul_one, ZMod.val_add, hζ_mod, pow_add]
            have hξ3 : (ζ ^ β.val) ^ 3 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
            rw [he2, he1]
            calc
              3 * (ζ ^ (β * rk).val * (ζ ^ β.val) ^ 2) - 3 * (ζ ^ (β * rk).val * ζ ^ β.val)
                = ζ ^ (β * rk).val * ((1 - ζ ^ β.val) ^ 3 - (1 - (ζ ^ β.val) ^ 3)) := by ring
              _ = ζ ^ (β * rk).val * (1 - ζ ^ β.val) ^ 3 := by rw [hξ3, sub_self, sub_zero]
          rw [hU_eval]
          norm_num
          ring
        have hχ_mid_eval : ∀ (b c : ZMod 3), c ≠ 0 →
            χ_c (zmodLiftMulP 3 c, c * b) = 1 - ζ ^ c.val := by
          intro b c hc
          apply mul_left_cancel₀ h9_ne
          rw [hχ_split (zmodLiftMulP 3 c) (c * b), hF_mid c (c * b) hc]
          dsimp only [Q₁, ζ]
          rw [map_zero, mul_zero, mul_zero, add_zero, zmodLiftMulP_val, pow_mul]
        have hχ_top_eval : ∀ (b : ZMod 3) (α : ZMod (3 ^ 2)), zmodModP 3 α ≠ 0 →
            χ_c (α, zmodModP 3 α * b) =
              (1 - ω ^ α.val) *
                (CycGroupRing.evalRingHom (ω ^ α.val) (hω9 α)
                  baseUnit9) ^ (3 * b.val * 3 ^ (t - 3)) := by
          intro b α hα
          apply mul_left_cancel₀ h9_ne
          rw [hχ_split α (zmodModP 3 α * b), hF_top α (zmodModP 3 α * b) hα]
          have hinv_b : (zmodModP 3 α)⁻¹ * (zmodModP 3 α * b) = b := by
            rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
          rw [hinv_b]
          dsimp only [Q₂]
          rw [map_mul, evalRingHom_oneSubXCyc (by decide : 1 < 9)]
          have hwb := congrArg
            (CycGroupRing.evalRingHom (ω ^ α.val) (hω9 α))
            (hdb_pow b)
          simp only [map_pow, map_add, map_one, map_mul, map_ofNat, Int.cast_pow,
            Int.cast_ofNat] at hwb
          simp only [Nat.cast_ofNat]
          norm_num
          calc
            (9 : K) * (1 - ω ^ α.val) +
                (3 : K) ^ (t - 2) *
                  ((9 : K) * ((1 - ω ^ α.val) *
                    CycGroupRing.evalRingHom (ω ^ α.val) (hω9 α) (db b)))
              = (9 : K) * ((1 - ω ^ α.val) *
                  (1 + (3 : K) ^ (t - 2) *
                    CycGroupRing.evalRingHom (ω ^ α.val) (hω9 α) (db b))) := by
                ring
            _ = (9 : K) * ((1 - ω ^ α.val) *
                  (CycGroupRing.evalRingHom (ω ^ α.val) (hω9 α)
                    baseUnit9) ^ (3 * b.val * 3 ^ (t - 3))) := by rw [← hwb]
        rw [groupDet_prod_zmod_eq_prod_fourier hω hζ (mixedLevelCompanionVec 3 t 2 F)]
        change (∏ g : ZMod (3 ^ 2) × ZMod 3, χ_c g) = _
        rw [prod_zmod_sq_prod_zmod_strata (p := 3) χ_c, hχ_00]
        have hp_vert : (∏ β ∈ Finset.univ.erase (0 : ZMod 3), χ_c (0, β)) =
            (3 : K) ^ (2 * t - 1) := by
          rw [Finset.prod_congr rfl hχ_vert, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
            Finset.prod_mul_distrib, Finset.prod_pow,
            prod_one_sub_pow_primitiveRoot Nat.prime_three hζ,
            zmod3_erase_zero_prod_rk ζ hζ_mod rk, one_mul, ← pow_mul]
          have hexp_v : (t - 2) * (3 - 1) + 3 = 2 * t - 1 := by omega
          simp only [Nat.cast_ofNat]
          rw [← pow_add, hexp_v]
        have hp_mid : (∏ b : ZMod 3, ∏ c ∈ Finset.univ.erase (0 : ZMod 3),
            χ_c (zmodLiftMulP 3 c, c * b)) = (3 : K) ^ 3 := by
          have hinner : ∀ b : ZMod 3,
              (∏ c ∈ Finset.univ.erase (0 : ZMod 3), χ_c (zmodLiftMulP 3 c, c * b)) = (3 : K) := by
            intro b
            rw [Finset.prod_congr rfl (fun c hc => hχ_mid_eval b c (Finset.mem_erase.mp hc).1)]
            exact prod_one_sub_pow_primitiveRoot Nat.prime_three hζ
          simp_rw [hinner]
          rw [Finset.prod_const, Finset.card_univ, ZMod.card]
        have hp_top : (∏ b : ZMod 3,
            ∏ α ∈ Finset.univ.filter (fun α : ZMod (3 ^ 2) => zmodModP 3 α ≠ 0),
              χ_c (α, zmodModP 3 α * b)) = (3 : K) ^ 3 := by
          have htop9 :
              (∏ α ∈ Finset.univ.filter (fun α : ZMod (3 ^ 2) => zmodModP 3 α ≠ 0),
                CycGroupRing.evalRingHom (ω ^ α.val) (hω9 α) baseUnit9) = 1 :=
            prod_evalRingHom_baseUnit9_eq_one hω
          have hinner : ∀ b : ZMod 3,
              (∏ α ∈ Finset.univ.filter (fun α : ZMod (3 ^ 2) => zmodModP 3 α ≠ 0),
                χ_c (α, zmodModP 3 α * b)) = (3 : K) := by
            intro b
            rw [Finset.prod_congr rfl (fun α hα => hχ_top_eval b α (Finset.mem_filter.mp hα).2),
              Finset.prod_mul_distrib, Finset.prod_pow,
              prod_one_sub_pow_top (p := 3) hω, htop9,
              one_pow, mul_one]
            norm_num
          simp_rw [hinner]
          rw [Finset.prod_const, Finset.card_univ, ZMod.card]
        rw [hp_vert, hp_mid, hp_top, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        have hexp_tot : t + (2 * t - 1) + 3 + 3 = 3 * t + 5 := by omega
        calc
          (3 : K) ^ t * (k : K) * (3 : K) ^ (2 * t - 1) * (3 : K) ^ 3 * (3 : K) ^ 3
            = ((3 : K) ^ t * (3 : K) ^ (2 * t - 1) * (3 : K) ^ 3 * (3 : K) ^ 3) * (k : K) := by
              ring
          _ = (3 : K) ^ (3 * t + 5) * (k : K) := by
              rw [← pow_add, ← pow_add, ← pow_add, hexp_tot]
      obtain ⟨ω, hω⟩ := exists_charZero_primitiveRoot_pos (3 ^ 2) (by decide)
      exact Int.cast_injective (hover_field hω)
    rw [hcomp_det]
    simp only [Nat.cast_ofNat]
    rw [← mul_assoc, ← pow_add]
    have hexp_final : (t - 2) * 3 + (3 * t + 5) = 6 * t - 1 := by omega
    rw [hexp_final]

/-! ## Part 2: Prime-`5` Two-Level Cyclotomic Telescoping Witness on `ℤ_{25} × ℤ_5` -/

private def monoCyc (N : ℕ) [NeZero N] (k : ZMod N) : CycGroupRing N :=
  ⟨fun z => if z = k then 1 else 0⟩

private theorem evalRingHom_monoCyc {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (ξ : R) (hξ : ξ ^ N = 1) (k : ZMod N) :
    CycGroupRing.evalRingHom ξ hξ (monoCyc N k) = ξ ^ k.val := by
  dsimp only [CycGroupRing.evalRingHom, monoCyc, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro z _ hz; simp [hz]
  · intro hm; exact False.elim (hm (Finset.mem_univ k))

/-- Real circular unit generator `X^s * (1 + X + ⋯ + X^{a - 1}) ∈ ℤ[ℤ_{25}]`. -/
private def vPos25 (a s : ℕ) : CycGroupRing 25 :=
  ∑ i ∈ Finset.range a, monoCyc 25 ((s + i : ℕ) : ZMod 25)

/-- Explicit cyclotomic inverse `X^{s'} * (1 + X^a + ⋯ + X^{(a' - 1) a}) ∈ ℤ[ℤ_{25}]` when
`a * a' ≡ 1 (mod 25)` and `s + s' ≡ 0 (mod 25)`. -/
private def vInv25 (a a' s' : ℕ) : CycGroupRing 25 :=
  ∑ j ∈ Finset.range a', monoCyc 25 ((s' + j * a : ℕ) : ZMod 25)

private def eagerNatVPos25 (a s : ℕ) : List ℕ :=
  (List.range 25).map (fun z =>
    (List.range a).foldr (fun i acc => (if (s + i) % 25 == z then 1 else 0) + acc) 0)

private def eagerNatVInv25 (a a' s' : ℕ) : List ℕ :=
  (List.range 25).map (fun z =>
    (List.range a').foldr (fun j acc => (if (s' + j * a) % 25 == z then 1 else 0) + acc) 0)

private theorem sum_range_eq_foldr_natCast {M : ℕ} (m : ℕ) (f : ℕ → ℕ)
    (g : ℕ → ℤ) (hfg : ∀ i, (g i : ZMod M) = ((f i : ℕ) : ZMod M)) :
    ((∑ i ∈ Finset.range m, g i : ℤ) : ZMod M) =
      ((((List.range m).foldr (fun i acc => f i + acc) 0 : ℕ)) : ZMod M) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr : (List.range (m + 1)).foldr (fun i acc => f i + acc) 0 =
        (List.range m).foldr (fun i acc => f i + acc) 0 + f m := by
      rw [List.range_succ, List.foldr_append]
      dsimp only [List.foldr]
      rw [Nat.add_zero, foldr_add_acc_monoid (List.range m) f (f m)]
    rw [Finset.sum_range_succ, Int.cast_add, ih, hfg m, hr, Nat.cast_add]

private theorem representsNatMod_vPos25 (a s : ℕ) :
    RepresentsNatMod 25 25 (vPos25 a s) (eagerNatVPos25 a s) := by
  intro z
  unfold eagerNatVPos25 vPos25
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (ZMod.val_lt z)]
  dsimp only [Option.map_some, Option.getD_some]
  rw [CycGroupRing.sum_fn]
  refine sum_range_eq_foldr_natCast a
    (fun i => if (s + i) % 25 == z.val then 1 else 0)
    (fun i => (monoCyc 25 ((s + i : ℕ) : ZMod 25)).fn z) ?_
  intro i
  dsimp only [monoCyc]
  by_cases h : z = ((s + i : ℕ) : ZMod 25)
  · have hz_eq : (z = ((s + i : ℕ) : ZMod 25)) = True := eq_true h
    have hv : ((s + i) % 25 == z.val) = true := beq_iff_eq.mpr (by
      have hc := congrArg ZMod.val h
      rwa [ZMod.val_natCast, eq_comm] at hc)
    simp only [hz_eq, hv, ↓reduceIte, Int.cast_one, Nat.cast_one]
  · have hv : ((s + i) % 25 == z.val) = false := beq_false_of_ne fun heq => by
      apply h
      apply ZMod.val_injective 25
      rw [ZMod.val_natCast, heq]
    simp only [h, hv, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, Nat.cast_zero]

private theorem representsNatMod_vInv25 (a a' s' : ℕ) :
    RepresentsNatMod 25 25 (vInv25 a a' s') (eagerNatVInv25 a a' s') := by
  intro z
  unfold eagerNatVInv25 vInv25
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (ZMod.val_lt z)]
  dsimp only [Option.map_some, Option.getD_some]
  rw [CycGroupRing.sum_fn]
  refine sum_range_eq_foldr_natCast a'
    (fun j => if (s' + j * a) % 25 == z.val then 1 else 0)
    (fun j => (monoCyc 25 ((s' + j * a : ℕ) : ZMod 25)).fn z) ?_
  intro j
  dsimp only [monoCyc]
  by_cases h : z = ((s' + j * a : ℕ) : ZMod 25)
  · have hz_eq : (z = ((s' + j * a : ℕ) : ZMod 25)) = True := eq_true h
    have hv : ((s' + j * a) % 25 == z.val) = true := beq_iff_eq.mpr (by
      have hc := congrArg ZMod.val h
      rwa [ZMod.val_natCast, eq_comm] at hc)
    simp only [hz_eq, hv, ↓reduceIte, Int.cast_one, Nat.cast_one]
  · have hv : ((s' + j * a) % 25 == z.val) = false := beq_false_of_ne fun heq => by
      apply h
      apply ZMod.val_injective 25
      rw [ZMod.val_natCast, heq]
    simp only [h, hv, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, Nat.cast_zero]

private theorem evalRingHom_vPos25 {K : Type*} [CommRing K] {ξ : K} (hξ : ξ ^ 25 = 1)
    (a s : ℕ) :
    CycGroupRing.evalRingHom ξ hξ (vPos25 a s) =
      ξ ^ s * ∑ i ∈ Finset.range a, ξ ^ i := by
  have hξ_mod : ∀ n : ℕ, ξ ^ (n % 25) = ξ ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 25, pow_add, pow_mul, hξ, one_pow, one_mul]
  unfold vPos25
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalRingHom_monoCyc, ZMod.val_natCast, hξ_mod, pow_add]

private theorem evalRingHom_vInv25 {K : Type*} [CommRing K] {ξ : K} (hξ : ξ ^ 25 = 1)
    (a a' s' : ℕ) :
    CycGroupRing.evalRingHom ξ hξ (vInv25 a a' s') =
      ξ ^ s' * ∑ j ∈ Finset.range a', (ξ ^ a) ^ j := by
  have hξ_mod : ∀ n : ℕ, ξ ^ (n % 25) = ξ ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 25, pow_add, pow_mul, hξ, one_pow, one_mul]
  unfold vInv25
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalRingHom_monoCyc, ZMod.val_natCast, hξ_mod, pow_add, mul_comm j a, pow_mul]

private theorem eval_vPos25_mul_vInv25 {K : Type*} [Field K] {ξ : K}
    (hξ : ξ ^ 25 = 1) (hξ_ne : ξ ≠ 1) {a a' s s' : ℕ}
    (haa' : (a * a') % 25 = 1) (hss' : (s + s') % 25 = 0) :
    CycGroupRing.evalRingHom ξ hξ (vPos25 a s) *
      CycGroupRing.evalRingHom ξ hξ (vInv25 a a' s') = 1 := by
  have hξ_mod : ∀ n : ℕ, ξ ^ (n % 25) = ξ ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 25, pow_add, pow_mul, hξ, one_pow, one_mul]
  have hsub_ne : ξ - 1 ≠ 0 := sub_ne_zero.mpr hξ_ne
  apply mul_left_cancel₀ hsub_ne
  rw [evalRingHom_vPos25, evalRingHom_vInv25]
  have hs_one : ξ ^ (s + s') = 1 := by rw [← hξ_mod, hss', pow_zero]
  have ha_xi : (ξ ^ a) ^ a' = ξ := by rw [← pow_mul, ← hξ_mod, haa', pow_one]
  calc
    (ξ - 1) * ((ξ ^ s * ∑ i ∈ Finset.range a, ξ ^ i) *
        (ξ ^ s' * ∑ j ∈ Finset.range a', (ξ ^ a) ^ j))
      = ξ ^ (s + s') * (((∑ i ∈ Finset.range a, ξ ^ i) * (ξ - 1)) *
          ∑ j ∈ Finset.range a', (ξ ^ a) ^ j) := by rw [pow_add]; ring
    _ = 1 * ((ξ ^ a - 1) * ∑ j ∈ Finset.range a', (ξ ^ a) ^ j) := by
        rw [hs_one, geom_sum_mul]
    _ = (∑ j ∈ Finset.range a', (ξ ^ a) ^ j) * (ξ ^ a - 1) := by ring
    _ = (ξ ^ a) ^ a' - 1 := geom_sum_mul (ξ ^ a) a'
    _ = (ξ - 1) * 1 := by rw [ha_xi, mul_one]

private theorem sum_top_zmod25_val :
    (∑ α ∈ Finset.univ.filter (fun α : ZMod 25 => zmodModP 5 α ≠ 0), α.val) = 250 := by
  decide

private theorem prod_eval_vPos25_eq_one {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 25) {a a' : ℕ} (haa' : (a * a') % 25 = 1) (s : ℕ) :
    (∏ α ∈ Finset.univ.filter (fun α : ZMod 25 => zmodModP 5 α ≠ 0),
      CycGroupRing.evalRingHom (ω ^ α.val)
        (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
        (vPos25 a s)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let S_top := Finset.univ.filter (fun α : ZMod 25 => zmodModP 5 α ≠ 0)
  have hω_mod : ∀ n : ℕ, ω ^ (n % 25) = ω ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 25, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hα_ne : ∀ α ∈ S_top, ω ^ α.val - 1 ≠ 0 := by
    intro α hα h0
    have h1 : ω ^ α.val = 1 := sub_eq_zero.mp h0
    have hdvd : 25 ∣ α.val := (hω.pow_eq_one_iff_dvd α.val).mp h1
    have hv0 : α.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt α)
    have hα0 : α = 0 := (ZMod.val_eq_zero α).mp hv0
    exact (Finset.mem_filter.mp hα).2 (by rw [hα0, map_zero])
  have hprod_ne : (∏ α ∈ S_top, (ω ^ α.val - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hα_ne
  apply mul_left_cancel₀ hprod_ne
  rw [← Finset.prod_mul_distrib]
  have hterm : ∀ α ∈ S_top,
      (ω ^ α.val - 1) *
        CycGroupRing.evalRingHom (ω ^ α.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
          (vPos25 a s) =
        (ω ^ s) ^ α.val * (ω ^ ((a : ZMod 25) * α).val - 1) := by
    intro α _
    rw [evalRingHom_vPos25]
    have hgeom : (ω ^ α.val - 1) * (∑ i ∈ Finset.range a, (ω ^ α.val) ^ i) =
        (ω ^ α.val) ^ a - 1 := by
      rw [mul_comm, geom_sum_mul]
    have ha_pow : (ω ^ α.val) ^ a = ω ^ ((a : ZMod 25) * α).val := by
      have hmod_eq : ((a : ZMod 25) * α).val = (a * α.val) % 25 := by
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      rw [← pow_mul, mul_comm α.val a, hmod_eq, hω_mod]
    calc
      (ω ^ α.val - 1) * ((ω ^ α.val) ^ s * ∑ i ∈ Finset.range a, (ω ^ α.val) ^ i)
        = (ω ^ α.val) ^ s * ((ω ^ α.val - 1) * ∑ i ∈ Finset.range a, (ω ^ α.val) ^ i) := by ring
      _ = (ω ^ s) ^ α.val * (ω ^ ((a : ZMod 25) * α).val - 1) := by
          rw [hgeom, ha_pow, ← pow_mul, mul_comm α.val s, pow_mul]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hws_one : (ω ^ s) ^ (∑ α ∈ S_top, α.val) = 1 := by
    rw [sum_top_zmod25_val, ← pow_mul, show s * 250 = 25 * (s * 10) by ring, pow_mul,
      hω.pow_eq_one, one_pow]
  have ha_inv : ((a : ZMod 25) * (a' : ZMod 25)) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod _ 25, haa', Nat.cast_one]
  have ha_mod5_ne : zmodModP 5 (a : ZMod 25) ≠ 0 := by
    intro h0
    have h1 := congrArg (zmodModP 5) ha_inv
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hbij_a : (∏ α ∈ S_top, (ω ^ ((a : ZMod 25) * α).val - 1)) =
      ∏ β ∈ S_top, (ω ^ β.val - 1) := by
    refine Finset.prod_bij (fun α _ => (a : ZMod 25) * α) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro α hα
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul]
      exact mul_ne_zero ha_mod5_ne (Finset.mem_filter.mp hα).2
    · intro α₁ _ α₂ _ h
      have hmul : (a' : ZMod 25) * ((a : ZMod 25) * α₁) =
          (a' : ZMod 25) * ((a : ZMod 25) * α₂) := congrArg ((a' : ZMod 25) * ·) h
      rwa [← mul_assoc, ← mul_assoc, mul_comm (a' : ZMod 25) (a : ZMod 25), ha_inv,
        one_mul, one_mul] at hmul
    · intro β hβ
      refine ⟨(a' : ZMod 25) * β, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h0
        have h1 : zmodModP 5 β = 0 := by
          calc
            zmodModP 5 β = zmodModP 5 (((a : ZMod 25) * (a' : ZMod 25)) * β) := by
              rw [ha_inv, one_mul]
            _ = zmodModP 5 (a : ZMod 25) * zmodModP 5 ((a' : ZMod 25) * β) := by
              rw [mul_assoc, map_mul]
            _ = 0 := by rw [h0, mul_zero]
        exact (Finset.mem_filter.mp hβ).2 h1
      · rw [← mul_assoc, ha_inv, one_mul]
  rw [hws_one, one_mul, hbij_a, mul_one]

private theorem prod_eval_vInv25_eq_one {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 25) {a a' s s' : ℕ}
    (haa' : (a * a') % 25 = 1) (hss' : (s + s') % 25 = 0) :
    (∏ α ∈ Finset.univ.filter (fun α : ZMod 25 => zmodModP 5 α ≠ 0),
      CycGroupRing.evalRingHom (ω ^ α.val)
        (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
        (vInv25 a a' s')) = 1 := by
  let S_top := Finset.univ.filter (fun α : ZMod 25 => zmodModP 5 α ≠ 0)
  have hpos := prod_eval_vPos25_eq_one hω haa' s
  have hmul :
      (∏ α ∈ S_top,
        CycGroupRing.evalRingHom (ω ^ α.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) (vPos25 a s)) *
      (∏ α ∈ S_top,
        CycGroupRing.evalRingHom (ω ^ α.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) (vInv25 a a' s')) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun α hα => ?_
    have hξ_ne : ω ^ α.val ≠ 1 := by
      intro h1
      have hdvd : 25 ∣ α.val := (hω.pow_eq_one_iff_dvd α.val).mp h1
      have hv0 : α.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt α)
      have hα0 : α = 0 := (ZMod.val_eq_zero α).mp hv0
      exact (Finset.mem_filter.mp hα).2 (by rw [hα0, map_zero])
    exact eval_vPos25_mul_vInv25
      (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
      hξ_ne haa' hss'
  rwa [hpos, one_mul] at hmul

/-- Level-1 symmetric unit `w₁ = [3, 1, -2, -2, 1] ∈ ℤ[ℤ_5]` (`∑ = 1`, `Norm = 1`). -/
private def w1Sym5 : CycGroupRing 5 :=
  ⟨fun z =>
    if z = 0 then 3
    else if z = 1 then 1
    else if z = 2 then -2
    else if z = 3 then -2
    else 1⟩

private theorem prod_galoisConj_w1Sym5_eq_one :
    CycGroupRing.galoisConj 5 1 w1Sym5 *
      CycGroupRing.galoisConj 5 2 w1Sym5 *
      CycGroupRing.galoisConj 5 3 w1Sym5 *
      CycGroupRing.galoisConj 5 4 w1Sym5 = (1 : CycGroupRing 5) := by
  let c1 := eagerIntOf 5 (CycGroupRing.galoisConj 5 1 w1Sym5)
  let c2 := eagerIntOf 5 (CycGroupRing.galoisConj 5 2 w1Sym5)
  let c3 := eagerIntOf 5 (CycGroupRing.galoisConj 5 3 w1Sym5)
  let c4 := eagerIntOf 5 (CycGroupRing.galoisConj 5 4 w1Sym5)
  have hlhs : RepresentsInt
      (CycGroupRing.galoisConj 5 1 w1Sym5 *
        CycGroupRing.galoisConj 5 2 w1Sym5 *
        CycGroupRing.galoisConj 5 3 w1Sym5 *
        CycGroupRing.galoisConj 5 4 w1Sym5)
      (eagerIntMul 5 (eagerIntMul 5 (eagerIntMul 5 c1 c2) c3) c4) :=
    representsInt_mul
      (representsInt_mul
        (representsInt_mul (representsInt_eagerIntOf 5 _) (representsInt_eagerIntOf 5 _))
        (representsInt_eagerIntOf 5 _))
      (representsInt_eagerIntOf 5 _)
  refine ext_of_representsInt hlhs (representsInt_eagerIntOf 5 (1 : CycGroupRing 5)) ?_
  decide

private theorem prod_evalRingHom_w1Sym5_eq_one {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      CycGroupRing.evalRingHom (ζ ^ c.val)
        (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
        w1Sym5) = 1 := by
  have hS : Finset.univ.erase (0 : ZMod 5) = ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
  rw [hS]
  have hev := congrArg (CycGroupRing.evalRingHom ζ hζ.pow_eq_one) prod_galoisConj_w1Sym5_eq_one
  simp only [map_mul, map_one, CycGroupRing.evalRingHom_galoisConj] at hev
  have hlist :
      (∏ c ∈ ({1, 2, 3, 4} : Finset (ZMod 5)),
        CycGroupRing.evalRingHom (ζ ^ c.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
          w1Sym5) =
        CycGroupRing.evalRingHom (ζ ^ (1 : ZMod 5).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) w1Sym5 *
        CycGroupRing.evalRingHom (ζ ^ (2 : ZMod 5).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) w1Sym5 *
        CycGroupRing.evalRingHom (ζ ^ (3 : ZMod 5).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) w1Sym5 *
        CycGroupRing.evalRingHom (ζ ^ (4 : ZMod 5).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) w1Sym5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton,
      show (1 : ZMod 5) ≠ 2 ∧ (1 : ZMod 5) ≠ 3 ∧ (1 : ZMod 5) ≠ 4 by decide,
      show (2 : ZMod 5) ≠ 3 ∧ (2 : ZMod 5) ≠ 4 by decide,
      show (3 : ZMod 5) ≠ 4 by decide,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    ring
  rw [hlist, hev]

private def e1Exp5 (b : ZMod 5) : ℕ :=
  if b = 0 then 15
  else if b = 1 then 8
  else if b = 2 then 4
  else if b = 3 then 1
  else 2

private def P1Z25Z5 (b : ZMod 5) : CycGroupRing 5 :=
  oneSubXCyc 5 * (w1Sym5 ^ e1Exp5 b)

private def u2Pos : CycGroupRing 25 := vPos25 2 12
private def u2Inv : CycGroupRing 25 := vInv25 2 13 13
private def u3Pos : CycGroupRing 25 := vPos25 3 24
private def u3Inv : CycGroupRing 25 := vInv25 3 17 1
private def u4Pos : CycGroupRing 25 := vPos25 4 11
private def u4Inv : CycGroupRing 25 := vInv25 4 19 14
private def u6Inv : CycGroupRing 25 := vInv25 6 21 15
private def u7Pos : CycGroupRing 25 := vPos25 7 22
private def u7Inv : CycGroupRing 25 := vInv25 7 18 3
private def u8Pos : CycGroupRing 25 := vPos25 8 9
private def u8Inv : CycGroupRing 25 := vInv25 8 22 16
private def u9Inv : CycGroupRing 25 := vInv25 9 14 4
private def u11Pos : CycGroupRing 25 := vPos25 11 20
private def u11Inv : CycGroupRing 25 := vInv25 11 16 5

private def W2Z25Z5 (b : ZMod 5) : CycGroupRing 25 :=
  if b = 0 then
    u2Inv ^ 12 * u3Inv ^ 4 * u4Pos ^ 16 * u6Inv ^ 4 * u7Inv ^ 4 * u8Inv ^ 20 * u9Inv ^ 8 * u11Inv ^ 8
  else if b = 1 then
    u2Pos ^ 12 * u3Pos ^ 4 * u4Pos ^ 4 * u7Pos ^ 4 * u8Pos ^ 20 * u9Inv ^ 4 * u11Pos ^ 8
  else if b = 2 then
    u4Pos ^ 8 * u6Inv ^ 8 * u9Inv ^ 8
  else if b = 3 then
    u4Inv ^ 8 * u6Inv ^ 8
  else
    1

private def P2Z25Z5 (b : ZMod 5) : CycGroupRing (5 ^ 2) :=
  oneSubXCyc 25 * W2Z25Z5 b

private theorem zmod5_cases (b : ZMod 5) :
    b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by
  have hlt : b.val < 5 := ZMod.val_lt b
  have hcases : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 := by omega
  rcases hcases with h | h | h | h | h
  · exact Or.inl ((ZMod.val_eq_zero b).mp h)
  · exact Or.inr (Or.inl (ZMod.val_injective 5 h))
  · exact Or.inr (Or.inr (Or.inl (ZMod.val_injective 5 h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (ZMod.val_injective 5 h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (ZMod.val_injective 5 h))))

private theorem prod_eval_W2Z25Z5_eq_one {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 25) (b : ZMod 5) :
    (∏ α ∈ Finset.univ.filter (fun α : ZMod 25 => zmodModP 5 α ≠ 0),
      CycGroupRing.evalRingHom (ω ^ α.val)
        (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
        (W2Z25Z5 b)) = 1 := by
  have hp2 := prod_eval_vPos25_eq_one hω (a := 2) (a' := 13) (by decide) 12
  have hi2 := prod_eval_vInv25_eq_one hω (a := 2) (a' := 13) (s := 12) (s' := 13) (by decide) (by decide)
  have hp3 := prod_eval_vPos25_eq_one hω (a := 3) (a' := 17) (by decide) 24
  have hi3 := prod_eval_vInv25_eq_one hω (a := 3) (a' := 17) (s := 24) (s' := 1) (by decide) (by decide)
  have hp4 := prod_eval_vPos25_eq_one hω (a := 4) (a' := 19) (by decide) 11
  have hi4 := prod_eval_vInv25_eq_one hω (a := 4) (a' := 19) (s := 11) (s' := 14) (by decide) (by decide)
  have hi6 := prod_eval_vInv25_eq_one hω (a := 6) (a' := 21) (s := 10) (s' := 15) (by decide) (by decide)
  have hp7 := prod_eval_vPos25_eq_one hω (a := 7) (a' := 18) (by decide) 22
  have hi7 := prod_eval_vInv25_eq_one hω (a := 7) (a' := 18) (s := 22) (s' := 3) (by decide) (by decide)
  have hp8 := prod_eval_vPos25_eq_one hω (a := 8) (a' := 22) (by decide) 9
  have hi8 := prod_eval_vInv25_eq_one hω (a := 8) (a' := 22) (s := 9) (s' := 16) (by decide) (by decide)
  have hi9 := prod_eval_vInv25_eq_one hω (a := 9) (a' := 14) (s := 21) (s' := 4) (by decide) (by decide)
  have hp11 := prod_eval_vPos25_eq_one hω (a := 11) (a' := 16) (by decide) 20
  have hi11 := prod_eval_vInv25_eq_one hω (a := 11) (a' := 16) (s := 20) (s' := 5) (by decide) (by decide)
  rcases zmod5_cases b with rfl | rfl | rfl | rfl | rfl
  · have hb : W2Z25Z5 0 =
        u2Inv ^ 12 * u3Inv ^ 4 * u4Pos ^ 16 * u6Inv ^ 4 * u7Inv ^ 4 *
          u8Inv ^ 20 * u9Inv ^ 8 * u11Inv ^ 8 := rfl
    rw [hb]
    simp only [map_mul, map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    dsimp only [u2Inv, u3Inv, u4Pos, u6Inv, u7Inv, u8Inv, u9Inv, u11Inv]
    rw [hi2, hi3, hp4, hi6, hi7, hi8, hi9, hi11]
    norm_num
  · have hb : W2Z25Z5 1 =
        u2Pos ^ 12 * u3Pos ^ 4 * u4Pos ^ 4 * u7Pos ^ 4 * u8Pos ^ 20 *
          u9Inv ^ 4 * u11Pos ^ 8 := rfl
    rw [hb]
    simp only [map_mul, map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    dsimp only [u2Pos, u3Pos, u4Pos, u7Pos, u8Pos, u9Inv, u11Pos]
    rw [hp2, hp3, hp4, hp7, hp8, hi9, hp11]
    norm_num
  · have hb : W2Z25Z5 2 = u4Pos ^ 8 * u6Inv ^ 8 * u9Inv ^ 8 := rfl
    rw [hb]
    simp only [map_mul, map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    dsimp only [u4Pos, u6Inv, u9Inv]
    rw [hp4, hi6, hi9]
    norm_num
  · have hb : W2Z25Z5 3 = u4Inv ^ 8 * u6Inv ^ 8 := rfl
    rw [hb]
    simp only [map_mul, map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    dsimp only [u4Inv, u6Inv]
    rw [hi4, hi6]
    norm_num
  · have hb : W2Z25Z5 4 = 1 := rfl
    rw [hb]
    simp only [map_one, Finset.prod_const_one]

/-- Vertical profile `u_∞ = [0, -1, 3, -3, 1] ∈ ℤ[ℤ_5]` representing `-Y (1 - Y)^3`. -/
private def uInf5 (y : ZMod 5) : ℤ :=
  if y = 1 then -1
  else if y = 2 then 3
  else if y = 3 then -3
  else if y = 4 then 1
  else 0

private def uInf5Nat (y : ℕ) : ℕ :=
  if y == 1 then 24
  else if y == 2 then 3
  else if y == 3 then 22
  else if y == 4 then 1
  else 0

private theorem uInf5_mod25_eq (y : ZMod 5) :
    (uInf5 y : ZMod 25) = ((uInf5Nat y.val : ℕ) : ZMod 25) := by
  fin_cases y <;> decide

-- Pure-`Nat` eager mod-25 tables for `P₁`, `P₂`, and `π_{25 → 5}(P₂)`:
private def eagerNatProj25To5 (xs : List ℕ) : List ℕ :=
  (List.range 5).map (fun a =>
    ((List.range 5).foldr (fun c acc => xs.getD (5 * c + a) 0 + acc) 0) % 25)

private theorem representsNatMod_proj25To5 {f : CycGroupRing (5 ^ 2)} {xs : List ℕ}
    (hf : RepresentsNatMod 25 25 f xs) :
    RepresentsNatMod 5 25 (projLevel2RingHom 5 f) (eagerNatProj25To5 xs) := by
  intro a
  unfold eagerNatProj25To5
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (ZMod.val_lt a)]
  dsimp only [Option.map_some, Option.getD_some]
  rw [ZMod.natCast_mod, natCast_foldr_add,
    foldr_range_eq_sum_zmod 5 (fun c => ((xs.getD (5 * c + a.val) 0 : ℕ) : ZMod 25)),
    projLevel2RingHom_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hval : (zmodLiftMulP 5 c + ((a.val : ℕ) : ZMod 25)).val = 5 * c.val + a.val := by
    have hlt : 5 * c.val + a.val < 25 := by
      have hc := ZMod.val_lt c
      have ha := ZMod.val_lt a
      omega
    change (((5 * c.val : ℕ) : ZMod 25) + ((a.val : ℕ) : ZMod 25)).val = _
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
  rw [hf (zmodLiftMulP 5 c + ((a.val : ℕ) : ZMod 25)), hval]

private def eagerNatOneSubX (N : ℕ) : List ℕ :=
  (List.range N).map (fun i => if i == 0 then 1 else if i == 1 then 24 else 0)

private theorem representsNatMod_oneSubX5 :
    RepresentsNatMod 5 25 (oneSubXCyc 5) (eagerNatOneSubX 5) := by
  intro z
  fin_cases z <;> decide

private theorem representsNatMod_oneSubX25 :
    RepresentsNatMod 25 25 (oneSubXCyc 25) (eagerNatOneSubX 25) := by
  intro z
  fin_cases z <;> decide

private def eagerNatW1Sym5 : List ℕ := [3, 1, 23, 23, 1]

private theorem representsNatMod_w1Sym5 :
    RepresentsNatMod 5 25 w1Sym5 eagerNatW1Sym5 := by
  intro z
  fin_cases z <;> decide

private def e1Exp5Nat (b : ℕ) : ℕ :=
  if b == 0 then 15
  else if b == 1 then 8
  else if b == 2 then 4
  else if b == 3 then 1
  else 2

private theorem e1Exp5_eq_nat (b : ZMod 5) : e1Exp5 b = e1Exp5Nat b.val := by
  fin_cases b <;> decide

private def eagerNatP1 (b : ℕ) : List ℕ :=
  eagerNatMul 5 25 (eagerNatOneSubX 5)
    (eagerNatPowFuel 20 5 25 eagerNatW1Sym5 (e1Exp5Nat b))

private theorem representsNatMod_P1Z25Z5 (b : ZMod 5) :
    RepresentsNatMod 5 25 (P1Z25Z5 b) (eagerNatP1 b.val) := by
  unfold P1Z25Z5 eagerNatP1
  rw [e1Exp5_eq_nat b]
  have hle : e1Exp5Nat b.val ≤ 20 := by fin_cases b <;> decide
  exact representsNatMod_mul representsNatMod_oneSubX5
    (representsNatMod_powFuel representsNatMod_w1Sym5 20 _ hle)

private def eagerNatW2 (b : ℕ) : List ℕ :=
  let l2p := eagerNatVPos25 2 12
  let l2i := eagerNatVInv25 2 13 13
  let l3p := eagerNatVPos25 3 24
  let l3i := eagerNatVInv25 3 17 1
  let l4p := eagerNatVPos25 4 11
  let l4i := eagerNatVInv25 4 19 14
  let l6i := eagerNatVInv25 6 21 15
  let l7p := eagerNatVPos25 7 22
  let l7i := eagerNatVInv25 7 18 3
  let l8p := eagerNatVPos25 8 9
  let l8i := eagerNatVInv25 8 22 16
  let l9i := eagerNatVInv25 9 14 4
  let l11p := eagerNatVPos25 11 20
  let l11i := eagerNatVInv25 11 16 5
  if b == 0 then
    eagerNatMul 25 25
      (eagerNatMul 25 25
        (eagerNatMul 25 25
          (eagerNatMul 25 25
            (eagerNatMul 25 25
              (eagerNatMul 25 25
                (eagerNatMul 25 25 (eagerNatPowFuel 20 25 25 l2i 12) (eagerNatPowFuel 20 25 25 l3i 4))
                (eagerNatPowFuel 20 25 25 l4p 16))
              (eagerNatPowFuel 20 25 25 l6i 4))
            (eagerNatPowFuel 20 25 25 l7i 4))
          (eagerNatPowFuel 20 25 25 l8i 20))
        (eagerNatPowFuel 20 25 25 l9i 8))
      (eagerNatPowFuel 20 25 25 l11i 8)
  else if b == 1 then
    eagerNatMul 25 25
      (eagerNatMul 25 25
        (eagerNatMul 25 25
          (eagerNatMul 25 25
            (eagerNatMul 25 25
              (eagerNatMul 25 25 (eagerNatPowFuel 20 25 25 l2p 12) (eagerNatPowFuel 20 25 25 l3p 4))
              (eagerNatPowFuel 20 25 25 l4p 4))
            (eagerNatPowFuel 20 25 25 l7p 4))
          (eagerNatPowFuel 20 25 25 l8p 20))
        (eagerNatPowFuel 20 25 25 l9i 4))
      (eagerNatPowFuel 20 25 25 l11p 8)
  else if b == 2 then
    eagerNatMul 25 25
      (eagerNatMul 25 25 (eagerNatPowFuel 20 25 25 l4p 8) (eagerNatPowFuel 20 25 25 l6i 8))
      (eagerNatPowFuel 20 25 25 l9i 8)
  else if b == 3 then
    eagerNatMul 25 25 (eagerNatPowFuel 20 25 25 l4i 8) (eagerNatPowFuel 20 25 25 l6i 8)
  else
    eagerNatOne 25

private def eagerNatP2 (b : ℕ) : List ℕ :=
  eagerNatMul 25 25 (eagerNatOneSubX 25) (eagerNatW2 b)

private theorem representsNatMod_P2Z25Z5 (b : ZMod 5) :
    RepresentsNatMod 25 25 (P2Z25Z5 b) (eagerNatP2 b.val) := by
  refine representsNatMod_mul representsNatMod_oneSubX25 ?_
  rcases zmod5_cases b with rfl | rfl | rfl | rfl | rfl
  · change RepresentsNatMod 25 25 (W2Z25Z5 0) (eagerNatW2 0)
    unfold W2Z25Z5 eagerNatW2
    dsimp only
    exact representsNatMod_mul
      (representsNatMod_mul
        (representsNatMod_mul
          (representsNatMod_mul
            (representsNatMod_mul
              (representsNatMod_mul
                (representsNatMod_mul
                  (representsNatMod_powFuel (representsNatMod_vInv25 2 13 13) 20 12 (by decide))
                  (representsNatMod_powFuel (representsNatMod_vInv25 3 17 1) 20 4 (by decide)))
                (representsNatMod_powFuel (representsNatMod_vPos25 4 11) 20 16 (by decide)))
              (representsNatMod_powFuel (representsNatMod_vInv25 6 21 15) 20 4 (by decide)))
            (representsNatMod_powFuel (representsNatMod_vInv25 7 18 3) 20 4 (by decide)))
          (representsNatMod_powFuel (representsNatMod_vInv25 8 22 16) 20 20 (by decide)))
        (representsNatMod_powFuel (representsNatMod_vInv25 9 14 4) 20 8 (by decide)))
      (representsNatMod_powFuel (representsNatMod_vInv25 11 16 5) 20 8 (by decide))
  · change RepresentsNatMod 25 25 (W2Z25Z5 1) (eagerNatW2 1)
    have hb : W2Z25Z5 1 =
        u2Pos ^ 12 * u3Pos ^ 4 * u4Pos ^ 4 * u7Pos ^ 4 * u8Pos ^ 20 * u9Inv ^ 4 * u11Pos ^ 8 :=
      rfl
    rw [hb]
    unfold eagerNatW2
    dsimp only
    exact representsNatMod_mul
      (representsNatMod_mul
        (representsNatMod_mul
          (representsNatMod_mul
            (representsNatMod_mul
              (representsNatMod_mul
                (representsNatMod_powFuel (representsNatMod_vPos25 2 12) 20 12 (by decide))
                (representsNatMod_powFuel (representsNatMod_vPos25 3 24) 20 4 (by decide)))
              (representsNatMod_powFuel (representsNatMod_vPos25 4 11) 20 4 (by decide)))
            (representsNatMod_powFuel (representsNatMod_vPos25 7 22) 20 4 (by decide)))
          (representsNatMod_powFuel (representsNatMod_vPos25 8 9) 20 20 (by decide)))
        (representsNatMod_powFuel (representsNatMod_vInv25 9 14 4) 20 4 (by decide)))
      (representsNatMod_powFuel (representsNatMod_vPos25 11 20) 20 8 (by decide))
  · change RepresentsNatMod 25 25 (W2Z25Z5 2) (eagerNatW2 2)
    have hb : W2Z25Z5 2 = u4Pos ^ 8 * u6Inv ^ 8 * u9Inv ^ 8 := rfl
    rw [hb]
    unfold eagerNatW2
    dsimp only
    exact representsNatMod_mul
      (representsNatMod_mul
        (representsNatMod_powFuel (representsNatMod_vPos25 4 11) 20 8 (by decide))
        (representsNatMod_powFuel (representsNatMod_vInv25 6 21 15) 20 8 (by decide)))
      (representsNatMod_powFuel (representsNatMod_vInv25 9 14 4) 20 8 (by decide))
  · change RepresentsNatMod 25 25 (W2Z25Z5 3) (eagerNatW2 3)
    have hb : W2Z25Z5 3 = u4Inv ^ 8 * u6Inv ^ 8 := rfl
    rw [hb]
    unfold eagerNatW2
    dsimp only
    exact representsNatMod_mul
      (representsNatMod_powFuel (representsNatMod_vInv25 4 19 14) 20 8 (by decide))
      (representsNatMod_powFuel (representsNatMod_vInv25 6 21 15) 20 8 (by decide))
  · change RepresentsNatMod 25 25 (W2Z25Z5 4) (eagerNatW2 4)
    have hb : W2Z25Z5 4 = 1 := rfl
    rw [hb]
    unfold eagerNatW2
    dsimp only
    exact representsNatMod_one 25 25

private def checkNum25NatAllZero : Bool :=
  let t1 : List (List ℕ) := (List.range 5).map eagerNatP1
  let t2 : List (List ℕ) := (List.range 5).map eagerNatP2
  let tpi : List (List ℕ) := (List.range 5).map (fun b => eagerNatProj25To5 (eagerNatP2 b))
  (List.range 25).all fun x =>
    (List.range 5).all fun y =>
      let x1 := x % 5
      let s1 :=
        (List.range 5).foldr
          (fun b acc => (t1.getD b []).getD ((x1 + b * y) % 5) 0 + acc)
          0
      let s2 :=
        (List.range 5).foldr
          (fun b acc =>
            (5 * (t2.getD b []).getD ((x + 5 * ((b * y) % 5)) % 25) 0 +
              25 - ((tpi.getD b []).getD x1 0) % 25) + acc)
          0
      (uInf5Nat y + s1 + s2) % 25 == 0

private theorem checkNum25NatAllZero_eq_true : checkNum25NatAllZero = true := by
  decide

private theorem twoLevelNumerator_z25z5_eq_mod
    (P1 : ZMod 5 → CycGroupRing 5) (P2 : ZMod 5 → CycGroupRing (5 ^ 2))
    (f1 f2 : ℕ → List ℕ)
    (hf1 : ∀ b : ZMod 5, RepresentsNatMod 5 25 (P1 b) (f1 b.val))
    (hf2 : ∀ b : ZMod 5, RepresentsNatMod 25 25 (P2 b) (f2 b.val))
    (x : ZMod (5 ^ 2)) (y : ZMod 5) :
    (twoLevelNumerator 5 uInf5 P1 P2 (x, y) : ZMod 25) =
      (((uInf5Nat y.val +
        (List.range 5).foldr
          (fun b acc =>
            (((List.range 5).map f1).getD b []).getD ((x.val % 5 + b * y.val) % 5) 0 + acc)
          0 +
        (List.range 5).foldr
          (fun b acc =>
            (5 * (((List.range 5).map f2).getD b []).getD
                ((x.val + 5 * ((b * y.val) % 5)) % 25) 0 +
              25 -
              ((((List.range 5).map (fun b => eagerNatProj25To5 (f2 b))).getD b []).getD
                (x.val % 5) 0) % 25) + acc)
          0 : ℕ)) : ZMod 25) := by
  unfold twoLevelNumerator
  dsimp only
  rw [Int.cast_add, Int.cast_add, Int.cast_sum, Int.cast_sum, Nat.cast_add, Nat.cast_add]
  congr 1
  · congr 1
    · exact uInf5_mod25_eq y
    · rw [natCast_foldr_add, foldr_range_eq_sum_zmod 5]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hf1 b (zmodModP 5 x + b * y)]
      have hidx : (zmodModP 5 x + b * y).val = (x.val % 5 + b.val * y.val) % 5 := by
        rw [zmodModP_eq_natCast_val, ZMod.val_add, ZMod.val_natCast, ZMod.val_mul,
          Nat.add_mod_mod]
      rw [list_map_range_getD 5 f1 [] (ZMod.val_lt b), hidx]
  · rw [natCast_foldr_add, foldr_range_eq_sum_zmod 5]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      hf2 b (x + zmodLiftMulP 5 (b * y)),
      representsNatMod_proj25To5 (hf2 b) (zmodModP 5 x)]
    have hidx2 : (x + zmodLiftMulP 5 (b * y)).val = (x.val + 5 * ((b.val * y.val) % 5)) % 25 := by
      rw [ZMod.val_add, zmodLiftMulP_val, ZMod.val_mul]; rfl
    have hx1_val : (zmodModP 5 x).val = x.val % 5 := by
      rw [zmodModP_eq_natCast_val, ZMod.val_natCast]
    rw [list_map_range_getD 5 f2 [] (ZMod.val_lt b),
      list_map_range_getD 5 (fun b => eagerNatProj25To5 (f2 b)) [] (ZMod.val_lt b),
      hidx2, hx1_val]
    set A := (f2 b.val).getD ((x.val + 5 * ((b.val * y.val) % 5)) % 25) 0
    set B := (eagerNatProj25To5 (f2 b.val)).getD (x.val % 5) 0
    have hle25 : B % 25 ≤ 5 * A + 25 := by
      have := Nat.mod_lt B (by decide : 0 < 25)
      omega
    rw [Nat.cast_sub hle25, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod]

private theorem twoLevelNumerator_z25z5_dvd (g : ZMod (5 ^ 2) × ZMod 5) :
    (25 : ℤ) ∣ twoLevelNumerator 5 uInf5 P1Z25Z5 P2Z25Z5 g := by
  rcases g with ⟨x, y⟩
  change ((25 : ℕ) : ℤ) ∣ twoLevelNumerator 5 uInf5 P1Z25Z5 P2Z25Z5 (x, y)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hall := checkNum25NatAllZero_eq_true
  unfold checkNum25NatAllZero at hall
  dsimp only at hall
  rw [List.all_eq_true] at hall
  have hx := hall x.val (List.mem_range.mpr (ZMod.val_lt x))
  rw [List.all_eq_true] at hx
  have hy := hx y.val (List.mem_range.mpr (ZMod.val_lt y))
  have hmod0 :
      (((uInf5Nat y.val +
        (List.range 5).foldr
          (fun b acc =>
            (((List.range 5).map eagerNatP1).getD b []).getD ((x.val % 5 + b * y.val) % 5) 0 + acc)
          0 +
        (List.range 5).foldr
          (fun b acc =>
            (5 * (((List.range 5).map eagerNatP2).getD b []).getD
                ((x.val + 5 * ((b * y.val) % 5)) % 25) 0 +
              25 -
              ((((List.range 5).map (fun b => eagerNatProj25To5 (eagerNatP2 b))).getD b []).getD
                (x.val % 5) 0) % 25) + acc)
          0 : ℕ)) : ZMod 25) = 0 := by
    rw [← ZMod.natCast_mod, eq_of_beq hy, Nat.cast_zero]
  exact (twoLevelNumerator_z25z5_eq_mod P1Z25Z5 P2Z25Z5 eagerNatP1 eagerNatP2
    representsNatMod_P1Z25Z5 representsNatMod_P2Z25Z5 x y).trans hmod0

private theorem sum_uInf5_eq_zero : ∑ y : ZMod 5, uInf5 y = 0 := by
  decide

private theorem sum_uInf5_fourier_unroll {K : Type*} [CommRing K] (ζ : K) (β : ZMod 5) :
    (∑ y : ZMod 5, (uInf5 y : K) * ζ ^ (β * y).val) =
      (-1 : K) * ζ ^ (β * 1).val + (3 : K) * ζ ^ (β * 2).val +
        (-3 : K) * ζ ^ (β * 3).val + (1 : K) * ζ ^ (β * 4).val := by
  have huniv5 : (Finset.univ : Finset (ZMod 5)) = ({0, 1, 2, 3, 4} : Finset (ZMod 5)) := by decide
  rw [huniv5,
    Finset.sum_insert (by decide : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))),
    Finset.sum_singleton]
  have hu0 : uInf5 0 = 0 := rfl
  have hu1 : uInf5 1 = -1 := rfl
  have hu2 : uInf5 2 = 3 := rfl
  have hu3 : uInf5 3 = -3 := rfl
  have hu4 : uInf5 4 = 1 := rfl
  rw [hu0, hu1, hu2, hu3, hu4]
  push_cast
  ring

private theorem prod_neg_zeta_zmod5 {K : Type*} [CommRing K] (ζ : K) (hζ5 : ζ ^ 5 = 1) :
    (∏ β ∈ Finset.univ.erase (0 : ZMod 5), -(ζ ^ β.val)) = 1 := by
  have hS : Finset.univ.erase (0 : ZMod 5) = ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
  rw [hS,
    Finset.prod_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
    Finset.prod_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
    Finset.prod_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))),
    Finset.prod_singleton]
  have hvals : (1 : ZMod 5).val = 1 ∧ (2 : ZMod 5).val = 2 ∧
      (3 : ZMod 5).val = 3 ∧ (4 : ZMod 5).val = 4 := by decide
  rcases hvals with ⟨hv1, hv2, hv3, hv4⟩
  rw [hv1, hv2, hv3, hv4]
  calc
    -(ζ ^ 1) * (-(ζ ^ 2) * (-(ζ ^ 3) * -(ζ ^ 4))) = (ζ ^ 5) ^ 2 := by ring
    _ = 1 := by rw [hζ5, one_pow]

/-- **Prime-`5` Two-Level Cyclotomic Telescoping Witness Theorem on `ℤ_{25} × ℤ_5`**:
For every `k : ℤ`, there exists `v : ZMod 25 × ZMod 5 → ℤ` satisfying `∑ u, v u = 125 * k`
and `groupDet v = 5^{16} * k`. -/
theorem exists_zmod25_prod_zmod5_telescoping_vec (k : ℤ) :
    ∃ v : ZMod 25 × ZMod 5 → ℤ,
      (∑ u : ZMod 25 × ZMod 5, v u = 125 * k) ∧
      groupDet v = (5 : ℤ) ^ 16 * k := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let v₀ : ZMod (5 ^ 2) × ZMod 5 → ℤ := fun g => twoLevelNumerator 5 uInf5 P1Z25Z5 P2Z25Z5 g / 25
  let v : ZMod (5 ^ 2) × ZMod 5 → ℤ := fun g => v₀ g + k
  let U_k : ZMod 5 → ℤ := fun y => uInf5 y + 25 * k
  have hP1_sum : ∀ b : ZMod 5, ∑ z : ZMod 5, (P1Z25Z5 b).fn z = 0 := by
    intro b
    have hmul : CycGroupRing.evalRingHom (1 : ℤ) (one_pow 5) (P1Z25Z5 b) = 0 := by
      dsimp only [P1Z25Z5]
      rw [map_mul, evalRingHom_oneSubXCyc (by decide : 1 < 5), sub_self, zero_mul]
    dsimp only [CycGroupRing.evalRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hmul
    simpa using hmul
  have hv_mul : ∀ g : ZMod (5 ^ 2) × ZMod 5,
      25 * v g = twoLevelNumerator 5 U_k P1Z25Z5 P2Z25Z5 g := by
    intro g
    have hv0 : 25 * v₀ g = twoLevelNumerator 5 uInf5 P1Z25Z5 P2Z25Z5 g :=
      Int.mul_ediv_cancel' (twoLevelNumerator_z25z5_dvd g)
    dsimp only [v, U_k]
    unfold twoLevelNumerator at hv0 ⊢
    dsimp only at hv0 ⊢
    linarith
  have hsum_Uk : ∑ y : ZMod 5, U_k y = 125 * k := by
    dsimp only [U_k]
    rw [Finset.sum_add_distrib, sum_uInf5_eq_zero, zero_add, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    ring
  have hsum_v : ∑ u : ZMod (5 ^ 2) × ZMod 5, v u = 125 * k := by
    apply mul_left_cancel₀ (by decide : (25 : ℤ) ≠ 0)
    rw [Finset.mul_sum]
    simp_rw [hv_mul]
    rw [sum_twoLevelNumerator 5 U_k P1Z25Z5 hP1_sum P2Z25Z5, hsum_Uk]
    ring
  have hover_field : ∀ {K : Type} [Field K] [CharZero K] {ω : K},
      IsPrimitiveRoot ω (5 ^ 2) →
      ((groupDet v : ℤ) : K) = (((5 : ℤ) ^ 16 * k : ℤ) : K) := by
    intro K _ _ ω hω
    let ζ : K := ω ^ 5
    have hp5 : Nat.Prime 5 := by decide
    have hω25_root : IsPrimitiveRoot ω 25 := hω
    have hω25 : ∀ α : ZMod (5 ^ 2), (ω ^ α.val) ^ 25 = 1 := fun α => by
      rw [← pow_mul, mul_comm, pow_mul, hω25_root.pow_eq_one, one_pow]
    have hζ : IsPrimitiveRoot ζ 5 := hω.pow (by decide) (by decide)
    let χ_v : ZMod (5 ^ 2) × ZMod 5 → K := fun χ =>
      ∑ g : ZMod (5 ^ 2) × ZMod 5, (v g : K) * ω ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val
    obtain ⟨hF_top, hF_mid, hF_vert⟩ :=
      fourier_twoLevelNumerator (p := 5) hω U_k P1Z25Z5 hP1_sum P2Z25Z5
    have h25_ne : (25 : K) ≠ 0 := by norm_num
    have h25_χ : ∀ (α : ZMod (5 ^ 2)) (β : ZMod 5),
        (25 : K) * χ_v (α, β) =
          ∑ g : ZMod (5 ^ 2) × ZMod 5,
            (twoLevelNumerator 5 U_k P1Z25Z5 P2Z25Z5 g : K) *
              ω ^ (α * g.1).val * (ω ^ 5) ^ (β * g.2).val := by
      intro α β
      dsimp only [χ_v, ζ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hg : (25 : K) * (v g : K) = (twoLevelNumerator 5 U_k P1Z25Z5 P2Z25Z5 g : K) := by
        have hc := congrArg (Int.cast : ℤ → K) (hv_mul g)
        push_cast at hc
        exact hc
      rw [← mul_assoc, ← mul_assoc, hg]
    have hχ_00 : χ_v (0, 0) = (5 : K) ^ 3 * (k : K) := by
      apply mul_left_cancel₀ h25_ne
      rw [h25_χ 0 0, hF_vert 0]
      simp only [zero_mul, ZMod.val_zero, pow_zero, mul_one, Nat.cast_ofNat]
      have hsum_K : (∑ y : ZMod 5, (U_k y : K)) = 125 * (k : K) := by
        rw [← Int.cast_sum, hsum_Uk]; push_cast; ring
      rw [hsum_K]; ring
    have hχ_vert : ∀ β ∈ Finset.univ.erase (0 : ZMod 5),
        χ_v (0, β) = -(ζ ^ β.val) * (1 - ζ ^ β.val) ^ 3 := by
      intro β hβ
      have hβ0 : β ≠ 0 := (Finset.mem_erase.mp hβ).1
      apply mul_left_cancel₀ h25_ne
      rw [h25_χ 0 β, hF_vert β]
      simp only [Nat.cast_ofNat]
      change (5 : K) ^ 2 * ∑ y : ZMod 5, (U_k y : K) * ζ ^ (β * y).val = _
      have hU_ev : (∑ y : ZMod 5, (U_k y : K) * ζ ^ (β * y).val) =
          -(ζ ^ β.val) * (1 - ζ ^ β.val) ^ 3 := by
        dsimp only [U_k]
        simp only [Int.cast_add, add_mul]
        rw [Finset.sum_add_distrib]
        have hk0 : (∑ y : ZMod 5, ((25 * k : ℤ) : K) * ζ ^ (β * y).val) = 0 := by
          rw [← Finset.mul_sum, sum_zmod_pow_isPrimitiveRoot hζ β]
          simp [hβ0]
        rw [hk0, add_zero]
        have hζ_mod : ∀ n : ℕ, ζ ^ (n % 5) = ζ ^ n := fun n => by
          conv_rhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        rw [sum_uInf5_fourier_unroll ζ β, mul_one]
        have hp2 : ζ ^ (β * 2).val = (ζ ^ β.val) ^ 2 := by
          rw [show β * (2 : ZMod 5) = β + β by ring, ZMod.val_add, hζ_mod, pow_add]; ring
        have hp3 : ζ ^ (β * 3).val = (ζ ^ β.val) ^ 3 := by
          rw [show β * (3 : ZMod 5) = β * 2 + β by ring, ZMod.val_add, hζ_mod, pow_add, hp2]; ring
        have hp4 : ζ ^ (β * 4).val = (ζ ^ β.val) ^ 4 := by
          rw [show β * (4 : ZMod 5) = β * 3 + β by ring, ZMod.val_add, hζ_mod, pow_add, hp3]; ring
        rw [hp2, hp3, hp4]
        ring
      rw [hU_ev]; norm_num
    have hχ_mid : ∀ (b c : ZMod 5), c ≠ 0 →
        χ_v (zmodLiftMulP 5 c, c * b) =
          (1 - ζ ^ c.val) *
            (CycGroupRing.evalRingHom (ζ ^ c.val)
              (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
              w1Sym5) ^ e1Exp5 b := by
      intro b c hc
      apply mul_left_cancel₀ h25_ne
      rw [h25_χ (zmodLiftMulP 5 c) (c * b), hF_mid c (c * b) hc]
      have hinv : c⁻¹ * (c * b) = b := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [hinv]
      dsimp only [P1Z25Z5]
      rw [map_mul, map_pow, evalRingHom_oneSubXCyc (by decide : 1 < 5)]
      simp only [Nat.cast_ofNat]
      dsimp only [ζ]
      norm_num
    have hχ_top : ∀ (b : ZMod 5) (α : ZMod (5 ^ 2)), zmodModP 5 α ≠ 0 →
        χ_v (α, zmodModP 5 α * b) =
          (1 - ω ^ α.val) *
            CycGroupRing.evalRingHom (ω ^ α.val) (hω25 α) (W2Z25Z5 b) := by
      intro b α hα
      apply mul_left_cancel₀ h25_ne
      rw [h25_χ α (zmodModP 5 α * b), hF_top α (zmodModP 5 α * b) hα]
      have hinv : (zmodModP 5 α)⁻¹ * (zmodModP 5 α * b) = b := by
        rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
      rw [hinv]
      dsimp only [P2Z25Z5]
      rw [map_mul, evalRingHom_oneSubXCyc (by decide : 1 < 25)]
      simp only [Nat.cast_ofNat]
      norm_num
    rw [groupDet_prod_zmod_eq_prod_fourier hω hζ v]
    change (∏ g : ZMod (5 ^ 2) × ZMod 5, χ_v g) = _
    rw [prod_zmod_sq_prod_zmod_strata (p := 5) χ_v, hχ_00]
    have hp_vert : (∏ β ∈ Finset.univ.erase (0 : ZMod 5), χ_v (0, β)) = (5 : K) ^ 3 := by
      rw [Finset.prod_congr rfl hχ_vert, Finset.prod_mul_distrib, Finset.prod_pow,
        prod_one_sub_pow_primitiveRoot hp5 hζ,
        prod_neg_zeta_zmod5 ζ hζ.pow_eq_one, one_mul]
      norm_num
    have hp_mid : (∏ b : ZMod 5, ∏ c ∈ Finset.univ.erase (0 : ZMod 5),
        χ_v (zmodLiftMulP 5 c, c * b)) = (5 : K) ^ 5 := by
      have hinner : ∀ b : ZMod 5,
          (∏ c ∈ Finset.univ.erase (0 : ZMod 5), χ_v (zmodLiftMulP 5 c, c * b)) = (5 : K) := by
        intro b
        rw [Finset.prod_congr rfl (fun c hc => hχ_mid b c (Finset.mem_erase.mp hc).1),
          Finset.prod_mul_distrib, Finset.prod_pow,
          prod_one_sub_pow_primitiveRoot hp5 hζ, prod_evalRingHom_w1Sym5_eq_one hζ,
          one_pow, mul_one]
        norm_num
      simp_rw [hinner]
      rw [Finset.prod_const, Finset.card_univ, ZMod.card]
    have hp_top : (∏ b : ZMod 5,
        ∏ α ∈ Finset.univ.filter (fun α : ZMod (5 ^ 2) => zmodModP 5 α ≠ 0),
          χ_v (α, zmodModP 5 α * b)) = (5 : K) ^ 5 := by
      have hinner : ∀ b : ZMod 5,
          (∏ α ∈ Finset.univ.filter (fun α : ZMod (5 ^ 2) => zmodModP 5 α ≠ 0),
            χ_v (α, zmodModP 5 α * b)) = (5 : K) := by
        intro b
        have htop25 :
            (∏ α ∈ Finset.univ.filter (fun α : ZMod (5 ^ 2) => zmodModP 5 α ≠ 0),
              CycGroupRing.evalRingHom (ω ^ α.val) (hω25 α) (W2Z25Z5 b)) = 1 :=
          prod_eval_W2Z25Z5_eq_one hω25_root b
        rw [Finset.prod_congr rfl (fun α hα => hχ_top b α (Finset.mem_filter.mp hα).2),
          Finset.prod_mul_distrib, prod_one_sub_pow_top (p := 5) hω, htop25, mul_one]
        norm_num
      simp_rw [hinner]
      rw [Finset.prod_const, Finset.card_univ, ZMod.card]
    rw [hp_vert, hp_mid, hp_top, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  have hdet_v : groupDet v = (5 : ℤ) ^ 16 * k := by
    obtain ⟨ω, hω⟩ := exists_charZero_primitiveRoot_pos (5 ^ 2) (by decide)
    exact Int.cast_injective (hover_field hω)
  exact ⟨v, hsum_v, hdet_v⟩

end TruthMines.MixedAbelianGroupDeterminants
