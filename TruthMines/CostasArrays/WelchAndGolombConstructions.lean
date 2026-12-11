import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import TruthMines.CostasArrays.Defs

/-!
# Welch and Golomb–Lempel Finite-Field Constructions of Costas Arrays

This module proves in general finite-field algebra the infinite families of Costas arrays
discovered by Welch, Lempel, and Golomb (Golomb 1984; Golomb and Taylor 1984):

1. **Exponential Welch Theorem (`welchExponential_isCostasPermutation`)**: For every prime `p ≥ 3`,
   every generator `g : (ZMod p)ˣ` (`orderOf g = p - 1`), and every shift `c : ℕ`, the exponential
   map on `Fin (p - 1)` is a Costas permutation of order `p - 1` satisfying single periodicity and
   anti-reflective symmetry `(f i).val + (f (i + (p - 1)/2)).val = p - 2` (0-indexed).
2. **Unconditional Prime Welch Orders (`exists_costasPermutation_prime_sub_one`,
   `exists_costasPermutation_prime_sub_two`, `exists_costasPermutation_prime_sub_three_of_two_prim`)**:
   Every prime `p` admits a Costas array of order `p - 1`; every odd prime `p ≥ 3` admits a Costas
   array of order `p - 2` ($W_2$); and every prime `p ≥ 5` for which `2` is a primitive root modulo
   `p` admits a Costas array of order `p - 3` ($W_3$).
3. **General Golomb–Lempel Finite-Field Criterion and Prime-Power Existence
   (`isCostasPermutation_of_golombRelation`, `exists_symmetric_costasPermutation_card_sub_two`,
   `exists_costasPermutation_prime_pow_sub_two`, `exists_golomb_sub_three_of_sum_one`)**: Over any
   field `K`, any map `f : Fin m → Fin m` satisfying `a ^ (f(i) + 1) + b ^ (i + 1) = 1` with
   `a^d ≠ 1` and `b^d ≠ 1` for `1 ≤ d ≤ m` is a Costas permutation. Using `IsCyclic Kˣ` and
   `GaloisField p r`, every prime power `q = p^r ≥ 3` unconditionally yields a symmetric
   Lempel–Golomb Costas array of order `q - 2` ($G_2$), and any pair of primitive roots summing to
   `1` yields an array of order `q - 3` ($G_3$).
-/

namespace TruthMines.CostasArrays

set_option autoImplicit false
set_option relaxedAutoImplicit false

private theorem isCostasPermutation_finCast {m n : ℕ} (h : m = n)
    {f : Fin n → Fin n} (hf : IsCostasPermutation f) :
    IsCostasPermutation (fun i : Fin m => Fin.cast h.symm (f (Fin.cast h i))) := by
  subst h
  exact hf

private theorem pow_eq_pow_imp_eq_of_lt_orderOf {G : Type*} [Group G]
    {g : G} {a b : ℕ} (ha : a < orderOf g) (hb : b < orderOf g)
    (heq : g ^ a = g ^ b) : a = b := by
  rcases le_total a b with hab | hba
  · by_contra hne
    have hpos : 0 < b - a := Nat.sub_pos_of_lt (lt_of_le_of_ne hab hne)
    have hlt : b - a < orderOf g := by omega
    have hpow : g ^ (b - a) = 1 := by
      have h1 : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab, mul_one, heq]
      exact mul_left_cancel h1
    have hle : orderOf g ≤ b - a := orderOf_le_of_pow_eq_one hpos hpow
    omega
  · by_contra hne
    have hpos : 0 < a - b := Nat.sub_pos_of_lt (lt_of_le_of_ne hba (Ne.symm hne))
    have hlt : a - b < orderOf g := by omega
    have hpow : g ^ (a - b) = 1 := by
      have h1 : g ^ b * g ^ (a - b) = g ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hba, mul_one, heq]
      exact mul_left_cancel h1
    have hle : orderOf g ≤ a - b := orderOf_le_of_pow_eq_one hpos hpow
    omega

private theorem pow_ne_one_of_pos_of_lt_orderOf {G : Type*} [Group G]
    {g : G} {d : ℕ} (hd0 : 0 < d) (hd : d < orderOf g) : g ^ d ≠ 1 := by
  intro h1
  have hle := orderOf_le_of_pow_eq_one hd0 h1
  omega

/-- Zero-indexed Exponential Welch map `W_1^exp(p, g, c)` on `Fin (p - 1)`:
`i ↦ (g^(i + c) mod p) - 1`. -/
def welchExponentialMap (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (g : (ZMod p)ˣ) (c : ℕ) (i : Fin (p - 1)) : Fin (p - 1) :=
  let v : ZMod p := ((g ^ (i.val + c) : (ZMod p)ˣ) : ZMod p)
  have hv_ne : v ≠ 0 := Units.ne_zero (g ^ (i.val + c))
  have hv_pos : 1 ≤ v.val := by
    have h0 : v.val ≠ 0 := fun h => hv_ne ((ZMod.val_eq_zero v).mp h)
    omega
  have hv_lt : v.val < p := v.val_lt
  ⟨v.val - 1, by omega⟩

private theorem welchExponentialMap_cast_add_one (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (g : (ZMod p)ˣ) (c : ℕ) (i : Fin (p - 1)) :
    (((welchExponentialMap p hp g c i).val : ZMod p) + 1) =
      ((g ^ (i.val + c) : (ZMod p)ˣ) : ZMod p) := by
  unfold welchExponentialMap
  dsimp only
  set v : ZMod p := ((g ^ (i.val + c) : (ZMod p)ˣ) : ZMod p)
  have hv_ne : v ≠ 0 := Units.ne_zero (g ^ (i.val + c))
  have hv_pos : 1 ≤ v.val := by
    have h0 : v.val ≠ 0 := fun h => hv_ne ((ZMod.val_eq_zero v).mp h)
    omega
  have hadd : ((v.val - 1 : ℕ) : ZMod p) + 1 = ((v.val - 1 + 1 : ℕ) : ZMod p) := by
    push_cast
    ring
  rw [hadd, Nat.sub_add_cancel hv_pos, ZMod.natCast_zmod_val]

/-- **Exponential Welch Construction Theorem (`W_1^exp`)**: for every prime `p ≥ 3`, every
primitive root `g : (ZMod p)ˣ` (`orderOf g = p - 1`), and every shift `c : ℕ`,
`welchExponentialMap p hp g c` is a Costas permutation of order `p - 1`. -/
theorem welchExponential_isCostasPermutation (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) (c : ℕ) :
    IsCostasPermutation (welchExponentialMap p hp g c) := by
  set f := welchExponentialMap p hp g c
  have hpow_inj : ∀ a b : Fin (p - 1), g ^ (a.val + c) = g ^ (b.val + c) → a = b := by
    intro a b hab
    have hmul : g ^ a.val * g ^ c = g ^ b.val * g ^ c := by
      simpa [pow_add] using hab
    have hga : g ^ a.val = g ^ b.val := mul_right_cancel hmul
    have ha_lt : a.val < orderOf g := by rw [hg]; exact a.isLt
    have hb_lt : b.val < orderOf g := by rw [hg]; exact b.isLt
    exact Fin.ext (pow_eq_pow_imp_eq_of_lt_orderOf ha_lt hb_lt hga)
  have hinj : Function.Injective f := by
    intro a b hab
    have hcast : ((f a).val : ZMod p) + 1 = ((f b).val : ZMod p) + 1 := by
      rw [hab]
    rw [welchExponentialMap_cast_add_one, welchExponentialMap_cast_add_one] at hcast
    exact hpow_inj a b (Units.ext hcast)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
  refine ⟨hbij, fun i j k hik hjk hk hdy => ?_⟩
  have hcastZ := congrArg (Int.cast : ℤ → ZMod p) hdy
  push_cast at hcastZ
  let i₀ : Fin (p - 1) := ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩
  let i₁ : Fin (p - 1) := ⟨i + k, hik⟩
  let j₀ : Fin (p - 1) := ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩
  let j₁ : Fin (p - 1) := ⟨j + k, hjk⟩
  have hc₀ := welchExponentialMap_cast_add_one p hp g c i₀
  have hc₁ := welchExponentialMap_cast_add_one p hp g c i₁
  have hd₀ := welchExponentialMap_cast_add_one p hp g c j₀
  have hd₁ := welchExponentialMap_cast_add_one p hp g c j₁
  have hdiff_zmod :
      (((g ^ (i₁.val + c) : (ZMod p)ˣ) : ZMod p) -
        ((g ^ (i₀.val + c) : (ZMod p)ˣ) : ZMod p)) =
      (((g ^ (j₁.val + c) : (ZMod p)ˣ) : ZMod p) -
        ((g ^ (j₀.val + c) : (ZMod p)ˣ) : ZMod p)) := by
    rw [← hc₁, ← hc₀, ← hd₁, ← hd₀]
    dsimp [f, i₀, i₁, j₀, j₁] at hcastZ ⊢
    linear_combination hcastZ
  simp only [Units.val_pow_eq_pow_val, i₀, i₁, j₀, j₁] at hdiff_zmod
  have hexp₁ : i + k + c = (i + c) + k := by omega
  have hexp₂ : j + k + c = (j + c) + k := by omega
  rw [hexp₁, hexp₂, pow_add, pow_add] at hdiff_zmod
  have hfac :
      (((g : ZMod p) ^ k - 1) *
        ((g : ZMod p) ^ (i + c) - (g : ZMod p) ^ (j + c))) = 0 := by
    linear_combination hdiff_zmod
  rcases mul_eq_zero.mp hfac with hgk | hgij
  · exfalso
    have hk_lt : k < orderOf g := by rw [hg]; omega
    have hgk_unit : g ^ k = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact sub_eq_zero.mp hgk)
    exact pow_ne_one_of_pos_of_lt_orderOf hk hk_lt hgk_unit
  · have hg_eq : g ^ (i₀.val + c) = g ^ (j₀.val + c) := Units.ext (by
      simp only [Units.val_pow_eq_pow_val, i₀, j₀]
      exact sub_eq_zero.mp hgij)
    exact congrArg Fin.val (hpow_inj i₀ j₀ hg_eq)

/-- Anti-reflective symmetry of Exponential Welch arrays: for every odd prime `p ≥ 3` and
`i < (p - 1) / 2`, `(f i).val + (f (i + (p - 1) / 2)).val = p - 2` (0-indexed, i.e.,
`f(i) + f(i + (p-1)/2) = p` in 1-indexed notation). -/
theorem welchExponential_antiReflective (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) (c : ℕ)
    {i : ℕ} (hi : i < (p - 1) / 2) :
    let hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have hi1 : i < p - 1 := by omega
    have hi2 : i + (p - 1) / 2 < p - 1 := by
      rcases hp_odd with ⟨m, rfl⟩
      omega
    (welchExponentialMap p hp g c ⟨i, hi1⟩).val +
      (welchExponentialMap p hp g c ⟨i + (p - 1) / 2, hi2⟩).val = p - 2 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have htwo_half : 2 * ((p - 1) / 2) = p - 1 := by
    rcases hp_odd with ⟨m, hm⟩
    omega
  have hi1 : i < p - 1 := by omega
  have hi2 : i + (p - 1) / 2 < p - 1 := by omega
  have hhalf_pos : 0 < (p - 1) / 2 := by omega
  have hhalf_lt : (p - 1) / 2 < orderOf g := by rw [hg]; omega
  have hsq : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, htwo_half, ← hg, pow_orderOf_eq_one,
      Units.val_one]
  have hne_one : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
    intro h1
    exact pow_ne_one_of_pos_of_lt_orderOf hhalf_pos hhalf_lt (Units.ext h1)
  have hhalf_neg_one : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) = -1 :=
    (sq_eq_one_iff.mp hsq).resolve_left hne_one
  set v₁ : ZMod p := ((g ^ (i + c) : (ZMod p)ˣ) : ZMod p)
  set v₂ : ZMod p := ((g ^ (i + (p - 1) / 2 + c) : (ZMod p)ˣ) : ZMod p)
  have hv₂_eq : v₂ = -v₁ := by
    dsimp [v₁, v₂]
    have hexp : i + (p - 1) / 2 + c = (i + c) + (p - 1) / 2 := by omega
    rw [hexp, pow_add, ← Units.val_pow_eq_pow_val g ((p - 1) / 2), hhalf_neg_one]
    ring
  have hv₁_ne : v₁ ≠ 0 := Units.ne_zero _
  have hv₁_pos : 1 ≤ v₁.val := by
    have h0 : v₁.val ≠ 0 := fun h => hv₁_ne ((ZMod.val_eq_zero v₁).mp h)
    omega
  have hv₂_val : v₂.val = p - v₁.val := by
    simp [hv₂_eq, ZMod.neg_val, hv₁_ne]
  have hv₁_lt : v₁.val < p := v₁.val_lt
  dsimp [welchExponentialMap]
  change (v₁.val - 1) + (v₂.val - 1) = p - 2
  omega

/-- Every finite field `K` admits a multiplicative generator `g : Kˣ` of order
`Fintype.card K - 1`. -/
theorem exists_multiplicative_generator (K : Type*) [Field K] [Fintype K] :
    ∃ g : Kˣ, orderOf g = Fintype.card K - 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]

/-- **Unconditional Welch Existence (`p - 1`)**: for every prime `p`, there exists a Costas
permutation of order `p - 1`. -/
theorem exists_costasPermutation_prime_sub_one {p : ℕ} (hp : Nat.Prime p) :
    ∃ f : Fin (p - 1) → Fin (p - 1), IsCostasPermutation f := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨id, ⟨Function.bijective_id, fun i j k hik _ hk _ => by omega⟩⟩
  · have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      omega
    obtain ⟨g, hg⟩ := exists_multiplicative_generator (ZMod p)
    rw [ZMod.card p] at hg
    exact ⟨welchExponentialMap p hp3 g 0, welchExponential_isCostasPermutation p hp3 g hg 0⟩

/-- **Unconditional Welch `W_2` Existence (`p - 2`)**: for every odd prime `p ≥ 3`, there exists a
Costas permutation of order `p - 2`. -/
theorem exists_costasPermutation_prime_sub_two {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ∃ f : Fin (p - 2) → Fin (p - 2), IsCostasPermutation f := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_multiplicative_generator (ZMod p)
  rw [ZMod.card p] at hg
  have hcostas := welchExponential_isCostasPermutation p hp3 g hg 0
  have heq : p - 2 + 1 = p - 1 := by omega
  have hf0_costas := isCostasPermutation_finCast heq hcostas
  have hcorner : ((Fin.cast heq.symm (welchExponentialMap p hp3 g 0 (Fin.cast heq 0)))).val = 0 := by
    have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    simp [welchExponentialMap, hval1]
  exact ⟨_, isCostasPermutation_dropTopLeftCorner hf0_costas hcorner⟩

/-- **Welch `W_3` Existence (`p - 3`)**: for every prime `p ≥ 5` such that `2` is a primitive root
modulo `p`, there exists a Costas permutation of order `p - 3`. -/
theorem exists_costasPermutation_prime_sub_three_of_two_prim {p : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (g : (ZMod p)ˣ) (hg2 : (g : ZMod p) = 2) (hg : orderOf g = p - 1) :
    ∃ f : Fin (p - 3) → Fin (p - 3), IsCostasPermutation f := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  have hcostas := welchExponential_isCostasPermutation p hp3 g hg 0
  have heq1 : p - 2 + 1 = p - 1 := by omega
  let f1 : Fin (p - 2 + 1) → Fin (p - 2 + 1) :=
    fun i => Fin.cast heq1.symm (welchExponentialMap p hp3 g 0 (Fin.cast heq1 i))
  have hf1_costas : IsCostasPermutation f1 := isCostasPermutation_finCast heq1 hcostas
  have hc1 : (f1 0).val = 0 := by
    have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    simp [f1, welchExponentialMap, hval1]
  have hgDrop_costas := isCostasPermutation_dropTopLeftCorner hf1_costas hc1
  have heq2 : p - 3 + 1 = p - 2 := by omega
  have hf2_costas := isCostasPermutation_finCast heq2 hgDrop_costas
  have hc2 :
      ((Fin.cast heq2.symm
        ((fun i : Fin (p - 2) =>
          (⟨(f1 i.succ).val - 1, by
            have hlt : (f1 i.succ).val < p - 2 + 1 := (f1 i.succ).isLt
            have hne : f1 i.succ ≠ f1 0 := fun h => Fin.succ_ne_zero i (hf1_costas.1.1 h)
            have hval_ne : (f1 i.succ).val ≠ 0 := fun h => hne (Fin.ext (by omega))
            omega⟩ : Fin (p - 2)))
          (Fin.cast heq2 0)))).val = 0 := by
    have h2lt : 2 < p := by omega
    have h2val : (2 : ZMod p).val = 2 := ZMod.val_natCast_of_lt h2lt
    have hf1_one : (f1 ⟨1, by omega⟩).val = 1 := by
      dsimp [f1, welchExponentialMap]
      simp [hg2, h2val]
    have hsucc : (Fin.cast heq2 0).succ = (⟨1, by omega⟩ : Fin (p - 2 + 1)) :=
      Fin.ext rfl
    simp [hsucc, hf1_one]
  exact ⟨_, isCostasPermutation_dropTopLeftCorner hf2_costas hc2⟩

/-- **General Algebraic Golomb Criterion (`G_2`)**: over *any* field `K`, if `a, b ∈ K` satisfy
`a^d ≠ 1` and `b^d ≠ 1` for all `1 ≤ d ≤ m` (with `a ≠ 0`, `b ≠ 0`) and `f : Fin m → Fin m` obeys
`a^(f(i) + 1) + b^(i + 1) = 1` for all `i`, then `f` is a Costas permutation of order `m`. -/
theorem isCostasPermutation_of_golombRelation {K : Type*} [Field K]
    {m : ℕ} {f : Fin m → Fin m} {a b : K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha_ord : ∀ d : ℕ, 0 < d → d ≤ m → a ^ d ≠ 1)
    (hb_ord : ∀ d : ℕ, 0 < d → d ≤ m → b ^ d ≠ 1)
    (hrel : ∀ i : Fin m, a ^ ((f i).val + 1) + b ^ (i.val + 1) = 1) :
    IsCostasPermutation f := by
  have hb_inj : ∀ i j : Fin m, b ^ (i.val + 1) = b ^ (j.val + 1) → i = j := by
    intro i j hbij_pow
    rcases le_total i.val j.val with hij | hji
    · by_contra hne
      have hd_pos : 0 < j.val - i.val :=
        Nat.sub_pos_of_lt (lt_of_le_of_ne hij (fun h => hne (Fin.ext h)))
      have hd_le : j.val - i.val ≤ m := by omega
      have hpow1 : b ^ (j.val - i.val) = 1 := by
        have hmul : b ^ (i.val + 1) * b ^ (j.val - i.val) = b ^ (i.val + 1) * 1 := by
          rw [← pow_add, mul_one]
          have hexp : i.val + 1 + (j.val - i.val) = j.val + 1 := by omega
          rw [hexp, hbij_pow]
        exact mul_left_cancel₀ (pow_ne_zero _ hb0) hmul
      exact hb_ord (j.val - i.val) hd_pos hd_le hpow1
    · by_contra hne
      have hd_pos : 0 < i.val - j.val :=
        Nat.sub_pos_of_lt (lt_of_le_of_ne hji (fun h => hne (Fin.ext h.symm)))
      have hd_le : i.val - j.val ≤ m := by omega
      have hpow1 : b ^ (i.val - j.val) = 1 := by
        have hmul : b ^ (j.val + 1) * b ^ (i.val - j.val) = b ^ (j.val + 1) * 1 := by
          rw [← pow_add, mul_one]
          have hexp : j.val + 1 + (i.val - j.val) = i.val + 1 := by omega
          rw [hexp, hbij_pow]
        exact mul_left_cancel₀ (pow_ne_zero _ hb0) hmul
      exact hb_ord (i.val - j.val) hd_pos hd_le hpow1
  have hinj : Function.Injective f := by
    intro i j hfij
    have hi := hrel i
    have hj := hrel j
    rw [hfij] at hi
    have hbeq : b ^ (i.val + 1) = b ^ (j.val + 1) := by linear_combination hi - hj
    exact hb_inj i j hbeq
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
  have _ := ha0
  have _ := ha_ord
  refine ⟨hbij, fun i j k hik hjk hk hdy => ?_⟩
  let i₀ : Fin m := ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩
  let i₁ : Fin m := ⟨i + k, hik⟩
  let j₀ : Fin m := ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩
  let j₁ : Fin m := ⟨j + k, hjk⟩
  have hexp_eq :
      ((f i₁).val + 1) + ((f j₀).val + 1) = ((f j₁).val + 1) + ((f i₀).val + 1) := by
    dsimp [i₀, i₁, j₀, j₁] at hdy ⊢
    omega
  have ha_prod :
      a ^ ((f i₁).val + 1) * a ^ ((f j₀).val + 1) =
        a ^ ((f j₁).val + 1) * a ^ ((f i₀).val + 1) := by
    rw [← pow_add, ← pow_add, hexp_eq]
  have hr_i₀ : a ^ ((f i₀).val + 1) = 1 - b ^ (i + 1) := by
    have h := hrel i₀; dsimp [i₀] at h; linear_combination h
  have hr_i₁ : a ^ ((f i₁).val + 1) = 1 - b ^ (i + 1) * b ^ k := by
    have h := hrel i₁; dsimp [i₁] at h
    have he : i + k + 1 = (i + 1) + k := by omega
    rw [he, pow_add] at h; linear_combination h
  have hr_j₀ : a ^ ((f j₀).val + 1) = 1 - b ^ (j + 1) := by
    have h := hrel j₀; dsimp [j₀] at h; linear_combination h
  have hr_j₁ : a ^ ((f j₁).val + 1) = 1 - b ^ (j + 1) * b ^ k := by
    have h := hrel j₁; dsimp [j₁] at h
    have he : j + k + 1 = (j + 1) + k := by omega
    rw [he, pow_add] at h; linear_combination h
  rw [hr_i₁, hr_j₀, hr_j₁, hr_i₀] at ha_prod
  have hfac : (b ^ k - 1) * (b ^ (j + 1) - b ^ (i + 1)) = 0 := by
    linear_combination ha_prod
  rcases mul_eq_zero.mp hfac with hbk | hbij_eq
  · exfalso
    exact hb_ord k hk (by omega) (sub_eq_zero.mp hbk)
  · exact congrArg Fin.val (hb_inj i₀ j₀ (sub_eq_zero.mp hbij_eq).symm)

/-- **General Golomb `G_2` Construction over Arbitrary Finite Fields**: for every finite field `K`
with `3 ≤ Fintype.card K` and any two multiplicative generators `α, β : Kˣ` of order
`Fintype.card K - 1`, there exists a Costas permutation `f` of order `Fintype.card K - 2` satisfying
`(α : K) ^ (f(i) + 1) + (β : K) ^ (i + 1) = 1` for all `i`. -/
theorem exists_golomb_costasPermutation_of_generators
    (K : Type*) [Field K] [Fintype K] (hcard : 3 ≤ Fintype.card K)
    (α β : Kˣ) (hα : orderOf α = Fintype.card K - 1) (hβ : orderOf β = Fintype.card K - 1) :
    ∃ f : Fin (Fintype.card K - 2) → Fin (Fintype.card K - 2),
      (∀ i : Fin (Fintype.card K - 2),
        (α : K) ^ ((f i).val + 1) + (β : K) ^ (i.val + 1) = 1) ∧
      IsCostasPermutation f := by
  classical
  set q := Fintype.card K
  let powMap : Fin (q - 1) → Kˣ := fun t => α ^ t.val
  have hpow_inj : Function.Injective powMap := by
    intro s t hst
    exact Fin.ext (pow_eq_pow_imp_eq_of_lt_orderOf
      (by rw [hα]; exact s.isLt) (by rw [hα]; exact t.isLt) hst)
  have hpow_bij : Function.Bijective powMap :=
    (Fintype.bijective_iff_injective_and_card powMap).mpr
      ⟨hpow_inj, by rw [Fintype.card_fin, Fintype.card_units]⟩
  have hexists_y : ∀ i : Fin (q - 2),
      ∃ y : Fin (q - 2), (α : K) ^ (y.val + 1) + (β : K) ^ (i.val + 1) = 1 := by
    intro i
    have hbi_ne_one : (β : K) ^ (i.val + 1) ≠ 1 := by
      intro h1
      have hu : β ^ (i.val + 1) = 1 := Units.ext (by simpa using h1)
      exact pow_ne_one_of_pos_of_lt_orderOf (by omega) (by rw [hβ]; omega) hu
    have h1m_ne_zero : (1 : K) - (β : K) ^ (i.val + 1) ≠ 0 := sub_ne_zero.mpr hbi_ne_one.symm
    let u : Kˣ := Units.mk0 (1 - (β : K) ^ (i.val + 1)) h1m_ne_zero
    obtain ⟨t, ht⟩ := hpow_bij.2 u
    have ht_ne_zero : t.val ≠ 0 := by
      intro ht0
      have hu1 : (u : K) = 1 := by
        have h1 : powMap t = 1 := by dsimp [powMap]; rw [ht0, pow_zero]
        rw [← ht, h1, Units.val_one]
      have hb0 : (β : K) ^ (i.val + 1) = 0 := by
        dsimp [u] at hu1
        linear_combination -hu1
      exact pow_ne_zero (i.val + 1) (Units.ne_zero β) hb0
    have hy_lt : t.val - 1 < q - 2 := by
      have hlt := t.isLt
      omega
    refine ⟨⟨t.val - 1, hy_lt⟩, ?_⟩
    have hsub1 : t.val - 1 + 1 = t.val := by omega
    have hval := congrArg (fun x : Kˣ => (x : K)) ht
    dsimp [powMap, u] at hval ⊢
    rw [hsub1, hval]
    ring
  choose f hf using hexists_y
  refine ⟨f, hf, isCostasPermutation_of_golombRelation
    (Units.ne_zero α) (Units.ne_zero β)
    (fun d hd0 hdm => fun h1 =>
      pow_ne_one_of_pos_of_lt_orderOf hd0 (by rw [hα]; omega) (Units.ext (by simpa using h1)))
    (fun d hd0 hdm => fun h1 =>
      pow_ne_one_of_pos_of_lt_orderOf hd0 (by rw [hβ]; omega) (Units.ext (by simpa using h1)))
    hf⟩

/-- **Lempel's Symmetric Costas Construction**: every finite field `K` of cardinality `q ≥ 3`
admits a *symmetric* (involutive, `f (f i) = i`) Costas permutation of order `q - 2`. -/
theorem exists_symmetric_costasPermutation_card_sub_two
    (K : Type*) [Field K] [Fintype K] (hcard : 3 ≤ Fintype.card K) :
    ∃ f : Fin (Fintype.card K - 2) → Fin (Fintype.card K - 2),
      IsCostasPermutation f ∧ ∀ i, f (f i) = i := by
  obtain ⟨α, hα⟩ := exists_multiplicative_generator K
  obtain ⟨f, hf, hcostas⟩ := exists_golomb_costasPermutation_of_generators K hcard α α hα hα
  refine ⟨f, hcostas, fun i => ?_⟩
  have h1 := hf i
  have h2 := hf (f i)
  have hpow : (α : K) ^ ((f (f i)).val + 1) = (α : K) ^ (i.val + 1) := by
    linear_combination h2 - h1
  have hu : α ^ ((f (f i)).val + 1) = α ^ (i.val + 1) := Units.ext (by simpa using hpow)
  have heq := pow_eq_pow_imp_eq_of_lt_orderOf
    (by rw [hα]; omega) (by rw [hα]; omega) hu
  exact Fin.ext (by omega)

/-- **Unconditional Prime-Power Golomb–Lempel Existence (`p^r - 2`)**: for every prime `p` and
exponent `r ≥ 1` with `3 ≤ p ^ r`, there exists a symmetric Costas permutation of order
`p ^ r - 2`. -/
theorem exists_costasPermutation_prime_pow_sub_two {p r : ℕ}
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hpr : 3 ≤ p ^ r) :
    ∃ f : Fin (p ^ r - 2) → Fin (p ^ r - 2),
      IsCostasPermutation f ∧ ∀ i, f (f i) = i := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcard_eq : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r (by omega)
  have hcard : 3 ≤ Fintype.card (GaloisField p r) := by rw [hcard_eq]; exact hpr
  obtain ⟨f, hf_costas, hf_symm⟩ :=
    exists_symmetric_costasPermutation_card_sub_two (GaloisField p r) hcard
  have hlen : p ^ r - 2 = Fintype.card (GaloisField p r) - 2 := by rw [hcard_eq]
  refine ⟨fun i => Fin.cast hlen.symm (f (Fin.cast hlen i)),
    isCostasPermutation_finCast hlen hf_costas, fun i => ?_⟩
  ext
  simpa using congrArg Fin.val (hf_symm (Fin.cast hlen i))

/-- **Golomb `G_3` Construction (`q - 3`)**: over any finite field `K` with `4 ≤ Fintype.card K`, if
two multiplicative generators `α, β : Kˣ` satisfy `(α : K) + (β : K) = 1`, there exists a Costas
permutation of order `Fintype.card K - 3`. -/
theorem exists_golomb_sub_three_of_sum_one
    (K : Type*) [Field K] [Fintype K] (hcard : 4 ≤ Fintype.card K)
    (α β : Kˣ) (hα : orderOf α = Fintype.card K - 1) (hβ : orderOf β = Fintype.card K - 1)
    (hsum : (α : K) + (β : K) = 1) :
    ∃ f : Fin (Fintype.card K - 3) → Fin (Fintype.card K - 3), IsCostasPermutation f := by
  obtain ⟨g, hrel, hcostas⟩ :=
    exists_golomb_costasPermutation_of_generators K (by omega) α β hα hβ
  set m := Fintype.card K - 3
  have hm : m + 1 = Fintype.card K - 2 := by omega
  let gCast : Fin (m + 1) → Fin (m + 1) :=
    fun i => Fin.cast hm.symm (g (Fin.cast hm i))
  have hgCast_costas : IsCostasPermutation gCast := isCostasPermutation_finCast hm hcostas
  have hcorner : (gCast 0).val = 0 := by
    have hr0 := hrel ⟨0, by omega⟩
    dsimp at hr0
    rw [pow_one] at hr0
    have hapow : (α : K) ^ ((g ⟨0, by omega⟩).val + 1) = (α : K) ^ 1 := by
      rw [pow_one]; linear_combination hr0 - hsum
    have hu : α ^ ((g ⟨0, by omega⟩).val + 1) = α ^ 1 := Units.ext (by simpa using hapow)
    have heq := pow_eq_pow_imp_eq_of_lt_orderOf (by rw [hα]; omega) (by rw [hα]; omega) hu
    have h0eq : Fin.cast hm 0 = (⟨0, by omega⟩ : Fin (Fintype.card K - 2)) := Fin.ext rfl
    have hg0 : (g ⟨0, by omega⟩).val = 0 := by omega
    dsimp [gCast]
    rw [h0eq]
    exact hg0
  exact ⟨_, isCostasPermutation_dropTopLeftCorner hgCast_costas hcorner⟩

end TruthMines.CostasArrays
