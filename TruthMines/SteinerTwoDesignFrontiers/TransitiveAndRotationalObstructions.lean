import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import TruthMines.SteinerTwoDesignFrontiers.SteinerDesignFoundations

/-!
# Group-Theoretic Obstructions for Point-Regular and One-Rotational Open Steiner Two-Designs

Establishes four general, representation-independent finite-group obstructions for point-regular
and one-rotational Steiner two-designs `S(2, k, v)`, and derives unconditional all-group
impossibility theorems across landmark undecided orders from C. J. Colbourn and J. H. Dinitz
(eds.), *Handbook of Combinatorial Designs*, 2nd ed., Tables II.3.4 and II.3.5:

1. **Central Involution Subgroup Obstruction (`central_involution_point_regular_dvd`,
   `central_involution_one_rotational_dvd`)**:
   * In any point-regular `S(2, k, |G|)` over a group `G` possessing a central involution
     `z ∈ Z(G)`, the unique block containing `{1, z}` is a subgroup of `G` of order `k`, forcing
     `k ∣ |G|`. In particular, no group of cardinality `2 ^ n` (`n ≥ 1`) admits a point-regular
     `S(2, 6, 2 ^ n)`, ruling out all `56,092` groups of order `256` for open `S(2, 6, 256)`.
   * For even `k`, the same divisibility `k ∣ |G|` holds for every one-rotational
     `S(2, k, |G| + 1)` over any group `G` possessing a central involution, ruling out all
     even-order abelian groups whenever `¬ (k ∣ (v - 1))`.

2. **Involution Triple-Partition and Sylow-Two Obstruction
   (`three_dvd_card_involutions_of_steiner_six_gcd_two`,
   `no_steiner_six_of_card_twice_odd_not_three_dvd`)**:
   * Whenever `gcd(6, |G|) = 2`, any point-regular `S(2, 6, |G|)` or one-rotational
     `S(2, 6, |G| + 1)` partitions the involutions of `G` into `G`-orbit fibers of exact size `3`,
     forcing `3 ∣ #{w ∈ G : w ≠ 1 ∧ w² = 1}`.
   * When `|G| = 2 * m` with `m` odd, the involutions of `G` biject with `Sylow 2 G`, whose
     cardinality divides `m`. Whenever `3 ∤ m`, no point-regular `S(2, 6, 2 * m)` (including open
     `S(2, 6, 166)`, `S(2, 6, 286)`, `S(2, 6, 346)`, `S(2, 6, 406)`, `S(2, 6, 646)`) and no
     one-rotational `S(2, 6, 2 * m + 1)` (including open `S(2, 6, 51)`, `S(2, 6, 231)`,
     `S(2, 6, 351)`, `S(2, 6, 411)`, `S(2, 6, 471)`, `S(2, 6, 591)`, `S(2, 6, 651)`,
     `S(2, 6, 771)`) exists over any group `G` of order `2 * m`.

3. **Normal-Stabilizer Coset Obstruction and Unified Sylow-Three Cascade
   (`normal_blockStabilizer_card_eq_one_or_card`,
   `no_point_regular_or_one_rotational_steiner_fifty_one_six`,
   `no_one_rotational_steiner_six_of_fifteen_mul_prime`,
   `no_abelian_one_rotational_steiner_sixty_one_six`)**:
   * No block `B ⊆ G` of a translation-invariant linear space can have a normal stabilizer `S ◁ G`
     with `1 < |S| < |B|`.
   * Combined with Sylow's theorems, this rules out all point-regular constructions over groups of
     order `51` (completing double point-regular & one-rotational impossibility for `S(2, 6, 51)`),
     all one-rotational constructions over groups of order `15 * q` for
     `q ∈ {11, 17, 23, 29, 41, 53}` (completing double impossibility for `S(2, 6, 166)`,
     `S(2, 6, 256)`, and `S(2, 6, 346)`, and one-rotational impossibility for `S(2, 6, 436)`,
     `S(2, 6, 616)`, `S(2, 6, 796)`), and all abelian one-rotational constructions for
     `S(2, 6, 61)`.

4. **Sylow-Seven Orbit-Budget Obstruction (`six_le_card_sylow_seven_of_one_rotational_steiner_seven`,
   `no_one_rotational_steiner_seven_of_sylow_budget`)**:
   * Every one-rotational `S(2, 7, 42 * t + 1)` (`7 ∤ t`) over a group `G` of order `42 * t`
     requires `6 ≤ |Sylow 7 G|`, ruling out all groups of order `v - 1` for open Handbook orders
     `S(2, 7, 85)`, `S(2, 7, 127)`, `S(2, 7, 715)`, `S(2, 7, 1555)`, and `S(2, 7, 2479)`.
-/

set_option autoImplicit false

namespace TruthMines.SteinerTwoDesignFrontiers

open scoped BigOperators

section StabilizerAndOrbitFoundations

/-- The left-translation stabilizer subgroup `{g : G | g • B = B}` of a finite subset `B ⊆ G`. -/
def blockStabilizer (G : Type*) [Group G] [DecidableEq G] (B : Finset G) : Subgroup G where
  carrier := {g : G | translateBlock g B = B}
  one_mem' := translateBlock_one B
  mul_mem' := by
    intro a b ha hb
    change translateBlock (a * b) B = B
    rw [translateBlock_mul, hb, ha]
  inv_mem' := by
    intro a ha
    change translateBlock a⁻¹ B = B
    have h := congrArg (translateBlock a⁻¹) ha
    rw [← translateBlock_mul, inv_mul_cancel, translateBlock_one] at h
    exact h.symm

instance {G : Type*} [Group G] [DecidableEq G] (B : Finset G) :
    DecidablePred (· ∈ blockStabilizer G B) :=
  fun g => inferInstanceAs (Decidable (translateBlock g B = B))

/-- The left `G`-orbit `{g • B : g ∈ G}` of a subset `B ⊆ G`. -/
def blockOrbit (G : Type*) [Group G] [Fintype G] [DecidableEq G] (B : Finset G) :
    Finset (Finset G) :=
  Finset.univ.image (fun g : G => translateBlock g B)

lemma mem_blockStabilizer_iff {G : Type*} [Group G] [DecidableEq G] (B : Finset G) (g : G) :
    g ∈ blockStabilizer G B ↔ translateBlock g B = B := Iff.rfl

lemma mul_mem_of_mem_blockStabilizer {G : Type*} [Group G] [DecidableEq G]
    {B : Finset G} {s a : G} (hs : s ∈ blockStabilizer G B) (ha : a ∈ B) :
    s * a ∈ B := by
  have heq : translateBlock s B = B := hs
  rw [← heq, mem_translateBlock, inv_mul_cancel_left]
  exact ha

lemma blockOrbit_translate {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) (B : Finset G) :
    blockOrbit G (translateBlock g B) = blockOrbit G B := by
  ext D
  simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, translateBlock_mul h g B⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    rw [← translateBlock_mul]
    congr 1; group

/-- Because `blockStabilizer G B` acts freely on `G` on the left, `B` decomposes into disjoint
right cosets of `blockStabilizer G B`, so `|blockStabilizer G B| ∣ |B|`. -/
theorem card_blockStabilizer_dvd_card_block {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) :
    Fintype.card (blockStabilizer G B) ∣ B.card := by
  let Sfin : Finset G := Finset.univ.filter (· ∈ blockStabilizer G B)
  have hSfin_card : Sfin.card = Fintype.card (blockStabilizer G B) := by
    symm
    exact Fintype.card_of_subtype Sfin (fun x => by simp [Sfin])
  let rightCoset : G → Finset G := fun a => Sfin.image (fun s => s * a)
  let cosetFamily : Finset (Finset G) := B.image rightCoset
  have hpart : cosetFamily.biUnion (fun C => C) = B := by
    ext x
    simp only [cosetFamily, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      simp only [rightCoset, Sfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨s, hs, rfl⟩
      exact mul_mem_of_mem_blockStabilizer hs ha
    · intro hx
      refine ⟨rightCoset x, ⟨x, hx, rfl⟩, ?_⟩
      simp only [rightCoset, Sfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, (blockStabilizer G B).one_mem, one_mul x⟩
  have hdisj : (cosetFamily : Set (Finset G)).PairwiseDisjoint (fun C => C) := by
    intro Cfirst hCf Csecond hCs hne
    simp only [Finset.mem_coe, cosetFamily, Finset.mem_image] at hCf hCs
    rcases hCf with ⟨afirst, _, rfl⟩
    rcases hCs with ⟨asecond, _, rfl⟩
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxf hxs
    exfalso; apply hne
    simp only [rightCoset, Sfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hxf hxs
    rcases hxf with ⟨sfirst, hsf, rfl⟩
    rcases hxs with ⟨ssecond, hss, heq⟩
    have hquot : afirst * asecond⁻¹ ∈ blockStabilizer G B := by
      have hrel : afirst * asecond⁻¹ = sfirst⁻¹ * ssecond := by
        calc
          afirst * asecond⁻¹ = sfirst⁻¹ * (sfirst * afirst) * asecond⁻¹ := by group
          _ = sfirst⁻¹ * (ssecond * asecond) * asecond⁻¹ := by rw [heq]
          _ = sfirst⁻¹ * ssecond := by group
      rw [hrel]
      exact (blockStabilizer G B).mul_mem ((blockStabilizer G B).inv_mem hsf) hss
    ext z
    simp only [rightCoset, Sfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s * (afirst * asecond⁻¹), (blockStabilizer G B).mul_mem hs hquot, ?_⟩
      group
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s * (afirst * asecond⁻¹)⁻¹,
        (blockStabilizer G B).mul_mem hs ((blockStabilizer G B).inv_mem hquot), ?_⟩
      group
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj] at hcard
  have hsum : ∑ C ∈ cosetFamily, C.card =
      cosetFamily.card * Fintype.card (blockStabilizer G B) := by
    rw [Finset.sum_const_nat]
    intro C hC
    simp only [cosetFamily, Finset.mem_image] at hC
    rcases hC with ⟨a, _, rfl⟩
    dsimp only [rightCoset]
    rw [Finset.card_image_of_injective _ (fun u v huv => mul_right_cancel huv), hSfin_card]
  exact ⟨cosetFamily.card, by rw [← hcard, hsum, mul_comm]⟩

/-- Orbit-stabilizer cardinality law `(blockOrbit G B).card * |blockStabilizer G B| = |G|`. -/
theorem card_blockOrbit_mul_stabilizer {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) :
    (blockOrbit G B).card * Fintype.card (blockStabilizer G B) = Fintype.card G := by
  let Sfin : Finset G := Finset.univ.filter (· ∈ blockStabilizer G B)
  have hSfin_card : Sfin.card = Fintype.card (blockStabilizer G B) := by
    symm
    exact Fintype.card_of_subtype Sfin (fun x => by simp [Sfin])
  let fiber : Finset G → Finset G := fun C =>
    Finset.univ.filter (fun g : G => translateBlock g B = C)
  have hpart : (blockOrbit G B).biUnion fiber = Finset.univ := by
    ext g
    simp [blockOrbit, fiber]
  have hdisj : ((blockOrbit G B) : Set (Finset G)).PairwiseDisjoint fiber := by
    intro Cfirst _ Csecond _ hne
    dsimp only [Function.onFun, fiber]
    rw [Finset.disjoint_left]
    intro g hgf hgs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgf hgs
    exact hne (hgf.symm.trans hgs)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, Finset.card_univ] at hcard
  have hsum : ∑ C ∈ blockOrbit G B, (fiber C).card =
      (blockOrbit G B).card * Fintype.card (blockStabilizer G B) := by
    rw [Finset.sum_const_nat]
    intro C hC
    simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨gbase, rfl⟩
    have hfib_eq : fiber (translateBlock gbase B) = Sfin.image (fun s => gbase * s) := by
      ext g
      simp only [fiber, Sfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hg
        refine ⟨gbase⁻¹ * g, ?_, by group⟩
        change translateBlock (gbase⁻¹ * g) B = B
        rw [translateBlock_mul, hg, ← translateBlock_mul, inv_mul_cancel, translateBlock_one]
      · rintro ⟨s, hs, rfl⟩
        rw [translateBlock_mul, hs]
    rw [hfib_eq, Finset.card_image_of_injective _ (fun u v huv => mul_left_cancel huv), hSfin_card]
  omega

/-- If `fam` is a `G`-translation-invariant family of subsets of `G` and every `B ∈ fam` has
`m ∣ (blockOrbit G B).card`, then `m ∣ fam.card`. -/
lemma dvd_card_of_dvd_each_blockOrbit {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (fam : Finset (Finset G))
    (hinv : ∀ g : G, ∀ B ∈ fam, translateBlock g B ∈ fam)
    (m : ℕ) (hdvd : ∀ B ∈ fam, m ∣ (blockOrbit G B).card) :
    m ∣ fam.card := by
  let orbits : Finset (Finset (Finset G)) := fam.image (blockOrbit G)
  have hpart : orbits.biUnion (fun O => O) = fam := by
    ext B
    simp only [orbits, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨Bbase, hBbase, rfl⟩, hB⟩
      simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hB
      rcases hB with ⟨g, rfl⟩
      exact hinv g Bbase hBbase
    · intro hB
      refine ⟨blockOrbit G B, ⟨B, hB, rfl⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, translateBlock_one B⟩
  have hdisj : (orbits : Set (Finset (Finset G))).PairwiseDisjoint (fun O => O) := by
    intro Ofirst hOf Osecond hOs hne
    simp only [Finset.mem_coe, orbits, Finset.mem_image] at hOf hOs
    rcases hOf with ⟨Bfirst, _, rfl⟩
    rcases hOs with ⟨Bsecond, _, rfl⟩
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro C hCf hCs
    exfalso; apply hne
    simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hCf hCs
    rcases hCf with ⟨gf, rfl⟩
    rcases hCs with ⟨gs, heq⟩
    rw [← blockOrbit_translate gf Bfirst, ← heq, blockOrbit_translate gs Bsecond]
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj] at hcard
  rw [← hcard]
  apply Finset.dvd_sum
  intro O hO
  simp only [orbits, Finset.mem_image] at hO
  rcases hO with ⟨B, hB, rfl⟩
  exact hdvd B hB

end StabilizerAndOrbitFoundations

section PillarOneCentralInvolutionObstructions

/-- **Central Involution Subgroup Theorem (Point-Regular Case)**: in any point-regular Steiner
two-design `S(2, k, |G|)` over a finite group `G` possessing a central involution `z ∈ Z(G)`, the
unique block containing `{1, z}` is a subgroup of `G` of order `k`, forcing `k ∣ |G|`. -/
theorem central_involution_point_regular_dvd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} {blocks : Finset (Finset G)}
    (z : G) (hz_ne : z ≠ 1) (hz_sq : z * z = 1) (hz_cent : ∀ x : G, z * x = x * z)
    (hD : IsPointRegularSteinerTwoDesign G k blocks) :
    k ∣ Fintype.card G := by
  classical
  have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz_sq
  obtain ⟨B, ⟨hB, honeB, hzB⟩, _⟩ := hD.1.2 1 z hz_ne.symm
  have hz_stab : translateBlock z B = B := by
    have htr_mem : translateBlock z B ∈ blocks := hD.2 z B hB
    have hone_tr : (1 : G) ∈ translateBlock z B := by
      rw [mem_translateBlock, hz_inv, mul_one]; exact hzB
    have hz_tr : z ∈ translateBlock z B := by
      rw [mem_translateBlock, hz_inv, hz_sq]; exact honeB
    exact hD.1.eq_of_mem_pair htr_mem hB hz_ne.symm hone_tr hz_tr honeB hzB
  have hinv_stab : ∀ a ∈ B, translateBlock a⁻¹ B = B := by
    intro a ha
    have htr_mem : translateBlock a⁻¹ B ∈ blocks := hD.2 a⁻¹ B hB
    have hone_tr : (1 : G) ∈ translateBlock a⁻¹ B := by
      rw [mem_translateBlock, inv_inv, mul_one]; exact ha
    have hz_tr : z ∈ translateBlock a⁻¹ B := by
      rw [mem_translateBlock, inv_inv, ← hz_cent a]
      exact mul_mem_of_mem_blockStabilizer hz_stab ha
    exact hD.1.eq_of_mem_pair htr_mem hB hz_ne.symm hone_tr hz_tr honeB hzB
  have hinv_mem : ∀ a ∈ B, a⁻¹ ∈ B := by
    intro a ha
    rw [← hinv_stab a ha, mem_translateBlock, inv_inv, mul_inv_cancel]
    exact honeB
  let H : Subgroup G := {
    carrier := (B : Set G)
    one_mem' := honeB
    inv_mem' := fun {a} ha => hinv_mem a ha
    mul_mem' := by
      intro a b ha hb
      have hstab_a : translateBlock a B = B := by
        simpa using hinv_stab a⁻¹ (hinv_mem a ha)
      exact mul_mem_of_mem_blockStabilizer hstab_a hb
  }
  have hH_card : Nat.card H = k := by
    let eH : H ≃ {x : G // x ∈ B} := Equiv.refl _
    rw [Nat.card_congr eH, Nat.card_eq_fintype_card, Fintype.card_coe B, hD.1.1 B hB]
  have hdvd := Subgroup.card_subgroup_dvd_card H
  rwa [hH_card, Nat.card_eq_fintype_card] at hdvd

/-- No point-regular `S(2, k, |G|)` exists over `G` if `G` has a central involution and `k ∤ |G|`. -/
theorem no_point_regular_steiner_of_central_involution
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {k : ℕ}
    (z : G) (hz_ne : z ≠ 1) (hz_sq : z * z = 1) (hz_cent : ∀ x : G, z * x = x * z)
    (hndvd : ¬ (k ∣ Fintype.card G)) :
    ¬ ∃ blocks : Finset (Finset G), IsPointRegularSteinerTwoDesign G k blocks := by
  rintro ⟨blocks, hD⟩
  exact hndvd (central_involution_point_regular_dvd z hz_ne hz_sq hz_cent hD)

/-- Every non-trivial finite `2`-group (`|G| = 2 ^ n` with `1 ≤ n`) possesses a central involution,
hence admits no point-regular `S(2, 6, 2 ^ n)` design. For `n = 8`, this unconditionally rules out
all `56,092` finite groups of order `256` for the undecided Handbook case `S(2, 6, 256)`. -/
theorem no_point_regular_steiner_six_of_two_group
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card G = 2 ^ n) :
    ¬ ∃ blocks : Finset (Finset G), IsPointRegularSteinerTwoDesign G 6 blocks := by
  classical
  have hpg : IsPGroup 2 G := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hcard])
  have hgt_one : 1 < Fintype.card G := by
    rw [hcard]
    calc
      1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hgt_one
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hcent_pg : IsPGroup 2 (Subgroup.center G) := hpg.to_subgroup (Subgroup.center G)
  obtain ⟨m, hm_card⟩ := hcent_pg.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hm_card
  have hm_pos : 1 ≤ m := by
    have hgt : 1 < Fintype.card (Subgroup.center G) :=
      Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    by_contra hm_zero
    have hzero : m = 0 := by omega
    rw [hzero] at hm_card
    omega
  have htwo_dvd : 2 ∣ Fintype.card (Subgroup.center G) := by
    rw [hm_card]
    exact dvd_pow_self 2 (by omega)
  obtain ⟨zsub, hz_ord⟩ := exists_prime_orderOf_dvd_card 2 htwo_dvd
  let z : G := zsub.1
  have hz_ne : z ≠ 1 := by
    intro h1
    have : zsub = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hz_ord
    omega
  have hz_sq : z * z = 1 := by
    have hpow : zsub ^ 2 = 1 := by rw [← hz_ord]; exact pow_orderOf_eq_one zsub
    have hval := congrArg Subtype.val hpow
    simpa [sq, z] using hval
  have hz_cent : ∀ x : G, z * x = x * z := fun x =>
    (Subgroup.mem_center_iff.mp zsub.2 x).symm
  have hndvd : ¬ (6 ∣ Fintype.card G) := by
    rw [hcard]
    intro hdvd
    have hthree : 3 ∣ 2 ^ n := dvd_trans (by decide : 3 ∣ 6) hdvd
    have hprime_dvd : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) hthree
    omega
  exact no_point_regular_steiner_of_central_involution z hz_ne hz_sq hz_cent hndvd

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hfpf : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  generalize hn : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
      by_cases hemp : S = ∅
      · subst hemp; simp at hn; subst hn; exact ⟨0, rfl⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hfx : f x ∈ S := hmem x hx
        have hne : f x ≠ x := hfpf x hx
        let Srest : Finset α := (S.erase (f x)).erase x
        have hx_er : x ∈ S.erase (f x) := Finset.mem_erase.mpr ⟨hne.symm, hx⟩
        have hcard_er1 : (S.erase (f x)).card + 1 = S.card := Finset.card_erase_add_one hfx
        have hcard_er2 : Srest.card + 1 = (S.erase (f x)).card := Finset.card_erase_add_one hx_er
        have hlt : Srest.card < n := by omega
        have hmem_rest : ∀ y ∈ Srest, f y ∈ Srest := by
          intro y hy
          simp only [Srest, Finset.mem_erase] at hy ⊢
          refine ⟨?_, ?_, hmem y hy.2.2⟩
          · intro hfy_x
            have hy_eq : y = f x := by rw [← hinv y hy.2.2, hfy_x]
            exact hy.2.1 hy_eq
          · intro hfy_fx
            have hy_eq : y = x := by rw [← hinv y hy.2.2, hfy_fx, hinv x hx]
            exact hy.1 hy_eq
        have heven_rest : Even Srest.card :=
          ih Srest.card hlt Srest
            hmem_rest
            (fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
            (fun y hy => hfpf y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
            rfl
        have hn_eq : n = Srest.card + 2 := by omega
        rw [hn_eq]
        exact heven_rest.add (by decide : Even 2)

/-- In any one-rotational Steiner two-design `S(2, k, |G| + 1)` with `k` even, no block stabilized
by an involution `w ∈ G` (`w ≠ 1`, `w * w = 1`) can contain `none` (`∞`). -/
lemma none_notMem_of_involution_stabilized_rotational {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {k : ℕ} (hk_even : Even k) (B : Finset (Option G)) (hcard : B.card = k)
    (w : G) (hw_ne : w ≠ 1) (hw_sq : w * w = 1)
    (hstab : translateRotationalBlock w B = B) :
    (none : Option G) ∉ B := by
  intro hnone
  have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw_sq
  let Bfin : Finset G := Finset.univ.filter (fun x => some x ∈ B)
  have hB_eq : B = insert none (Bfin.image some) := by
    ext pt
    cases pt with
    | none => simp [hnone]
    | some x => simp [Bfin]
  have hnone_not_img : (none : Option G) ∉ Bfin.image some := by simp
  have hcard_eq : k = Bfin.card + 1 := by
    rw [← hcard, hB_eq, Finset.card_insert_of_notMem hnone_not_img,
      Finset.card_image_of_injective _ (Option.some_injective G)]
  have heven_Bfin : Even Bfin.card := by
    apply even_card_of_fpf_involution Bfin (fun x => w * x)
    · intro x hx
      simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hstab, some_mem_translateRotationalBlock, hw_inv, ← mul_assoc, hw_sq, one_mul]
      exact hx
    · intro x _
      rw [← mul_assoc, hw_sq, one_mul]
    · intro x _ hwx
      have : w * x = 1 * x := by simpa using hwx
      exact hw_ne (mul_right_cancel this)
  rcases hk_even with ⟨m, hm⟩
  rcases heven_Bfin with ⟨r, hr⟩
  omega

/-- **Central Involution Subgroup Theorem (One-Rotational Even-`k` Case)**: if `G` possesses a
central involution `z ∈ Z(G)` and `k` is even, then every one-rotational `S(2, k, |G| + 1)` forces
`k ∣ |G|`. -/
theorem central_involution_one_rotational_dvd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} {blocks : Finset (Finset (Option G))}
    (hk_even : Even k)
    (z : G) (hz_ne : z ≠ 1) (hz_sq : z * z = 1) (hz_cent : ∀ x : G, z * x = x * z)
    (hD : IsOneRotationalSteinerTwoDesign G k blocks) :
    k ∣ Fintype.card G := by
  classical
  have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz_sq
  have hsome_ne : (some (1 : G) : Option G) ≠ some z :=
    fun h => hz_ne (Option.some.inj h).symm
  obtain ⟨B, ⟨hB, honeB, hzB⟩, _⟩ := hD.1.2 (some 1) (some z) hsome_ne
  have hz_stab : translateRotationalBlock z B = B := by
    have htr_mem : translateRotationalBlock z B ∈ blocks := hD.2 z B hB
    have hone_tr : (some (1 : G)) ∈ translateRotationalBlock z B := by
      rw [some_mem_translateRotationalBlock, hz_inv, mul_one]; exact hzB
    have hz_tr : some z ∈ translateRotationalBlock z B := by
      rw [some_mem_translateRotationalBlock, hz_inv, hz_sq]; exact honeB
    exact hD.1.eq_of_mem_pair htr_mem hB hsome_ne hone_tr hz_tr honeB hzB
  have hnone_not : (none : Option G) ∉ B :=
    none_notMem_of_involution_stabilized_rotational hk_even B (hD.1.1 B hB) z hz_ne hz_sq hz_stab
  let Bfin : Finset G := Finset.univ.filter (fun x => some x ∈ B)
  have hB_eq : B = Bfin.image some := by
    ext pt
    cases pt with
    | none => simp [hnone_not]
    | some x => simp [Bfin]
  have hBfin_card : Bfin.card = k := by
    have hc := hD.1.1 B hB
    rwa [hB_eq, Finset.card_image_of_injective _ (Option.some_injective G)] at hc
  have hone_fin : (1 : G) ∈ Bfin := by simp [Bfin, honeB]
  have hz_mem_mul : ∀ a ∈ Bfin, z * a ∈ Bfin := by
    intro a ha
    simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [← hz_stab, some_mem_translateRotationalBlock, hz_inv, ← mul_assoc, hz_sq, one_mul]
    exact ha
  have hinv_stab : ∀ a ∈ Bfin, translateRotationalBlock a⁻¹ B = B := by
    intro a ha
    have htr_mem : translateRotationalBlock a⁻¹ B ∈ blocks := hD.2 a⁻¹ B hB
    have hone_tr : (some (1 : G)) ∈ translateRotationalBlock a⁻¹ B := by
      rw [some_mem_translateRotationalBlock, inv_inv, mul_one]
      exact (Finset.mem_filter.mp ha).2
    have hz_tr : some z ∈ translateRotationalBlock a⁻¹ B := by
      rw [some_mem_translateRotationalBlock, inv_inv, ← hz_cent a]
      exact (Finset.mem_filter.mp (hz_mem_mul a ha)).2
    exact hD.1.eq_of_mem_pair htr_mem hB hsome_ne hone_tr hz_tr honeB hzB
  have hinv_fin : ∀ a ∈ Bfin, a⁻¹ ∈ Bfin := by
    intro a ha
    simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hinv_stab a ha, some_mem_translateRotationalBlock, inv_inv, mul_inv_cancel]
    exact honeB
  let H : Subgroup G := {
    carrier := (Bfin : Set G)
    one_mem' := hone_fin
    inv_mem' := fun {a} ha => hinv_fin a ha
    mul_mem' := by
      intro a b ha hb
      have hstab_a : translateRotationalBlock a B = B := by
        simpa using hinv_stab a⁻¹ (hinv_fin a ha)
      change a * b ∈ Bfin
      have hb_mem : some b ∈ B := (Finset.mem_filter.mp hb).2
      have hab_mem : some (a * b) ∈ B := by
        rw [← hstab_a, some_mem_translateRotationalBlock, inv_mul_cancel_left]
        exact hb_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_mem⟩
  }
  have hH_card : Nat.card H = k := by
    let eH : H ≃ {x : G // x ∈ Bfin} := Equiv.refl _
    rw [Nat.card_congr eH, Nat.card_eq_fintype_card, Fintype.card_coe Bfin, hBfin_card]
  have hdvd := Subgroup.card_subgroup_dvd_card H
  rwa [hH_card, Nat.card_eq_fintype_card] at hdvd

/-- No even-order finite commutative group `G` with `k ∤ |G|` (`k` even) admits a one-rotational
`S(2, k, |G| + 1)`. -/
theorem no_one_rotational_steiner_of_even_comm_group
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {k : ℕ}
    (hk_even : Even k) (heven : 2 ∣ Fintype.card G) (hndvd : ¬ (k ∣ Fintype.card G)) :
    ¬ ∃ blocks : Finset (Finset (Option G)), IsOneRotationalSteinerTwoDesign G k blocks := by
  rintro ⟨blocks, hD⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card 2 heven
  have hz_ne : z ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hz_ord; omega
  have hz_sq : z * z = 1 := by
    have hpow : z ^ 2 = 1 := by rw [← hz_ord]; exact pow_orderOf_eq_one z
    simpa [sq] using hpow
  exact hndvd (central_involution_one_rotational_dvd hk_even z hz_ne hz_sq (mul_comm z) hD)

end PillarOneCentralInvolutionObstructions

section PillarTwoInvolutionTriplePartitionAndSylowTwo

/-- The set of involutions `{w ∈ G : w ≠ 1 ∧ w * w = 1}` of a finite group `G`. -/
def involutionFinset (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset G :=
  Finset.univ.filter (fun w : G => w ≠ 1 ∧ w * w = 1)

private structure TranslationSixLinearFamily (G : Type*) [Group G] [DecidableEq G] where
  fam : Finset (Finset G)
  card_eq : ∀ B ∈ fam, B.card = 6
  inv : ∀ g : G, ∀ B ∈ fam, translateBlock g B ∈ fam
  pair_unique : ∀ Bfirst ∈ fam, ∀ Bsecond ∈ fam, ∀ x y : G, x ≠ y →
    x ∈ Bfirst → y ∈ Bfirst → x ∈ Bsecond → y ∈ Bsecond → Bfirst = Bsecond
  covers_involution : ∀ w : G, w ≠ 1 → w * w = 1 → ∃ B ∈ fam, (1 : G) ∈ B ∧ w ∈ B

private def translationSixFamilyOfPointRegular {G : Type*} [Group G] [DecidableEq G]
    {blocks : Finset (Finset G)} (hD : IsPointRegularSteinerTwoDesign G 6 blocks) :
    TranslationSixLinearFamily G where
  fam := blocks
  card_eq := hD.1.1
  inv := hD.2
  pair_unique := fun _ hBf _ hBs _ _ hxy hxf hyf hxs hys =>
    hD.1.eq_of_mem_pair hBf hBs hxy hxf hyf hxs hys
  covers_involution := fun w hw_ne _ => by
    obtain ⟨B, ⟨hB, h1, hw⟩, _⟩ := hD.1.2 1 w hw_ne.symm
    exact ⟨B, hB, h1, hw⟩

private def extractFiniteBlocks {G : Type*} [Fintype G] [DecidableEq G]
    (blocks : Finset (Finset (Option G))) : Finset (Finset G) :=
  (blocks.filter (fun B => (none : Option G) ∉ B)).image
    (fun B => Finset.univ.filter (fun x : G => some x ∈ B))

private lemma extractFiniteBlocks_spec {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} {blocks : Finset (Finset (Option G))}
    (hD : IsOneRotationalSteinerTwoDesign G k blocks) :
    (∀ B ∈ extractFiniteBlocks blocks, B.card = k) ∧
    (∀ g : G, ∀ B ∈ extractFiniteBlocks blocks, translateBlock g B ∈ extractFiniteBlocks blocks) ∧
    (∀ Bfirst ∈ extractFiniteBlocks blocks, ∀ Bsecond ∈ extractFiniteBlocks blocks,
      ∀ x y : G, x ≠ y → x ∈ Bfirst → y ∈ Bfirst → x ∈ Bsecond → y ∈ Bsecond →
        Bfirst = Bsecond) ∧
    (extractFiniteBlocks blocks).card =
      (blocks.filter (fun B => (none : Option G) ∉ B)).card := by
  have himg_eq : ∀ B ∈ blocks.filter (fun B => (none : Option G) ∉ B),
      (Finset.univ.filter (fun x : G => some x ∈ B)).image some = B := by
    intro B hB
    rw [Finset.mem_filter] at hB
    ext pt
    cases pt with
    | none => simp [hB.2]
    | some x => simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Bfin hBfin
    simp only [extractFiniteBlocks, Finset.mem_image, Finset.mem_filter] at hBfin
    rcases hBfin with ⟨B, ⟨hB, hnone⟩, rfl⟩
    have hc := hD.1.1 B hB
    have heq := himg_eq B (Finset.mem_filter.mpr ⟨hB, hnone⟩)
    rw [← heq, Finset.card_image_of_injective _ (Option.some_injective G)] at hc
    exact hc
  · intro g Bfin hBfin
    simp only [extractFiniteBlocks, Finset.mem_image, Finset.mem_filter] at hBfin ⊢
    rcases hBfin with ⟨B, ⟨hB, hnone⟩, rfl⟩
    refine ⟨translateRotationalBlock g B, ⟨hD.2 g B hB, ?_⟩, ?_⟩
    · rw [none_mem_translateRotationalBlock]; exact hnone
    · ext x
      simp [mem_translateBlock, some_mem_translateRotationalBlock]
  · intro Bfirst hBf Bsecond hBs x y hxy hxf hyf hxs hys
    simp only [extractFiniteBlocks, Finset.mem_image, Finset.mem_filter] at hBf hBs
    rcases hBf with ⟨Bf_opt, ⟨hBf_opt, _⟩, rfl⟩
    rcases hBs with ⟨Bs_opt, ⟨hBs_opt, _⟩, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxf hyf hxs hys
    have hsome_ne : (some x : Option G) ≠ some y := fun h => hxy (Option.some.inj h)
    have hBeq := hD.1.eq_of_mem_pair hBf_opt hBs_opt hsome_ne hxf hyf hxs hys
    rw [hBeq]
  · apply Finset.card_image_of_injOn
    intro Bfirst hBf Bsecond hBs heq
    dsimp only at heq
    have h1 := himg_eq Bfirst hBf
    have h2 := himg_eq Bsecond hBs
    rw [← h1, ← h2, heq]

private def translationSixFamilyOfOneRotational {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {blocks : Finset (Finset (Option G))} (hD : IsOneRotationalSteinerTwoDesign G 6 blocks) :
    TranslationSixLinearFamily G :=
  let hspec := extractFiniteBlocks_spec hD
  { fam := extractFiniteBlocks blocks
    card_eq := hspec.1
    inv := hspec.2.1
    pair_unique := hspec.2.2.1
    covers_involution := fun w hw_ne hw_sq => by
      have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw_sq
      have hsome_ne : (some (1 : G) : Option G) ≠ some w :=
        fun h => hw_ne (Option.some.inj h).symm
      obtain ⟨B, ⟨hB, h1, hw⟩, _⟩ := hD.1.2 (some 1) (some w) hsome_ne
      have hw_stab : translateRotationalBlock w B = B := by
        have htr := hD.2 w B hB
        have h1_tr : (some (1 : G)) ∈ translateRotationalBlock w B := by
          rw [some_mem_translateRotationalBlock, hw_inv, mul_one]; exact hw
        have hw_tr : some w ∈ translateRotationalBlock w B := by
          rw [some_mem_translateRotationalBlock, hw_inv, hw_sq]; exact h1
        exact hD.1.eq_of_mem_pair htr hB hsome_ne h1_tr hw_tr h1 hw
      have hnone : (none : Option G) ∉ B :=
        none_notMem_of_involution_stabilized_rotational (by decide : Even 6) B
          (hD.1.1 B hB) w hw_ne hw_sq hw_stab
      refine ⟨Finset.univ.filter (fun x : G => some x ∈ B), ?_, ?_, ?_⟩
      · simp only [extractFiniteBlocks, Finset.mem_image, Finset.mem_filter]
        exact ⟨B, ⟨hB, hnone⟩, rfl⟩
      · simp [h1]
      · simp [hw] }

private lemma three_dvd_involutions_of_family {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hgcd : Nat.gcd 6 (Fintype.card G) = 2) (F : TranslationSixLinearFamily G) :
    3 ∣ (involutionFinset G).card := by
  classical
  let invSet : Finset G := involutionFinset G
  have hmem_inv : ∀ {w : G}, w ∈ invSet ↔ w ≠ 1 ∧ w * w = 1 := by
    intro w; simp [invSet, involutionFinset]
  let blockOf : G → Finset G := fun w =>
    if hw : w ∈ invSet then
      Classical.choose (F.covers_involution w (hmem_inv.mp hw).1 (hmem_inv.mp hw).2)
    else ∅
  have hblockOf_spec : ∀ {w : G} (hw : w ∈ invSet),
      blockOf w ∈ F.fam ∧ (1 : G) ∈ blockOf w ∧ w ∈ blockOf w := by
    intro w hw
    have hdef : blockOf w =
        Classical.choose (F.covers_involution w (hmem_inv.mp hw).1 (hmem_inv.mp hw).2) :=
      dite_eq_left_of_eq_true (eq_true hw)
    rw [hdef]
    exact Classical.choose_spec (F.covers_involution w (hmem_inv.mp hw).1 (hmem_inv.mp hw).2)
  have hblockOf_eq : ∀ {w : G} (hw : w ∈ invSet) {B : Finset G},
      B ∈ F.fam → (1 : G) ∈ B → w ∈ B → B = blockOf w := by
    intro w hw B hB h1B hwB
    have hsp := hblockOf_spec hw
    exact F.pair_unique B hB (blockOf w) hsp.1 1 w (hmem_inv.mp hw).1.symm
      h1B hwB hsp.2.1 hsp.2.2
  have hstab_eq : ∀ {w : G} (hw : w ∈ invSet) (g : G),
      g ∈ blockStabilizer G (blockOf w) ↔ g = 1 ∨ g = w := by
    intro w hw g
    have hsp := hblockOf_spec hw
    have hw_ne := (hmem_inv.mp hw).1
    have hw_sq := (hmem_inv.mp hw).2
    have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw_sq
    have hw_in_stab : w ∈ blockStabilizer G (blockOf w) := by
      change translateBlock w (blockOf w) = blockOf w
      apply hblockOf_eq hw (F.inv w (blockOf w) hsp.1)
      · rw [mem_translateBlock, hw_inv, mul_one]; exact hsp.2.2
      · rw [mem_translateBlock, hw_inv, hw_sq]; exact hsp.2.1
    have hdvd_six : Fintype.card (blockStabilizer G (blockOf w)) ∣ 6 := by
      rw [← F.card_eq (blockOf w) hsp.1]
      exact card_blockStabilizer_dvd_card_block (blockOf w)
    have hdvd_G : Fintype.card (blockStabilizer G (blockOf w)) ∣ Fintype.card G := by
      have hd := Subgroup.card_subgroup_dvd_card (blockStabilizer G (blockOf w))
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hd
    have hdvd_two : Fintype.card (blockStabilizer G (blockOf w)) ∣ 2 := by
      rw [← hgcd]; exact Nat.dvd_gcd hdvd_six hdvd_G
    let pairSet : Finset (blockStabilizer G (blockOf w)) :=
      {⟨1, (blockStabilizer G (blockOf w)).one_mem⟩, ⟨w, hw_in_stab⟩}
    have hpair_card : pairSet.card = 2 := by
      rw [Finset.card_pair]
      intro h; exact hw_ne (congrArg Subtype.val h).symm
    have hle_two : Fintype.card (blockStabilizer G (blockOf w)) ≤ 2 :=
      Nat.le_of_dvd (by decide) hdvd_two
    have hcard_two : Fintype.card (blockStabilizer G (blockOf w)) = 2 := by
      have hge : 2 ≤ Fintype.card (blockStabilizer G (blockOf w)) := by
        rw [← hpair_card]; exact Finset.card_le_univ pairSet
      omega
    have huniv_eq : pairSet = (Finset.univ : Finset (blockStabilizer G (blockOf w))) :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ pairSet)
        (by rw [Finset.card_univ, hcard_two, hpair_card])
    constructor
    · intro hg
      have hmem_u : (⟨g, hg⟩ : blockStabilizer G (blockOf w)) ∈
          (Finset.univ : Finset (blockStabilizer G (blockOf w))) := Finset.mem_univ _
      rw [← huniv_eq] at hmem_u
      simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hmem_u
      exact hmem_u
    · rintro (rfl | rfl)
      · exact (blockStabilizer G (blockOf w)).one_mem
      · exact hw_in_stab
  have hblockOf_inj : ∀ {wfirst wsecond : G},
      wfirst ∈ invSet → wsecond ∈ invSet → blockOf wfirst = blockOf wsecond → wfirst = wsecond := by
    intro wfirst wsecond hwf hws heq
    have hws_stab : wsecond ∈ blockStabilizer G (blockOf wsecond) :=
      (hstab_eq hws wsecond).mpr (Or.inr rfl)
    rw [← heq, hstab_eq hwf wsecond] at hws_stab
    rcases hws_stab with rfl | hEq
    · exact False.elim ((hmem_inv.mp hws).1 rfl)
    · exact hEq.symm
  let orbitOf : G → Finset (Finset G) := fun w => blockOrbit G (blockOf w)
  let orbitImages : Finset (Finset (Finset G)) := invSet.image orbitOf
  let fiberOf : Finset (Finset G) → Finset G := fun O => invSet.filter (fun w => orbitOf w = O)
  have hpart : orbitImages.biUnion fiberOf = invSet := by
    ext w
    simp only [orbitImages, fiberOf, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hw, _⟩; exact hw
    · intro hw; exact ⟨orbitOf w, ⟨w, hw, rfl⟩, hw, rfl⟩
  have hdisj : (orbitImages : Set (Finset (Finset G))).PairwiseDisjoint fiberOf := by
    intro Ofirst _ Osecond _ hne
    dsimp only [Function.onFun, fiberOf]
    rw [Finset.disjoint_left]
    intro w hwf hws
    simp only [Finset.mem_filter] at hwf hws
    exact hne (hwf.2.symm.trans hws.2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj] at hcard
  rw [← hcard]
  apply Finset.dvd_sum
  intro O hO
  simp only [orbitImages, Finset.mem_image] at hO
  rcases hO with ⟨wbase, hwbase, rfl⟩
  let Bbase : Finset G := blockOf wbase
  have hsp_base := hblockOf_spec hwbase
  have hwbase_ne := (hmem_inv.mp hwbase).1
  have hwbase_sq := (hmem_inv.mp hwbase).2
  have hwbase_stab : wbase ∈ blockStabilizer G Bbase :=
    (hstab_eq hwbase wbase).mpr (Or.inr rfl)
  let conjMap : G → G := fun a => a⁻¹ * wbase * a
  have hconj_in_inv : ∀ a ∈ Bbase, conjMap a ∈ invSet := by
    intro a _
    rw [hmem_inv]
    refine ⟨?_, ?_⟩
    · intro h1
      dsimp [conjMap] at h1
      have : wbase = a * 1 * a⁻¹ := by
        calc
          wbase = a * (a⁻¹ * wbase * a) * a⁻¹ := by group
          _ = a * 1 * a⁻¹ := by rw [h1]
      rw [mul_one, mul_inv_cancel] at this
      exact hwbase_ne this
    · dsimp [conjMap]
      calc
        (a⁻¹ * wbase * a) * (a⁻¹ * wbase * a)
            = a⁻¹ * (wbase * wbase) * a := by group
        _ = 1 := by rw [hwbase_sq, mul_one, inv_mul_cancel]
  have hblockOf_conj : ∀ a ∈ Bbase, blockOf (conjMap a) = translateBlock a⁻¹ Bbase := by
    intro a ha
    symm
    apply hblockOf_eq (hconj_in_inv a ha) (F.inv a⁻¹ Bbase hsp_base.1)
    · rw [mem_translateBlock, inv_inv, mul_one]; exact ha
    · rw [mem_translateBlock, inv_inv]
      have : a * (a⁻¹ * wbase * a) = wbase * a := by group
      rw [this]
      exact mul_mem_of_mem_blockStabilizer hwbase_stab ha
  have hfiber_eq_img : fiberOf (orbitOf wbase) = Bbase.image conjMap := by
    ext w
    simp only [fiberOf, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hw, horb⟩
      have hBw_in : blockOf w ∈ blockOrbit G Bbase := by
        change blockOf w ∈ orbitOf wbase
        rw [← horb]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, translateBlock_one (blockOf w)⟩
      simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hBw_in
      rcases hBw_in with ⟨g, hg_eq⟩
      have h1_in : (1 : G) ∈ translateBlock g Bbase := by
        rw [hg_eq]; exact (hblockOf_spec hw).2.1
      rw [mem_translateBlock, mul_one] at h1_in
      let a : G := g⁻¹
      have ha : a ∈ Bbase := h1_in
      have hg_inv : g = a⁻¹ := by simp [a]
      rw [hg_inv, ← hblockOf_conj a ha] at hg_eq
      exact ⟨a, ha, hblockOf_inj (hconj_in_inv a ha) hw hg_eq⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨hconj_in_inv a ha, ?_⟩
      dsimp [orbitOf]
      rw [hblockOf_conj a ha]
      exact blockOrbit_translate a⁻¹ Bbase
  have hpreimage_card : ∀ w ∈ Bbase.image conjMap,
      (Bbase.filter (fun a => conjMap a = w)).card = 2 := by
    intro w hw_img
    rw [Finset.mem_image] at hw_img
    rcases hw_img with ⟨abase, habase, rfl⟩
    have hfilt_eq : Bbase.filter (fun a => conjMap a = conjMap abase) =
        ({abase, wbase * abase} : Finset G) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hceq⟩
        have hblock_eq : translateBlock a⁻¹ Bbase = translateBlock abase⁻¹ Bbase := by
          rw [← hblockOf_conj a ha, ← hblockOf_conj abase habase, hceq]
        have hstab_mem : abase * a⁻¹ ∈ blockStabilizer G Bbase := by
          change translateBlock (abase * a⁻¹) Bbase = Bbase
          rw [translateBlock_mul, hblock_eq, ← translateBlock_mul, mul_inv_cancel,
            translateBlock_one]
        rw [hstab_eq hwbase (abase * a⁻¹)] at hstab_mem
        rcases hstab_mem with h1 | hw_eq
        · left
          calc
            a = (abase * a⁻¹)⁻¹ * abase := by group
            _ = 1⁻¹ * abase := by rw [h1]
            _ = abase := by group
        · right
          calc
            a = (abase * a⁻¹)⁻¹ * abase := by group
            _ = wbase⁻¹ * abase := by rw [hw_eq]
            _ = wbase * abase := by rw [inv_eq_of_mul_eq_one_right hwbase_sq]
      · rintro (rfl | rfl)
        · exact ⟨habase, rfl⟩
        · refine ⟨mul_mem_of_mem_blockStabilizer hwbase_stab habase, ?_⟩
          dsimp [conjMap]
          calc
            (wbase * abase)⁻¹ * wbase * (wbase * abase)
                = abase⁻¹ * wbase⁻¹ * (wbase * wbase) * abase := by group
            _ = abase⁻¹ * wbase * abase := by
                rw [hwbase_sq, mul_one, inv_eq_of_mul_eq_one_right hwbase_sq]
    rw [hfilt_eq, Finset.card_pair]
    intro heq
    have : 1 * abase = wbase * abase := by simpa using heq
    exact hwbase_ne (mul_right_cancel this).symm
  have hBbase_part : (Bbase.image conjMap).biUnion
      (fun w => Bbase.filter (fun a => conjMap a = w)) = Bbase := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, ha, _⟩; exact ha
    · intro ha; exact ⟨conjMap a, ⟨a, ha, rfl⟩, ha, rfl⟩
  have hBbase_disj : ((Bbase.image conjMap) : Set G).PairwiseDisjoint
      (fun w => Bbase.filter (fun a => conjMap a = w)) := by
    intro uf _ us _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a haf has
    simp only [Finset.mem_filter] at haf has
    exact hne (haf.2.symm.trans has.2)
  have hsum_two : Bbase.card = (Bbase.image conjMap).card * 2 := by
    have hc := congrArg Finset.card hBbase_part
    rw [Finset.card_biUnion hBbase_disj] at hc
    rw [← hc, Finset.sum_const_nat]
    intro w hw
    exact hpreimage_card w hw
  have hB_six : Bbase.card = 6 := F.card_eq Bbase hsp_base.1
  rw [hfiber_eq_img]
  have hthree : (Bbase.image conjMap).card = 3 := by omega
  rw [hthree]

/-- **Involution Triple-Partition Theorem**: whenever `gcd(6, |G|) = 2`, both point-regular
`S(2, 6, |G|)` designs and one-rotational `S(2, 6, |G| + 1)` designs force `3` to divide the total
number of involutions of `G`. -/
theorem three_dvd_card_involutions_of_steiner_six_gcd_two
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hgcd : Nat.gcd 6 (Fintype.card G) = 2)
    (hD : (∃ blocks, IsPointRegularSteinerTwoDesign G 6 blocks) ∨
      (∃ blocks, IsOneRotationalSteinerTwoDesign G 6 blocks)) :
    3 ∣ (involutionFinset G).card := by
  rcases hD with ⟨blocks, hpr⟩ | ⟨blocks, hrot⟩
  · exact three_dvd_involutions_of_family hgcd (translationSixFamilyOfPointRegular hpr)
  · exact three_dvd_involutions_of_family hgcd (translationSixFamilyOfOneRotational hrot)

/-- In any finite group `G` of cardinality `2 * m` (`m` odd), the involutions of `G` biject onto
`Sylow 2 G`, so `(involutionFinset G).card ∣ m`. -/
theorem card_involutions_dvd_odd_half {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : Odd m) (hcard : Fintype.card G = 2 * m) :
    (involutionFinset G).card ∣ m := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm_pos : 0 < m := Odd.pos hm
  have htwo_not_dvd_m : ¬ (2 ∣ m) := by
    intro h2; rcases hm with ⟨r, rfl⟩; omega
  have hfact_two : (Nat.card G).factorization 2 = 1 := by
    rw [Nat.card_eq_fintype_card, hcard,
      Nat.factorization_mul (by decide) hm_pos.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd htwo_not_dvd_m]
  let toSylow : {w : G // w ∈ involutionFinset G} → Sylow 2 G := fun w =>
    Sylow.ofCard (Subgroup.zpowers w.1) (by
      have hw : w.1 ≠ 1 ∧ w.1 * w.1 = 1 := by
        simpa [involutionFinset] using w.2
      have hord : orderOf w.1 = 2 :=
        orderOf_eq_prime (by simpa [sq] using hw.2) hw.1
      rw [Nat.card_zpowers, hord, hfact_two, pow_one])
  have htoSylow_inj : Function.Injective toSylow := by
    intro wfirst wsecond heq
    have hsub_eq : (toSylow wfirst : Subgroup G) = (toSylow wsecond : Subgroup G) :=
      congrArg Sylow.toSubgroup heq
    change Subgroup.zpowers wfirst.1 = Subgroup.zpowers wsecond.1 at hsub_eq
    have hwsecond : wsecond.1 ≠ 1 ∧ wsecond.1 * wsecond.1 = 1 := by
      simpa [involutionFinset] using wsecond.2
    have hwfirst : wfirst.1 ≠ 1 ∧ wfirst.1 * wfirst.1 = 1 := by
      simpa [involutionFinset] using wfirst.2
    have hcard_zp : Fintype.card (Subgroup.zpowers wsecond.1) = 2 := by
      have hord_ws : orderOf wsecond.1 = 2 :=
        orderOf_eq_prime (p := 2) (by rw [sq]; exact hwsecond.2) hwsecond.1
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_ws]
    let pairZ : Finset (Subgroup.zpowers wsecond.1) :=
      {1, ⟨wsecond.1, Subgroup.mem_zpowers wsecond.1⟩}
    have hpairZ_card : pairZ.card = 2 := by
      rw [Finset.card_pair]
      intro h1; exact hwsecond.1 (congrArg Subtype.val h1).symm
    have hunivZ : pairZ = (Finset.univ : Finset (Subgroup.zpowers wsecond.1)) :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ pairZ)
        (by rw [Finset.card_univ, hcard_zp, hpairZ_card])
    have hwf_in : wfirst.1 ∈ Subgroup.zpowers wsecond.1 := by
      rw [← hsub_eq]; exact Subgroup.mem_zpowers wfirst.1
    have hmem_u : (⟨wfirst.1, hwf_in⟩ : Subgroup.zpowers wsecond.1) ∈
        (Finset.univ : Finset (Subgroup.zpowers wsecond.1)) := Finset.mem_univ _
    rw [← hunivZ] at hmem_u
    simp only [pairZ, Finset.mem_insert, Finset.mem_singleton] at hmem_u
    rcases hmem_u with h1 | hEq
    · exact False.elim (hwfirst.1
        (congrArg (Subtype.val : Subgroup.zpowers wsecond.1 → G) h1))
    · have hval : wfirst.1 = wsecond.1 :=
        congrArg (Subtype.val : Subgroup.zpowers wsecond.1 → G) hEq
      exact Subtype.ext hval
  have htoSylow_surj : Function.Surjective toSylow := by
    intro P
    have hP_card : Fintype.card (P : Subgroup G) = 2 := by
      rw [← Nat.card_eq_fintype_card, Sylow.card_eq_multiplicity, hfact_two, pow_one]
    have hgt1 : 1 < Fintype.card (P : Subgroup G) := by omega
    have : Nontrivial (P : Subgroup G) := Fintype.one_lt_card_iff_nontrivial.mp hgt1
    obtain ⟨wsub, hw_ord⟩ :=
      exists_prime_orderOf_dvd_card (G := (P : Subgroup G)) 2 (by rw [hP_card])
    have hw_ne : (wsub : G) ≠ 1 := by
      intro h1
      have hsub1 : wsub = 1 := Subtype.ext h1
      rw [hsub1, orderOf_one] at hw_ord
      omega
    have hw_sq : (wsub : G) * (wsub : G) = 1 := by
      have hpow : wsub ^ orderOf wsub = 1 := pow_orderOf_eq_one wsub
      rw [hw_ord] at hpow
      have hval := congrArg Subtype.val hpow
      simpa [sq] using hval
    have hw_in : (wsub : G) ∈ involutionFinset G := by
      simp [involutionFinset, hw_ne, hw_sq]
    refine ⟨⟨wsub.1, hw_in⟩, ?_⟩
    apply Sylow.ext
    change Subgroup.zpowers (wsub : G) = (P : Subgroup G)
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]; exact wsub.2
    · rw [Nat.card_zpowers, Nat.card_eq_fintype_card, hP_card]
      have hord_g : orderOf (wsub : G) = 2 :=
        orderOf_eq_prime (by simpa [sq] using hw_sq) hw_ne
      omega
  have hbij := Equiv.ofBijective toSylow ⟨htoSylow_inj, htoSylow_surj⟩
  have hcard_eq : (involutionFinset G).card = Nat.card (Sylow 2 G) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (involutionFinset G)]
    exact Fintype.card_congr hbij
  obtain ⟨Pbase⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hP_index : (Pbase : Subgroup G).index = m := by
    have hmul := Subgroup.card_mul_index (Pbase : Subgroup G)
    rw [Sylow.card_eq_multiplicity, hfact_two, pow_one, Nat.card_eq_fintype_card, hcard] at hmul
    omega
  rw [hcard_eq, ← hP_index]
  exact Sylow.card_dvd_index Pbase

/-- **Master Twice-Odd Impossibility Theorem for `k = 6`**: over *every* finite group `G` of order
`2 * m` with `m` odd and `3 ∤ m`, neither a point-regular `S(2, 6, 2 * m)` nor a one-rotational
`S(2, 6, 2 * m + 1)` can exist. -/
theorem no_steiner_six_of_card_twice_odd_not_three_dvd
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : Odd m) (hnot3 : ¬ (3 ∣ m)) (hcard : Fintype.card G = 2 * m) :
    (¬ ∃ blocks, IsPointRegularSteinerTwoDesign G 6 blocks) ∧
      (¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 6 blocks) := by
  have hgcd : Nat.gcd 6 (Fintype.card G) = 2 := by
    rw [hcard]
    have hcop : Nat.gcd 3 m = 1 :=
      (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot3
    calc
      Nat.gcd (2 * 3) (2 * m) = 2 * Nat.gcd 3 m := Nat.gcd_mul_left 2 3 m
      _ = 2 := by rw [hcop, mul_one]
  have hdvd_m : (involutionFinset G).card ∣ m := card_involutions_dvd_odd_half hm hcard
  constructor
  · intro hpr
    have h3 : 3 ∣ (involutionFinset G).card :=
      three_dvd_card_involutions_of_steiner_six_gcd_two hgcd (Or.inl hpr)
    exact hnot3 (dvd_trans h3 hdvd_m)
  · intro hrot
    have h3 : 3 ∣ (involutionFinset G).card :=
      three_dvd_card_involutions_of_steiner_six_gcd_two hgcd (Or.inr hrot)
    exact hnot3 (dvd_trans h3 hdvd_m)

end PillarTwoInvolutionTriplePartitionAndSylowTwo

section PillarThreeNormalStabilizerAndSylowThreeCascade

/-- **Normal-Stabilizer Coset Obstruction**: if `fam` is a `G`-translation-invariant family of
blocks on `G` in which no two distinct blocks share two distinct points, then for every non-empty
block `B ∈ fam` whose stabilizer `blockStabilizer G B` is *normal* in `G`, either
`|blockStabilizer G B| = 1` or `|blockStabilizer G B| = |B|`. -/
theorem normal_blockStabilizer_card_eq_one_or_card
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (fam : Finset (Finset G))
    (hinv : ∀ g : G, ∀ B ∈ fam, translateBlock g B ∈ fam)
    (huniq : ∀ Bfirst ∈ fam, ∀ Bsecond ∈ fam, ∀ x y : G, x ≠ y →
      x ∈ Bfirst → y ∈ Bfirst → x ∈ Bsecond → y ∈ Bsecond → Bfirst = Bsecond)
    {B : Finset G} (hB : B ∈ fam) (hB_nonempty : B.Nonempty)
    (hnorm : (blockStabilizer G B).Normal) :
    Fintype.card (blockStabilizer G B) = 1 ∨ Fintype.card (blockStabilizer G B) = B.card := by
  have hdvd : Fintype.card (blockStabilizer G B) ∣ B.card := card_blockStabilizer_dvd_card_block B
  have hle : Fintype.card (blockStabilizer G B) ≤ B.card :=
    Nat.le_of_dvd (Finset.card_pos.mpr hB_nonempty) hdvd
  have hpos : 1 ≤ Fintype.card (blockStabilizer G B) := Fintype.card_pos
  by_contra hneither
  have hgt_one : 1 < Fintype.card (blockStabilizer G B) := by omega
  have hlt_B : Fintype.card (blockStabilizer G B) < B.card := by omega
  have : Nontrivial (blockStabilizer G B) := Fintype.one_lt_card_iff_nontrivial.mp hgt_one
  obtain ⟨s_sub, hs_ne_sub⟩ := exists_ne (1 : blockStabilizer G B)
  let s : G := s_sub.1
  have hs_in : s ∈ blockStabilizer G B := s_sub.2
  have hs_ne : s ≠ 1 := fun h => hs_ne_sub (Subtype.ext h)
  obtain ⟨afirst, haf⟩ := hB_nonempty
  let Sfin : Finset G := Finset.univ.filter (· ∈ blockStabilizer G B)
  have hSfin_card : Sfin.card = Fintype.card (blockStabilizer G B) := by
    symm
    exact Fintype.card_of_subtype Sfin (fun x => by simp [Sfin])
  let cosetFirst : Finset G := Sfin.image (fun u => u * afirst)
  have hcoset_card : cosetFirst.card < B.card := by
    rw [Finset.card_image_of_injective _ (fun u v huv => mul_right_cancel huv), hSfin_card]
    exact hlt_B
  obtain ⟨asecond, has, has_not_coset⟩ := Finset.exists_mem_notMem_of_card_lt_card hcoset_card
  let g : G := afirst * asecond⁻¹
  have hg_not_S : g ∉ blockStabilizer G B := by
    intro hgS
    apply has_not_coset
    simp only [cosetFirst, Sfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨g⁻¹, (blockStabilizer G B).inv_mem hgS, ?_⟩
    dsimp [g]; group
  let sconj : G := (asecond * afirst⁻¹) * s * (asecond * afirst⁻¹)⁻¹
  have hsconj_in : sconj ∈ blockStabilizer G B := hnorm.conj_mem s hs_in (asecond * afirst⁻¹)
  have hsconj_as_mem : sconj * asecond ∈ B := mul_mem_of_mem_blockStabilizer hsconj_in has
  have hs_af_mem : s * afirst ∈ B := mul_mem_of_mem_blockStabilizer hs_in haf
  have haf_in_gB : afirst ∈ translateBlock g B := by
    rw [mem_translateBlock]
    have : g⁻¹ * afirst = asecond := by dsimp [g]; group
    rw [this]; exact has
  have hsaf_in_gB : s * afirst ∈ translateBlock g B := by
    rw [mem_translateBlock]
    have : g⁻¹ * (s * afirst) = sconj * asecond := by dsimp [g, sconj]; group
    rw [this]; exact hsconj_as_mem
  have hpair_ne : afirst ≠ s * afirst := by
    intro heq
    have : 1 * afirst = s * afirst := by simpa using heq
    exact hs_ne (mul_right_cancel this).symm
  have hgB_eq : translateBlock g B = B :=
    huniq (translateBlock g B) (hinv g B hB) B hB afirst (s * afirst) hpair_ne
      haf_in_gB hsaf_in_gB haf hs_af_mem
  exact hg_not_S hgB_eq

private lemma sylow_subsingleton_of_index_bound {G : Type*} [Group G] [Finite G]
    (p idx : ℕ) [Fact (Nat.Prime p)] (P : Sylow p G)
    (hidx : (P : Subgroup G).index = idx)
    (hdiv_only_one : ∀ d : ℕ, d ∣ idx → d % p = 1 → d = 1) :
    Subsingleton (Sylow p G) := by
  have hdvd : Nat.card (Sylow p G) ∣ idx := by rw [← hidx]; exact Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
  have hp_gt1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  rw [Nat.mod_eq_of_lt hp_gt1] at hmod
  have hone : Nat.card (Sylow p G) = 1 := hdiv_only_one _ hdvd hmod
  exact Finite.card_le_one_iff_subsingleton.mp (by omega)

private lemma factorization_three_mul_not_dvd (m : ℕ) (hm_pos : m ≠ 0) (hnot3 : ¬ (3 ∣ m)) :
    (3 * m).factorization 3 = 1 := by
  rw [Nat.factorization_mul (by decide) hm_pos, Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 3),
    Nat.factorization_eq_zero_of_not_dvd hnot3]

/-- **All-Group Point-Regular Impossibility for `S(2, 6, 51)`**: no group `G` of order `51` admits
a point-regular `S(2, 6, 51)` design. -/
theorem no_point_regular_steiner_fifty_one_six
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 51) :
    ¬ ∃ blocks : Finset (Finset G), IsPointRegularSteinerTwoDesign G 6 blocks := by
  rintro ⟨blocks, hD⟩
  have hb_mul := steiner_block_count_mul (by decide : 1 ≤ 6) hD.1
  rw [hcard] at hb_mul
  have hb_card : blocks.card = 85 := by omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfact3 : (Nat.card G).factorization 3 = 1 := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact factorization_three_mul_not_dvd 17 (by decide) (by decide)
  have hall_full : ∀ B ∈ blocks, (blockOrbit G B).card = 51 := by
    intro B hB
    have hB6 : B.card = 6 := hD.1.1 B hB
    have hdvd6 : Fintype.card (blockStabilizer G B) ∣ 6 := by
      rw [← hB6]; exact card_blockStabilizer_dvd_card_block B
    have hdvd51 : Fintype.card (blockStabilizer G B) ∣ 51 := by
      rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card (blockStabilizer G B)
    have hdvd3 : Fintype.card (blockStabilizer G B) ∣ 3 := by
      have hg : Nat.gcd 6 51 = 3 := by decide
      rw [← hg]; exact Nat.dvd_gcd hdvd6 hdvd51
    have hor : Fintype.card (blockStabilizer G B) = 1 ∨
        Fintype.card (blockStabilizer G B) = 3 :=
      (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd3
    rcases hor with h1 | h3
    · have horb := card_blockOrbit_mul_stabilizer B
      rw [h1, mul_one, hcard] at horb; exact horb
    · let Pthree : Sylow 3 G := Sylow.ofCard (blockStabilizer G B) (by
        rw [Nat.card_eq_fintype_card, h3, hfact3, pow_one])
      have hidx : (Pthree : Subgroup G).index = 17 := by
        have hm := Subgroup.card_mul_index (Pthree : Subgroup G)
        change Nat.card (blockStabilizer G B) * (Pthree : Subgroup G).index = Nat.card G at hm
        rw [Nat.card_eq_fintype_card, h3, Nat.card_eq_fintype_card, hcard] at hm
        omega
      have : Subsingleton (Sylow 3 G) :=
        sylow_subsingleton_of_index_bound 3 17 Pthree hidx (by
          intro d hd hmod
          have hle : d ≤ 17 := Nat.le_of_dvd (by decide) hd
          interval_cases d <;> omega)
      have hnorm : (blockStabilizer G B).Normal := Pthree.normal_of_subsingleton
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      have h16 := normal_blockStabilizer_card_eq_one_or_card blocks hD.2
        (fun _ hBf _ hBs _ _ hxy hxf hyf hxs hys =>
          hD.1.eq_of_mem_pair hBf hBs hxy hxf hyf hxs hys) hB hBne hnorm
      omega
  have hdvd85 : 51 ∣ blocks.card :=
    dvd_card_of_dvd_each_blockOrbit blocks hD.2 51 (fun B hB => by rw [hall_full B hB])
  rw [hb_card] at hdvd85
  omega

/-- **Complete All-Group Point-Regular and One-Rotational Impossibility for `S(2, 6, 51)`**:
the smallest undecided Steiner two-design `2-(51, 6, 1)` admits neither a point-regular design over
*any* group of order `51` nor a one-rotational design over *any* group of order `50`. -/
theorem no_point_regular_or_one_rotational_steiner_fifty_one_six :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 51 →
      ¬ ∃ blocks : Finset (Finset G), IsPointRegularSteinerTwoDesign G 6 blocks) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 50 →
      ¬ ∃ blocks : Finset (Finset (Option G)), IsOneRotationalSteinerTwoDesign G 6 blocks) :=
  ⟨fun _ _ _ _ h51 => no_point_regular_steiner_fifty_one_six h51,
   fun _ _ _ _ h50 =>
     (no_steiner_six_of_card_twice_odd_not_three_dvd
       (m := 25) (by decide) (by decide) h50).2⟩

private lemma card_subgroupOf_eq_of_le {G : Type*} [Group G]
    {S M : Subgroup G} (hle : S ≤ M) :
    Nat.card (S.subgroupOf M) = Nat.card S := by
  let e : S.subgroupOf M ≃ S := {
    toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  exact Nat.card_congr e

/-- **Unified Sylow-Three Cascade Lemma**: in every finite group `G` of order `15 * q` where `q`
is prime with `5 < q`, `q % 3 = 2`, and no non-trivial divisor of `15` is `≡ 1 (mod q)`, every
subgroup `S ≤ G` of cardinality `3` is normal in `G`. -/
theorem normal_of_card_three_in_fifteen_mul_prime
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (q : ℕ) [hq_fact : Fact (Nat.Prime q)]
    (hq_gt5 : 5 < q)
    (hq_mod3 : q % 3 = 2)
    (hq_div15 : ∀ d : ℕ, d ∣ 15 → d % q = 1 → d = 1)
    (hcard : Fintype.card G = 15 * q)
    (S : Subgroup G) (hS_card : Nat.card S = 3) :
    S.Normal := by
  classical
  have hq_prime : Nat.Prime q := hq_fact.out
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨Pq⟩ : Nonempty (Sylow q G) := inferInstance
  have hq_not_dvd15 : ¬ (q ∣ 15) := by
    intro hdvd
    have hle : q ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    interval_cases q <;> revert hdvd hq_prime <;> decide
  have hfact_q : (Nat.card G).factorization q = 1 := by
    rw [Nat.card_eq_fintype_card, hcard,
      Nat.factorization_mul (by decide) hq_prime.ne_zero, Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_self hq_prime,
      Nat.factorization_eq_zero_of_not_dvd hq_not_dvd15]
  have hPq_card : Nat.card (Pq : Subgroup G) = q := by
    rw [Sylow.card_eq_multiplicity, hfact_q, pow_one]
  have hPq_idx : (Pq : Subgroup G).index = 15 := by
    have hm := Subgroup.card_mul_index (Pq : Subgroup G)
    rw [hPq_card, Nat.card_eq_fintype_card, hcard] at hm
    have hq_pos : 0 < q := hq_prime.pos
    nlinarith
  have : Subsingleton (Sylow q G) :=
    sylow_subsingleton_of_index_bound q 15 Pq hPq_idx hq_div15
  have hPq_norm : (Pq : Subgroup G).Normal := Pq.normal_of_subsingleton
  let Q := G ⧸ (Pq : Subgroup G)
  have hQ_card : Nat.card Q = 15 := by
    rw [← Subgroup.index_eq_card, hPq_idx]
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨Nq⟩ : Nonempty (Sylow 3 Q) := inferInstance
  have hfact3_Q : (Nat.card Q).factorization 3 = 1 := by
    rw [hQ_card]
    exact factorization_three_mul_not_dvd 5 (by decide) (by decide)
  have hNq_card : Nat.card (Nq : Subgroup Q) = 3 := by
    rw [Sylow.card_eq_multiplicity, hfact3_Q, pow_one]
  have hNq_idx : (Nq : Subgroup Q).index = 5 := by
    have hm := Subgroup.card_mul_index (Nq : Subgroup Q)
    rw [hNq_card, hQ_card] at hm; omega
  have : Subsingleton (Sylow 3 Q) :=
    sylow_subsingleton_of_index_bound 3 5 Nq hNq_idx (by
      intro d hd hmod
      have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
      interval_cases d <;> omega)
  have hNq_norm : (Nq : Subgroup Q).Normal := Nq.normal_of_subsingleton
  let mkHom : G →* Q := QuotientGroup.mk' (Pq : Subgroup G)
  let M : Subgroup G := (Nq : Subgroup Q).comap mkHom
  have h_le_M : ∀ (H : Subgroup G), Nat.card H = 3 → H ≤ M := by
    intro H hH_card
    -- Every element `h : H` has `h ^ 3 = 1`, so `(mkHom h) ^ 3 = 1`, making `H.map mkHom` a `3`-group!
    have hmap_pg : IsPGroup 3 (H.map mkHom) := by
      rintro ⟨y, hy⟩
      rw [Subgroup.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      refine ⟨1, ?_⟩
      ext
      change (mkHom x) ^ (3 ^ 1) = 1
      rw [pow_one, ← map_pow]
      have hx_sub : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
      rw [hH_card] at hx_sub
      have hx_g : x ^ 3 = 1 := congrArg Subtype.val hx_sub
      rw [hx_g, map_one]
    obtain ⟨Pmap, hle_Pmap⟩ := hmap_pg.exists_le_sylow
    have hPmap_eq : Pmap = Nq := Subsingleton.elim Pmap Nq
    rw [hPmap_eq] at hle_Pmap
    exact Subgroup.map_le_iff_le_comap.mp hle_Pmap
  have hS_le_M : S ≤ M := h_le_M S hS_card
  have hM_idx : M.index = 5 := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hNq_idx]
  have hM_card : Nat.card M = 3 * q := by
    have hm := Subgroup.card_mul_index M
    have hG_nat : Nat.card G = 15 * q := by rw [Nat.card_eq_fintype_card, hcard]
    rw [hM_idx, hG_nat] at hm
    omega
  have hfact3_M : (Nat.card M).factorization 3 = 1 := by
    rw [hM_card]
    exact factorization_three_mul_not_dvd q hq_prime.ne_zero (by omega)
  obtain ⟨Pm⟩ : Nonempty (Sylow 3 M) := inferInstance
  have hPm_card : Nat.card (Pm : Subgroup M) = 3 := by
    rw [Sylow.card_eq_multiplicity, hfact3_M, pow_one]
  have hPm_idx : (Pm : Subgroup M).index = q := by
    have hm := Subgroup.card_mul_index (Pm : Subgroup M)
    rw [hPm_card, hM_card] at hm; omega
  have : Subsingleton (Sylow 3 M) :=
    sylow_subsingleton_of_index_bound 3 q Pm hPm_idx (by
      intro d hd hmod
      rcases hq_prime.eq_one_or_self_of_dvd d hd with rfl | rfl
      · rfl
      · omega)
  have hSm_card : Nat.card (S.subgroupOf M) = 3 := by
    rw [card_subgroupOf_eq_of_le hS_le_M, hS_card]
  let P_S : Sylow 3 M := Sylow.ofCard (S.subgroupOf M) (by rw [hSm_card, hfact3_M, pow_one])
  refine ⟨fun s hs g => ?_⟩
  let conjAut : G ≃* G := MulAut.conj g
  let Sconj : Subgroup G := S.map conjAut.toMonoidHom
  have hSconj_card : Nat.card Sconj = 3 := by
    have heq := Subgroup.equivMapOfInjective S conjAut.toMonoidHom conjAut.injective
    rw [← Nat.card_congr heq.toEquiv, hS_card]
  have hSconj_le_M : Sconj ≤ M := h_le_M Sconj hSconj_card
  have hSconj_m_card : Nat.card (Sconj.subgroupOf M) = 3 := by
    rw [card_subgroupOf_eq_of_le hSconj_le_M, hSconj_card]
  let P_Sconj : Sylow 3 M := Sylow.ofCard (Sconj.subgroupOf M)
    (by rw [hSconj_m_card, hfact3_M, pow_one])
  have hSylow_eq : P_Sconj = P_S := Subsingleton.elim P_Sconj P_S
  have hsub_eq : Sconj.subgroupOf M = S.subgroupOf M :=
    congrArg Sylow.toSubgroup hSylow_eq
  have hgs_in_Sconj : g * s * g⁻¹ ∈ Sconj := ⟨s, hs, rfl⟩
  have hgs_in_M : g * s * g⁻¹ ∈ M := hSconj_le_M hgs_in_Sconj
  have hgs_sub : (⟨g * s * g⁻¹, hgs_in_M⟩ : M) ∈ Sconj.subgroupOf M := hgs_in_Sconj
  rw [hsub_eq] at hgs_sub
  exact hgs_sub

/-- **All-Group One-Rotational Impossibility for `S(2, 6, 15 * q + 1)`**: settles all-group
one-rotational impossibility for open Handbook orders `S(2, 6, 166)`, `S(2, 6, 256)`,
`S(2, 6, 346)`, `S(2, 6, 436)`, `S(2, 6, 616)`, and `S(2, 6, 796)`. -/
theorem no_one_rotational_steiner_six_of_fifteen_mul_prime
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (q : ℕ) [hq_fact : Fact (Nat.Prime q)]
    (hq_gt5 : 5 < q)
    (hq_mod3 : q % 3 = 2)
    (hq_div15 : ∀ d : ℕ, d ∣ 15 → d % q = 1 → d = 1)
    (hcard : Fintype.card G = 15 * q) :
    ¬ ∃ blocks : Finset (Finset (Option G)), IsOneRotationalSteinerTwoDesign G 6 blocks := by
  rintro ⟨blocks, hD⟩
  have hcard_opt : Fintype.card (Option G) = 15 * q + 1 := by
    rw [Fintype.card_option, hcard]
  have hb_mul := steiner_block_count_mul (by decide : 1 ≤ 6) hD.1
  have hr_mul := steiner_replication_mul_pred (by decide : 1 ≤ 6) hD.1 (none : Option G)
  rw [hcard_opt] at hb_mul hr_mul
  have hb_mul_clean : blocks.card * 30 = (15 * q + 1) * (15 * q) := by
    simpa using hb_mul
  have hr_none : (blocks.filter (fun B => (none : Option G) ∈ B)).card = 3 * q := by
    have hrm : (blocks.filter (fun B => (none : Option G) ∈ B)).card * 5 = 15 * q := by
      simpa using hr_mul
    omega
  have hpart_none : (blocks.filter (fun B => (none : Option G) ∈ B)).card +
      (blocks.filter (fun B => (none : Option G) ∉ B)).card = blocks.card :=
    Finset.card_filter_add_card_filter_not _
  let hspec := extractFiniteBlocks_spec hD
  let finBlocks := extractFiniteBlocks blocks
  have hfin_eq : finBlocks.card = (blocks.filter (fun B => (none : Option G) ∉ B)).card :=
    hspec.2.2.2
  have hfin_mul30 : finBlocks.card * 30 + 90 * q = (15 * q + 1) * (15 * q) := by
    nlinarith
  have hall_full : ∀ B ∈ finBlocks, (blockOrbit G B).card = 15 * q := by
    intro B hB
    have hB6 : B.card = 6 := hspec.1 B hB
    have hdvd6 : Fintype.card (blockStabilizer G B) ∣ 6 := by
      rw [← hB6]; exact card_blockStabilizer_dvd_card_block B
    have hdvdG : Fintype.card (blockStabilizer G B) ∣ 15 * q := by
      rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card (blockStabilizer G B)
    have hq_odd : Odd q := hq_fact.out.odd_of_ne_two (by omega)
    have hnot_even : ¬ (2 ∣ Fintype.card (blockStabilizer G B)) := by
      intro h2
      have h2G : 2 ∣ 15 * q := dvd_trans h2 hdvdG
      rcases hq_odd with ⟨r, rfl⟩
      omega
    have hor : Fintype.card (blockStabilizer G B) = 1 ∨
        Fintype.card (blockStabilizer G B) = 3 := by
      have hle : Fintype.card (blockStabilizer G B) ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
      have hpos : 1 ≤ Fintype.card (blockStabilizer G B) := Fintype.card_pos
      interval_cases Fintype.card (blockStabilizer G B) <;> omega
    rcases hor with h1 | h3
    · have horb := card_blockOrbit_mul_stabilizer B
      rw [h1, mul_one, hcard] at horb; exact horb
    · have hnorm : (blockStabilizer G B).Normal :=
        normal_of_card_three_in_fifteen_mul_prime q hq_gt5 hq_mod3 hq_div15 hcard
          (blockStabilizer G B) (by rwa [Nat.card_eq_fintype_card])
      have hBne : B.Nonempty := Finset.card_pos.mp (by rw [hB6]; decide)
      have h16 := normal_blockStabilizer_card_eq_one_or_card finBlocks hspec.2.1 hspec.2.2.1
        hB hBne hnorm
      rw [hB6] at h16
      omega
  have hdvd_fin : (15 * q) ∣ finBlocks.card :=
    dvd_card_of_dvd_each_blockOrbit finBlocks hspec.2.1 (15 * q)
      (fun B hB => by rw [hall_full B hB])
  rcases hdvd_fin with ⟨t, ht⟩
  rw [ht] at hfin_mul30
  have hq_pos : 0 < q := hq_fact.out.pos
  have hcancel : 30 * t + 6 = 15 * q + 1 := by
    have hmul_q : (15 * q) * (30 * t + 6) = (15 * q) * (15 * q + 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 15 * q) hmul_q
  omega

/-- **Complete All-Group Point-Regular and One-Rotational Impossibility for Open Handbook Orders
`S(2, 6, 166)`, `S(2, 6, 256)`, and `S(2, 6, 346)`**. -/
theorem no_point_regular_or_one_rotational_steiner_six_small_even_handbook :
    ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
        Fintype.card G = 166 → ¬ ∃ blocks, IsPointRegularSteinerTwoDesign G 6 blocks) ∧
     (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
        Fintype.card G = 165 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 6 blocks)) ∧
    ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
        Fintype.card G = 256 → ¬ ∃ blocks, IsPointRegularSteinerTwoDesign G 6 blocks) ∧
     (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
        Fintype.card G = 255 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 6 blocks)) ∧
    ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
        Fintype.card G = 346 → ¬ ∃ blocks, IsPointRegularSteinerTwoDesign G 6 blocks) ∧
     (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
        Fintype.card G = 345 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 6 blocks)) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro _ _ _ _ h166
    exact (no_steiner_six_of_card_twice_odd_not_three_dvd
      (m := 83) (by decide) (by decide) h166).1
  · intro _ _ _ _ h165
    exact no_one_rotational_steiner_six_of_fifteen_mul_prime 11 (by decide) (by decide)
      (by intro d hd hm; have hle := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
      h165
  · intro _ _ _ _ h256
    exact no_point_regular_steiner_six_of_two_group (n := 8) (by decide) h256
  · intro _ _ _ _ h255
    exact no_one_rotational_steiner_six_of_fifteen_mul_prime 17 (by decide) (by decide)
      (by intro d hd hm; have hle := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
      h255
  · intro _ _ _ _ h346
    exact (no_steiner_six_of_card_twice_odd_not_three_dvd
      (m := 173) (by decide) (by decide) h346).1
  · intro _ _ _ _ h345
    exact no_one_rotational_steiner_six_of_fifteen_mul_prime 23 (by decide) (by decide)
      (by intro d hd hm; have hle := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
      h345

/-- **Abelian One-Rotational Impossibility for `S(2, 6, 61)`**: no finite commutative group `G` of
order `60` admits a one-rotational `S(2, 6, 61)` design. -/
theorem no_abelian_one_rotational_steiner_sixty_one_six
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 60) :
    ¬ ∃ blocks : Finset (Finset (Option G)), IsOneRotationalSteinerTwoDesign G 6 blocks := by
  classical
  rintro ⟨blocks, hD⟩
  have hcard_opt : Fintype.card (Option G) = 61 := by rw [Fintype.card_option, hcard]
  have hb_mul := steiner_block_count_mul (by decide : 1 ≤ 6) hD.1
  have hr_mul := steiner_replication_mul_pred (by decide : 1 ≤ 6) hD.1 (none : Option G)
  rw [hcard_opt] at hb_mul hr_mul
  have hb_card : blocks.card = 122 := by omega
  have hr_none : (blocks.filter (fun B => (none : Option G) ∈ B)).card = 12 := by omega
  have hpart_none : (blocks.filter (fun B => (none : Option G) ∈ B)).card +
      (blocks.filter (fun B => (none : Option G) ∉ B)).card = blocks.card :=
    Finset.card_filter_add_card_filter_not _
  let hspec := extractFiniteBlocks_spec hD
  let finBlocks := extractFiniteBlocks blocks
  have hfin_card : finBlocks.card = 110 := by
    rw [hspec.2.2.2]; omega
  have horb_size : ∀ B ∈ finBlocks, (blockOrbit G B).card = 60 ∨ (blockOrbit G B).card = 10 := by
    intro B hB
    have hB6 : B.card = 6 := hspec.1 B hB
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hnorm : (blockStabilizer G B).Normal :=
      Subgroup.normal_of_isMulCommutative (blockStabilizer G B)
    have h16 := normal_blockStabilizer_card_eq_one_or_card finBlocks hspec.2.1 hspec.2.2.1
      hB hBne hnorm
    have horb := card_blockOrbit_mul_stabilizer B
    rw [hB6] at h16
    rw [hcard] at horb
    rcases h16 with h1 | h6
    · left; rw [h1, mul_one] at horb; exact horb
    · right; rw [h6] at horb; omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨Pthree⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hSylow3_sub : Subsingleton (Sylow 3 G) := by
    refine ⟨fun Pa Pb => ?_⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Pa Pb
    rw [← hg, eq_comm, Sylow.smul_eq_iff_mem_normalizer]
    intro x
    simp
  have hfact3 : (Nat.card G).factorization 3 = 1 := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact factorization_three_mul_not_dvd 20 (by decide) (by decide)
  have hP3_card : Fintype.card (Pthree : Subgroup G) = 3 := by
    rw [← Nat.card_eq_fintype_card, Sylow.card_eq_multiplicity, hfact3, pow_one]
  obtain ⟨csub, hc_ord⟩ :=
    exists_prime_orderOf_dvd_card (G := (Pthree : Subgroup G)) 3 (by rw [hP3_card])
  let c : G := csub.1
  have hc_ne : (1 : G) ≠ c := by
    intro h1
    have hsub1 : csub = 1 := Subtype.ext h1.symm
    rw [hsub1, orderOf_one] at hc_ord
    omega
  have hshort_unique : ∀ Bfirst ∈ finBlocks, ∀ Bsecond ∈ finBlocks,
      (blockOrbit G Bfirst).card = 10 → (blockOrbit G Bsecond).card = 10 →
      blockOrbit G Bfirst = blockOrbit G Bsecond := by
    intro Bfirst hBf Bsecond hBs hof hos
    have has_pair_in_orb : ∀ B ∈ finBlocks, (blockOrbit G B).card = 10 →
        ∃ C ∈ blockOrbit G B, (1 : G) ∈ C ∧ c ∈ C := by
      intro B hB horb10
      have hB6 : B.card = 6 := hspec.1 B hB
      have hm := card_blockOrbit_mul_stabilizer B
      rw [horb10, hcard] at hm
      have hS6 : Fintype.card (blockStabilizer G B) = 6 := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      let C : Finset G := translateBlock a⁻¹ B
      have hC_in_orb : C ∈ blockOrbit G B :=
        Finset.mem_image.mpr ⟨a⁻¹, Finset.mem_univ _, rfl⟩
      have h1_C : (1 : G) ∈ C := by
        dsimp [C]; rw [mem_translateBlock, inv_inv, mul_one]; exact ha
      have h3_dvd_S : 3 ∣ Fintype.card (blockStabilizer G B) := by rw [hS6]; decide
      obtain ⟨dsub, hd_ord⟩ :=
        exists_prime_orderOf_dvd_card (G := blockStabilizer G B) 3 h3_dvd_S
      let Qthree : Sylow 3 G := Sylow.ofCard (Subgroup.zpowers (dsub : G)) (by
        have hd_g : orderOf (dsub : G) = 3 := by
          rw [Subgroup.orderOf_coe dsub]; exact hd_ord
        rw [Nat.card_zpowers, hd_g, hfact3, pow_one])
      have hQ_eq : Qthree = Pthree := hSylow3_sub.elim Qthree Pthree
      have hc_in_zpow : c ∈ Subgroup.zpowers (dsub : G) := by
        have hsub : (Qthree : Subgroup G) = (Pthree : Subgroup G) := congrArg Sylow.toSubgroup hQ_eq
        change Subgroup.zpowers (dsub : G) = (Pthree : Subgroup G) at hsub
        rw [hsub]; exact csub.2
      have hc_in_stab : c ∈ blockStabilizer G B :=
        (Subgroup.zpowers_le.mpr dsub.2) hc_in_zpow
      have hc_C : c ∈ C := by
        dsimp [C]
        rw [mem_translateBlock, inv_inv, mul_comm a c]
        exact mul_mem_of_mem_blockStabilizer hc_in_stab ha
      exact ⟨C, hC_in_orb, h1_C, hc_C⟩
    obtain ⟨Cf, hCf_orb, h1f, hcf⟩ := has_pair_in_orb Bfirst hBf hof
    obtain ⟨Cs, hCs_orb, h1s, hcs⟩ := has_pair_in_orb Bsecond hBs hos
    have hCf_fam : Cf ∈ finBlocks := by
      simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hCf_orb
      rcases hCf_orb with ⟨g, rfl⟩; exact hspec.2.1 g Bfirst hBf
    have hCs_fam : Cs ∈ finBlocks := by
      simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hCs_orb
      rcases hCs_orb with ⟨g, rfl⟩; exact hspec.2.1 g Bsecond hBs
    have hCeq : Cf = Cs := hspec.2.2.1 Cf hCf_fam Cs hCs_fam 1 c hc_ne h1f hcf h1s hcs
    rw [hCeq] at hCf_orb
    simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hCf_orb hCs_orb
    rcases hCf_orb with ⟨gf, hgf⟩
    rcases hCs_orb with ⟨gs, hgs⟩
    rw [← blockOrbit_translate gf Bfirst, hgf, ← hgs, blockOrbit_translate gs Bsecond]
  let fullFam : Finset (Finset G) := finBlocks.filter (fun B => (blockOrbit G B).card = 60)
  let shortFam : Finset (Finset G) := finBlocks.filter (fun B => (blockOrbit G B).card ≠ 60)
  have hsum_fam : fullFam.card + shortFam.card = 110 := by
    rw [← hfin_card]; exact Finset.card_filter_add_card_filter_not _
  have hfull_inv : ∀ g : G, ∀ B ∈ fullFam, translateBlock g B ∈ fullFam := by
    intro g B hB
    simp only [fullFam, Finset.mem_filter] at hB ⊢
    rw [blockOrbit_translate]
    exact ⟨hspec.2.1 g B hB.1, hB.2⟩
  have h60_dvd : 60 ∣ fullFam.card :=
    dvd_card_of_dvd_each_blockOrbit fullFam hfull_inv 60
      (fun B hB => by rw [(Finset.mem_filter.mp hB).2])
  have hshort_zero_or_ten : shortFam.card = 0 ∨ shortFam.card = 10 := by
    by_cases hemp : shortFam = ∅
    · left; rw [hemp]; rfl
    · right
      obtain ⟨Bshort, hBshort⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hBs_mem : Bshort ∈ finBlocks := (Finset.mem_filter.mp hBshort).1
      have hBs_ne60 : (blockOrbit G Bshort).card ≠ 60 := (Finset.mem_filter.mp hBshort).2
      have hBs_10 : (blockOrbit G Bshort).card = 10 := by
        rcases horb_size Bshort hBs_mem with h60 | h10
        · exact False.elim (hBs_ne60 h60)
        · exact h10
      have hshort_eq_orb : shortFam = blockOrbit G Bshort := by
        ext C
        simp only [shortFam, Finset.mem_filter]
        constructor
        · rintro ⟨hC_fin, hC_ne60⟩
          have hC_10 : (blockOrbit G C).card = 10 := by
            rcases horb_size C hC_fin with h60 | h10
            · exact False.elim (hC_ne60 h60)
            · exact h10
          have heq_orb := hshort_unique C hC_fin Bshort hBs_mem hC_10 hBs_10
          rw [← heq_orb]
          exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, translateBlock_one C⟩
        · intro hC_orb
          simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hC_orb
          rcases hC_orb with ⟨g, rfl⟩
          rw [blockOrbit_translate, hBs_10]
          exact ⟨hspec.2.1 g Bshort hBs_mem, by decide⟩
      rw [hshort_eq_orb, hBs_10]
  rcases h60_dvd with ⟨t, ht⟩
  rcases hshort_zero_or_ten with h0 | h10 <;> omega

end PillarThreeNormalStabilizerAndSylowThreeCascade

section PillarFourSylowSevenOrbitBudget

/-- **Sylow-Seven Orbit-Budget Theorem for One-Rotational `S(2, 7, 42 * t + 1)`**: for any `t ≥ 1`
with `7 ∤ t` and any finite group `G` of order `42 * t`, every one-rotational `S(2, 7, 42 * t + 1)`
design over `G` requires at least `6` distinct Sylow-`7` subgroups (`6 ≤ Nat.card (Sylow 7 G)`). -/
theorem six_le_card_sylow_seven_of_one_rotational_steiner_seven
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {t : ℕ} (ht_pos : 1 ≤ t) (ht_not7 : ¬ (7 ∣ t))
    (hcard : Fintype.card G = 42 * t)
    {blocks : Finset (Finset (Option G))}
    (hD : IsOneRotationalSteinerTwoDesign G 7 blocks) :
    6 ≤ Nat.card (Sylow 7 G) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard_opt : Fintype.card (Option G) = 42 * t + 1 := by
    rw [Fintype.card_option, hcard]
  have hb_mul := steiner_block_count_mul (by decide : 1 ≤ 7) hD.1
  have hr_mul := steiner_replication_mul_pred (by decide : 1 ≤ 7) hD.1 (none : Option G)
  rw [hcard_opt] at hb_mul hr_mul
  have hb_mul42 : blocks.card * 42 = (42 * t + 1) * (42 * t) := by
    simpa using hb_mul
  have hb_card : blocks.card = t * (42 * t + 1) := by nlinarith
  have hr_none : (blocks.filter (fun B => (none : Option G) ∈ B)).card = 7 * t := by
    have hrm : (blocks.filter (fun B => (none : Option G) ∈ B)).card * 6 = 42 * t := by
      simpa using hr_mul
    omega
  have hpart_none : (blocks.filter (fun B => (none : Option G) ∈ B)).card +
      (blocks.filter (fun B => (none : Option G) ∉ B)).card = blocks.card :=
    Finset.card_filter_add_card_filter_not _
  let hspec := extractFiniteBlocks_spec hD
  let finBlocks := extractFiniteBlocks blocks
  have hfin_card : finBlocks.card + 6 * t = 42 * t * t := by
    have hfe : finBlocks.card = (blocks.filter (fun B => (none : Option G) ∉ B)).card :=
      hspec.2.2.2
    nlinarith
  have hfact7 : (Nat.card G).factorization 7 = 1 := by
    have hnot_7_6 : ¬ (7 ∣ 6) := by decide
    have h42 : 42 * t = 7 * (6 * t) := by ring
    rw [Nat.card_eq_fintype_card, hcard, h42,
      Nat.factorization_mul (by decide) (by omega), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_self (by decide : Nat.Prime 7),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h7
        rcases (by decide : Nat.Prime 7).dvd_mul.mp h7 with h6 | ht7
        · exact hnot_7_6 h6
        · exact ht_not7 ht7)]
  have horb_size : ∀ B ∈ finBlocks,
      (blockOrbit G B).card = 42 * t ∨ (blockOrbit G B).card = 6 * t := by
    intro B hB
    have hB7 : B.card = 7 := hspec.1 B hB
    have hdvd7 : Fintype.card (blockStabilizer G B) ∣ 7 := by
      rw [← hB7]; exact card_blockStabilizer_dvd_card_block B
    have horb := card_blockOrbit_mul_stabilizer B
    rw [hcard] at horb
    rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hdvd7 with h1 | h7
    · left; rw [h1, mul_one] at horb; exact horb
    · right; nlinarith
  let fullFam : Finset (Finset G) := finBlocks.filter (fun B => (blockOrbit G B).card = 42 * t)
  let shortFam : Finset (Finset G) := finBlocks.filter (fun B => (blockOrbit G B).card ≠ 42 * t)
  have hsum_fam : fullFam.card + shortFam.card + 6 * t = 42 * t * t := by
    have hadd : fullFam.card + shortFam.card = finBlocks.card :=
      Finset.card_filter_add_card_filter_not _
    omega
  have hfull_inv : ∀ g : G, ∀ B ∈ fullFam, translateBlock g B ∈ fullFam := by
    intro g B hB
    simp only [fullFam, Finset.mem_filter] at hB ⊢
    rw [blockOrbit_translate]; exact ⟨hspec.2.1 g B hB.1, hB.2⟩
  have h42t_dvd : (42 * t) ∣ fullFam.card :=
    dvd_card_of_dvd_each_blockOrbit fullFam hfull_inv (42 * t)
      (fun B hB => by rw [(Finset.mem_filter.mp hB).2])
  let shortOrbits : Finset (Finset (Finset G)) := shortFam.image (blockOrbit G)
  have hshort_inv : ∀ g : G, ∀ B ∈ shortFam, translateBlock g B ∈ shortFam := by
    intro g B hB
    simp only [shortFam, Finset.mem_filter] at hB ⊢
    rw [blockOrbit_translate]; exact ⟨hspec.2.1 g B hB.1, hB.2⟩
  have hshort_part : shortOrbits.biUnion (fun O => O) = shortFam := by
    ext B
    simp only [shortOrbits, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨Bbase, hBbase, rfl⟩, hB⟩
      simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hB
      rcases hB with ⟨g, rfl⟩; exact hshort_inv g Bbase hBbase
    · intro hB
      exact ⟨blockOrbit G B, ⟨B, hB, rfl⟩,
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, translateBlock_one B⟩⟩
  have hshort_disj : (shortOrbits : Set (Finset (Finset G))).PairwiseDisjoint (fun O => O) := by
    intro Of hOf Os hOs hne
    simp only [Finset.mem_coe, shortOrbits, Finset.mem_image] at hOf hOs
    rcases hOf with ⟨Bf, _, rfl⟩
    rcases hOs with ⟨Bs, _, rfl⟩
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro C hCf hCs; exfalso; apply hne
    simp only [blockOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hCf hCs
    rcases hCf with ⟨gf, rfl⟩; rcases hCs with ⟨gs, heq⟩
    rw [← blockOrbit_translate gf Bf, ← heq, blockOrbit_translate gs Bs]
  have hshort_card_eq : shortFam.card = shortOrbits.card * (6 * t) := by
    have hc := congrArg Finset.card hshort_part
    rw [Finset.card_biUnion hshort_disj] at hc
    rw [← hc, Finset.sum_const_nat]
    intro O hO
    simp only [shortOrbits, Finset.mem_image] at hO
    rcases hO with ⟨B, hB, rfl⟩
    simp only [shortFam, Finset.mem_filter] at hB
    rcases horb_size B hB.1 with h42 | h6
    · exact False.elim (hB.2 h42)
    · exact h6
  have hsix_le_orbits : 6 ≤ shortOrbits.card := by
    rcases h42t_dvd with ⟨f_full, hf_full⟩
    rw [hf_full, hshort_card_eq] at hsum_fam
    have hdiv6t : 7 * f_full + shortOrbits.card + 1 = 7 * t := by
      have : (6 * t) * (7 * f_full + shortOrbits.card + 1) = (6 * t) * (7 * t) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6 * t) this
    omega
  have hex_one_in_orb : ∀ O ∈ shortOrbits, ∃ C ∈ O, (1 : G) ∈ C ∧ C ∈ finBlocks ∧
      Fintype.card (blockStabilizer G C) = 7 := by
    intro O hO
    simp only [shortOrbits, Finset.mem_image, shortFam, Finset.mem_filter] at hO
    rcases hO with ⟨B, ⟨hB_fin, hB_ne42⟩, rfl⟩
    have hB_6t : (blockOrbit G B).card = 6 * t := by
      rcases horb_size B hB_fin with h42 | h6
      · exact False.elim (hB_ne42 h42)
      · exact h6
    have hB7 : B.card = 7 := hspec.1 B hB_fin
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    let C : Finset G := translateBlock a⁻¹ B
    have hC_orb : C ∈ blockOrbit G B :=
      Finset.mem_image.mpr ⟨a⁻¹, Finset.mem_univ _, rfl⟩
    have h1_C : (1 : G) ∈ C := by
      dsimp [C]; rw [mem_translateBlock, inv_inv, mul_one]; exact ha
    have hC_fin : C ∈ finBlocks := hspec.2.1 a⁻¹ B hB_fin
    have hC_orb_eq : blockOrbit G C = blockOrbit G B := blockOrbit_translate a⁻¹ B
    have hm := card_blockOrbit_mul_stabilizer C
    rw [hC_orb_eq, hB_6t, hcard] at hm
    have hS7 : Fintype.card (blockStabilizer G C) = 7 := by
      have : (6 * t) * Fintype.card (blockStabilizer G C) = (6 * t) * 7 := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6 * t) this
    exact ⟨C, hC_orb, h1_C, hC_fin, hS7⟩
  classical
  let sylowOfOrbit : {O // O ∈ shortOrbits} → Sylow 7 G := fun O =>
    let C := Classical.choose (hex_one_in_orb O.1 O.2)
    have hC := Classical.choose_spec (hex_one_in_orb O.1 O.2)
    Sylow.ofCard (blockStabilizer G C) (by
      rw [Nat.card_eq_fintype_card, hC.2.2.2, hfact7, pow_one])
  have hinj : Function.Injective sylowOfOrbit := by
    intro Of Os heq
    have hsub_eq : (sylowOfOrbit Of : Subgroup G) = (sylowOfOrbit Os : Subgroup G) :=
      congrArg Sylow.toSubgroup heq
    let Cf := Classical.choose (hex_one_in_orb Of.1 Of.2)
    let Cs := Classical.choose (hex_one_in_orb Os.1 Os.2)
    have hCf := Classical.choose_spec (hex_one_in_orb Of.1 Of.2)
    have hCs := Classical.choose_spec (hex_one_in_orb Os.1 Os.2)
    change blockStabilizer G Cf = blockStabilizer G Cs at hsub_eq
    have : Nontrivial (blockStabilizer G Cf) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [hCf.2.2.2]; decide)
    obtain ⟨ssub, hs_ne⟩ := exists_ne (1 : blockStabilizer G Cf)
    let s : G := ssub.1
    have hs_ne1 : (1 : G) ≠ s := fun h => hs_ne (Subtype.ext h.symm)
    have hs_Cf : s ∈ Cf := by
      have := mul_mem_of_mem_blockStabilizer ssub.2 hCf.2.1
      rwa [mul_one] at this
    have hs_stab_Cs : s ∈ blockStabilizer G Cs := by rw [← hsub_eq]; exact ssub.2
    have hs_Cs : s ∈ Cs := by
      have := mul_mem_of_mem_blockStabilizer hs_stab_Cs hCs.2.1
      rwa [mul_one] at this
    have hC_eq : Cf = Cs :=
      hspec.2.2.1 Cf hCf.2.2.1 Cs hCs.2.2.1 1 s hs_ne1 hCf.2.1 hs_Cf hCs.2.1 hs_Cs
    have hnot_disj : ¬ Disjoint Of.1 Os.1 := by
      rw [Finset.not_disjoint_iff]
      exact ⟨Cf, hCf.1, hC_eq ▸ hCs.1⟩
    by_contra hne_sub
    have hne_val : Of.1 ≠ Os.1 := fun h => hne_sub (Subtype.ext h)
    exact hnot_disj (hshort_disj Of.2 Os.2 hne_val)
  rw [Nat.card_eq_fintype_card]
  have hle_sylow : shortOrbits.card ≤ Fintype.card (Sylow 7 G) := by
    rw [← Fintype.card_coe shortOrbits]
    exact Fintype.card_le_of_injective sylowOfOrbit hinj
  exact le_trans hsix_le_orbits hle_sylow

/-- **All-Group One-Rotational Impossibility Corollary for `S(2, 7, 42 * t + 1)`**: whenever no
non-trivial divisor of `6 * t` is congruent to `1 (mod 7)`, `|Sylow 7 G| = 1 < 6`, ruling out every
group `G` of order `42 * t`. -/
theorem no_one_rotational_steiner_seven_of_sylow_budget
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (t : ℕ) (ht_pos : 1 ≤ t) (ht_not7 : ¬ (7 ∣ t))
    (hdiv_only_one : ∀ d : ℕ, d ∣ (6 * t) → d % 7 = 1 → d = 1)
    (hcard : Fintype.card G = 42 * t) :
    ¬ ∃ blocks : Finset (Finset (Option G)), IsOneRotationalSteinerTwoDesign G 7 blocks := by
  rintro ⟨blocks, hD⟩
  have hge6 := six_le_card_sylow_seven_of_one_rotational_steiner_seven ht_pos ht_not7 hcard hD
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨Pseven⟩ : Nonempty (Sylow 7 G) := inferInstance
  have hfact7 : (Nat.card G).factorization 7 = 1 := by
    have hnot_7_6 : ¬ (7 ∣ 6) := by decide
    have h42 : 42 * t = 7 * (6 * t) := by ring
    rw [Nat.card_eq_fintype_card, hcard, h42,
      Nat.factorization_mul (by decide) (by omega), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_self (by decide : Nat.Prime 7),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h7
        rcases (by decide : Nat.Prime 7).dvd_mul.mp h7 with h6 | ht7
        · exact hnot_7_6 h6
        · exact ht_not7 ht7)]
  have hP7_card : Nat.card (Pseven : Subgroup G) = 7 := by
    rw [Sylow.card_eq_multiplicity, hfact7, pow_one]
  have hP7_idx : (Pseven : Subgroup G).index = 6 * t := by
    have hm := Subgroup.card_mul_index (Pseven : Subgroup G)
    rw [hP7_card, Nat.card_eq_fintype_card, hcard] at hm
    omega
  have : Subsingleton (Sylow 7 G) :=
    sylow_subsingleton_of_index_bound 7 (6 * t) Pseven hP7_idx hdiv_only_one
  have hle1 : Nat.card (Sylow 7 G) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
  omega

/-- Concrete all-group one-rotational impossibility across undecided *CRC Handbook* Table II.3.5
orders `S(2, 7, 85)`, `S(2, 7, 127)`, and `S(2, 7, 715)`. -/
theorem no_one_rotational_steiner_seven_handbook_orders :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 84 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 7 blocks) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 126 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 7 blocks) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = 714 → ¬ ∃ blocks, IsOneRotationalSteinerTwoDesign G 7 blocks) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ h84
    exact no_one_rotational_steiner_seven_of_sylow_budget 2 (by decide) (by decide)
      (by intro d hd hm; have hle := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
      h84
  · intro _ _ _ _ h126
    exact no_one_rotational_steiner_seven_of_sylow_budget 3 (by decide) (by decide)
      (by intro d hd hm; have hle := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega)
      h126
  · intro _ _ _ _ h714
    exact no_one_rotational_steiner_seven_of_sylow_budget 17 (by decide) (by decide)
      (by
        intro d hd hm
        have hfilt : (List.range 103).filter
            (fun x => (0 < x) && (102 % x == 0) && (x % 7 == 1)) = [1] := by
          decide +kernel
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
        have hlt : d < 103 := by have := Nat.le_of_dvd (by decide) hd; omega
        have hrem : 102 % d = 0 := Nat.mod_eq_zero_of_dvd hd
        have hmem : d ∈ (List.range 103).filter
            (fun x => (0 < x) && (102 % x == 0) && (x % 7 == 1)) := by
          rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hlt, ?_⟩
          simp [hpos, hrem, hm]
        rw [hfilt, List.mem_singleton] at hmem
        exact hmem)
      h714

end PillarFourSylowSevenOrbitBudget

end TruthMines.SteinerTwoDesignFrontiers
