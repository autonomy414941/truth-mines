import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.ThirteenBlockTripleCoverings.Defs

/-!
# Fourteen-Block Affine Plane Coverings and Seventeen-Point Thirteen-Block Attainment

1. **Fourteen-Block Fiber-Lifted Affine Planes (`coveringNumber3_le_fourteen`)**:
   Lifts the fourteen affine planes of $\mathbb{F}_2^3$ (`Fin 8`) along balanced fibers for all four
   residue classes of $k \bmod 4$, proving `coveringNumber3 v k ≤ 14` whenever `3 ≤ k` and
   `k ≤ v ≤ 2 * k - 2` (and hence `coveringNumber3 (2 * k - c) k ≤ 14` for all `2 ≤ c` and
   `c + 2 ≤ k`).
2. **Seventeen-Point Thirteen-Block Witness (`coveringNumber3_seventeen_nine_le_thirteen`)**:
   Kernel-checks the explicit $13$-block triple covering of `Fin 17` by $9$-element blocks, yielding
   `coveringNumber3 17 9 ≤ 13` and fractional attainment of density $17 / 9$ on `Fin 13`.
-/

set_option autoImplicit false

namespace TruthMines.ThirteenBlockTripleCoverings

open Finset

/-! ## Part 1: Fourteen Affine Planes of `Fin 8` and Fiber-Lifted Coverings -/

def bitDot3 (a b : Nat) : Nat :=
  (if Nat.testBit a 0 && Nat.testBit b 0 then 1 else 0) +
  (if Nat.testBit a 1 && Nat.testBit b 1 then 1 else 0) +
  (if Nat.testBit a 2 && Nat.testBit b 2 then 1 else 0)

def inAffinePlane8 (j : Fin 14) (x : Fin 8) : Bool :=
  Nat.beq (bitDot3 (j.val / 2 + 1) x.val % 2) (j.val % 2)

def affinePlane8 (j : Fin 14) : Finset (Fin 8) :=
  univ.filter fun x : Fin 8 => inAffinePlane8 j x = true

lemma affinePlane8_card : ∀ j : Fin 14, (affinePlane8 j).card = 4 := by
  decide

lemma affinePlane8_covers_three :
    ∀ (x y z : Fin 8), ∃ j : Fin 14,
      x ∈ affinePlane8 j ∧ y ∈ affinePlane8 j ∧ z ∈ affinePlane8 j := by
  decide

def bonusList8 : Fin 4 → List (Fin 8)
  | 0 => [0, 1]
  | 1 => [0, 1, 2, 4]
  | 2 => [0, 1, 2, 3, 4, 5]
  | 3 => [0, 1, 2, 3, 4, 5, 6, 7]

def bonusSet8 (r : Fin 4) : Finset (Fin 8) :=
  (bonusList8 r).toFinset

lemma bonusList8_length : ∀ r : Fin 4, (bonusList8 r).length = 2 * r.val + 2 := by
  decide

lemma bonusList8_nodup : ∀ r : Fin 4, (bonusList8 r).Nodup := by
  decide

lemma affinePlane8_inter_bonus_le :
    ∀ (r : Fin 4) (j : Fin 14), (affinePlane8 j ∩ bonusSet8 r).card ≤ r.val + 2 := by
  decide

def fiberProj8 {v : Nat} (m : Nat) (r : Fin 4) (hv : v ≤ 8 * m + (2 * r.val + 2))
    (p : Fin v) : Fin 8 :=
  if h : p.val < 8 * m then
    ⟨p.val % 8, Nat.mod_lt _ (by decide)⟩
  else
    (bonusList8 r)[p.val - 8 * m]'(by
      rw [bonusList8_length r]
      have hp := p.isLt
      omega)

lemma base_lifted_block_card_le {v k : Nat} (hk : 2 ≤ k) (hv : v ≤ 2 * k - 2) (j : Fin 14) :
    let m := (k - 2) / 4
    let r : Fin 4 := ⟨(k - 2) % 4, Nat.mod_lt _ (by decide)⟩
    have hv_bound : v ≤ 8 * m + (2 * r.val + 2) := by
      have _ := Nat.div_add_mod (k - 2) 4
      dsimp [m, r]
      omega
    (univ.filter fun p : Fin v => fiberProj8 m r hv_bound p ∈ affinePlane8 j).card ≤ k := by
  intro m r hv_bound
  let B := univ.filter fun p : Fin v => fiberProj8 m r hv_bound p ∈ affinePlane8 j
  let B_quot := B.filter fun p : Fin v => p.val < 8 * m
  let B_rem := B.filter fun p : Fin v => ¬ (p.val < 8 * m)
  have hB_union : B_quot ∪ B_rem = B := by
    ext x
    simp only [B_quot, B_rem, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => if hlt : x.val < 8 * m then Or.inl ⟨hx, hlt⟩ else Or.inr ⟨hx, hlt⟩⟩
  have hB_disj : Disjoint B_quot B_rem :=
    disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hB_card_split : B.card = B_quot.card + B_rem.card := by
    rw [← hB_union, card_union_of_disjoint hB_disj]
  have hquot_le : B_quot.card ≤ 4 * m := by
    by_cases hm0 : m = 0
    · have hemp : B_quot = ∅ := by
        ext p
        simp only [B_quot, mem_filter, notMem_empty, iff_false, not_and]
        intro _ hlt
        omega
      rw [hemp, card_empty, hm0]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      let g : Fin v → Fin m × Fin 8 := fun p =>
        (⟨(p.val / 8) % m, Nat.mod_lt _ hm_pos⟩, ⟨p.val % 8, Nat.mod_lt _ (by decide)⟩)
      have hg_inj : Set.InjOn g (B_quot : Set (Fin v)) := by
        intro p1 hp1 p2 hp2 hgeq
        have hlt1 : p1.val < 8 * m := (mem_filter.mp hp1).2
        have hlt2 : p2.val < 8 * m := (mem_filter.mp hp2).2
        have hd1 : p1.val / 8 < m := by omega
        have hd2 : p2.val / 8 < m := by omega
        have hq_eq : (p1.val / 8) % m = (p2.val / 8) % m :=
          congrArg (fun z => z.1.val) hgeq
        have hr_eq : p1.val % 8 = p2.val % 8 :=
          congrArg (fun z => z.2.val) hgeq
        rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hq_eq
        apply Fin.ext
        have hdm1 := Nat.div_add_mod p1.val 8
        have hdm2 := Nat.div_add_mod p2.val 8
        omega
      have hg_sub : B_quot.image g ⊆ (univ : Finset (Fin m)) ×ˢ affinePlane8 j := by
        intro z hz
        rcases mem_image.mp hz with ⟨p, hp, rfl⟩
        rcases mem_filter.mp hp with ⟨hpB, hlt⟩
        have hp_in : fiberProj8 m r hv_bound p ∈ affinePlane8 j := (mem_filter.mp hpB).2
        simp only [fiberProj8, hlt, ↓reduceDIte] at hp_in
        exact mem_product.mpr ⟨mem_univ _, hp_in⟩
      have hcard_img : B_quot.card ≤ ((univ : Finset (Fin m)) ×ˢ affinePlane8 j).card := by
        rw [← card_image_of_injOn hg_inj]
        exact card_le_card hg_sub
      rw [card_product, card_univ, Fintype.card_fin, affinePlane8_card j] at hcard_img
      linarith
  have hrem_le : B_rem.card ≤ r.val + 2 := by
    let hfun : Fin v → Fin 8 := fiberProj8 m r hv_bound
    have hfun_inj : Set.InjOn hfun (B_rem : Set (Fin v)) := by
      intro p1 hp1 p2 hp2 heq
      have hge1 : ¬ (p1.val < 8 * m) := (mem_filter.mp hp1).2
      have hge2 : ¬ (p2.val < 8 * m) := (mem_filter.mp hp2).2
      dsimp [hfun, fiberProj8] at heq
      simp only [hge1, hge2, ↓reduceDIte] at heq
      have hidx_eq : p1.val - 8 * m = p2.val - 8 * m :=
        ((bonusList8_nodup r).getElem_inj_iff).mp heq
      apply Fin.ext
      omega
    have hfun_sub : B_rem.image hfun ⊆ affinePlane8 j ∩ bonusSet8 r := by
      intro x hx
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases mem_filter.mp hp with ⟨hpB, hge⟩
      refine mem_inter.mpr ⟨(mem_filter.mp hpB).2, ?_⟩
      dsimp [hfun, fiberProj8, bonusSet8]
      simp only [hge, ↓reduceDIte, List.mem_toFinset]
      exact List.getElem_mem _
    calc
      B_rem.card = (B_rem.image hfun).card := (card_image_of_injOn hfun_inj).symm
      _ ≤ (affinePlane8 j ∩ bonusSet8 r).card := card_le_card hfun_sub
      _ ≤ r.val + 2 := affinePlane8_inter_bonus_le r j
  have hk_eq : k = 4 * m + (r.val + 2) := by
    have _ := Nat.div_add_mod (k - 2) 4
    dsimp [m, r]
    omega
  change B.card ≤ k
  omega

/-- For every `k ≥ 3` and `k ≤ v ≤ 2 * k - 2`, there exists a 14-block triple covering of `Fin v`
by `k`-element blocks. -/
theorem exists_fourteen_block_covering {v k : Nat} (hk : 3 ≤ k) (hkv : k ≤ v)
    (hv : v ≤ 2 * k - 2) :
    ∃ blocks : Fin 14 → Finset (Fin v), IsTripleCovering v k 14 blocks := by
  let m := (k - 2) / 4
  let r : Fin 4 := ⟨(k - 2) % 4, Nat.mod_lt _ (by decide)⟩
  have hv_bound : v ≤ 8 * m + (2 * r.val + 2) := by
    have _ := Nat.div_add_mod (k - 2) 4
    dsimp [m, r]
    omega
  let base (j : Fin 14) : Finset (Fin v) :=
    univ.filter fun p : Fin v => fiberProj8 m r hv_bound p ∈ affinePlane8 j
  have hpad : ∀ j : Fin 14, ∃ blk : Finset (Fin v), base j ⊆ blk ∧ blk.card = k := by
    intro j
    have hle : (base j).card ≤ k := base_lifted_block_card_le (by omega) hv j
    have huniv : k ≤ (univ : Finset (Fin v)).card := by simpa using hkv
    exact exists_superset_card_eq hle huniv
  choose blocks hblocks_sub hblocks_card using hpad
  refine ⟨blocks, hblocks_card, ?_⟩
  intro T hT
  rcases card_eq_three.mp hT with ⟨p1, p2, p3, _, _, _, rfl⟩
  rcases affinePlane8_covers_three
      (fiberProj8 m r hv_bound p1)
      (fiberProj8 m r hv_bound p2)
      (fiberProj8 m r hv_bound p3) with ⟨j, h1, h2, h3⟩
  refine ⟨j, ?_⟩
  intro p hp
  apply hblocks_sub j
  simp only [mem_insert, mem_singleton] at hp
  simp only [base, mem_filter, mem_univ, true_and]
  rcases hp with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem coveringNumber3_le_fourteen {v k : Nat} (hk : 3 ≤ k) (hkv : k ≤ v)
    (hv : v ≤ 2 * k - 2) :
    coveringNumber3 v k ≤ 14 := by
  rcases exists_fourteen_block_covering hk hkv hv with ⟨blocks, hcov⟩
  exact coveringNumber3_le_of_exists hcov

/-! ## Part 2: Explicit Seventeen-Point Thirteen-Block Covering of Block Size Nine -/

def seventeenMask : Nat → Nat
  | 0 => 31767
  | 1 => 54603
  | 2 => 87715
  | 3 => 40493
  | 4 => 73157
  | 5 => 111769
  | 6 => 14193
  | 7 => 33774
  | 8 => 84838
  | 9 => 108890
  | 10 => 60082
  | 11 => 123452
  | 12 => 27100
  | _ => 0

def maskCoversTriple17 (x y z : Nat) : Nat → Bool
  | 0 => false
  | j + 1 =>
    let m := seventeenMask j
    (Nat.testBit m x && Nat.testBit m y && Nat.testBit m z) || maskCoversTriple17 x y z j

def checkTriplesZ17 (x y : Nat) : Nat → Bool
  | 0 => true
  | z + 1 => maskCoversTriple17 x y z 13 && checkTriplesZ17 x y z

def checkTriplesY17 (x : Nat) : Nat → Bool
  | 0 => true
  | y + 1 => checkTriplesZ17 x y 17 && checkTriplesY17 x y

def checkTriplesX17 : Nat → Bool
  | 0 => true
  | x + 1 => checkTriplesY17 x 17 && checkTriplesX17 x

theorem checkTriplesX17_valid : checkTriplesX17 17 = true := by
  decide +kernel

def seventeenPointBlocks (j : Fin 13) : Finset (Fin 17) :=
  univ.filter fun x : Fin 17 => Nat.testBit (seventeenMask j.val) x.val = true

lemma seventeenPointBlocks_card : ∀ j : Fin 13, (seventeenPointBlocks j).card = 9 := by
  decide

lemma checkTriplesZ17_at {x y : Nat} :
    ∀ {n z : Nat}, checkTriplesZ17 x y n = true → z < n → maskCoversTriple17 x y z 13 = true
  | 0, _, _, hz => by omega
  | n + 1, z, h, hz => by
    simp only [checkTriplesZ17, Bool.and_eq_true] at h
    by_cases hzn : z = n
    · subst hzn; exact h.1
    · exact checkTriplesZ17_at h.2 (by omega)

lemma checkTriplesY17_at {x : Nat} :
    ∀ {n y : Nat}, checkTriplesY17 x n = true → y < n → checkTriplesZ17 x y 17 = true
  | 0, _, _, hy => by omega
  | n + 1, y, h, hy => by
    simp only [checkTriplesY17, Bool.and_eq_true] at h
    by_cases hyn : y = n
    · subst hyn; exact h.1
    · exact checkTriplesY17_at h.2 (by omega)

lemma checkTriplesX17_at :
    ∀ {n x : Nat}, checkTriplesX17 n = true → x < n → checkTriplesY17 x 17 = true
  | 0, _, _, hx => by omega
  | n + 1, x, h, hx => by
    simp only [checkTriplesX17, Bool.and_eq_true] at h
    by_cases hxn : x = n
    · subst hxn; exact h.1
    · exact checkTriplesX17_at h.2 (by omega)

lemma maskCoversTriple17_extract {x y z : Nat} :
    ∀ {n : Nat}, maskCoversTriple17 x y z n = true →
      ∃ j < n,
        Nat.testBit (seventeenMask j) x = true ∧
        Nat.testBit (seventeenMask j) y = true ∧
        Nat.testBit (seventeenMask j) z = true
  | 0, h => by simp [maskCoversTriple17] at h
  | j + 1, h => by
    simp only [maskCoversTriple17, Bool.or_eq_true, Bool.and_eq_true, and_assoc] at h
    rcases h with ⟨hx, hy, hz⟩ | hprev
    · exact ⟨j, Nat.lt_succ_self j, hx, hy, hz⟩
    · rcases maskCoversTriple17_extract hprev with ⟨i, hi, hx, hy, hz⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hx, hy, hz⟩

theorem seventeenPointBlocks_isTripleCovering :
    IsTripleCovering 17 9 13 seventeenPointBlocks := by
  refine ⟨seventeenPointBlocks_card, ?_⟩
  intro T hT
  rcases card_eq_three.mp hT with ⟨x, y, z, _, _, _, rfl⟩
  have hcov : maskCoversTriple17 x.val y.val z.val 13 = true :=
    checkTriplesZ17_at
      (checkTriplesY17_at (checkTriplesX17_at checkTriplesX17_valid x.isLt) y.isLt)
      z.isLt
  rcases maskCoversTriple17_extract hcov with ⟨j, hj, hx, hy, hz⟩
  refine ⟨⟨j, hj⟩, ?_⟩
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  simp only [seventeenPointBlocks, mem_filter, mem_univ, true_and]
  rcases hp with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

theorem coveringNumber3_seventeen_nine_le_thirteen :
    coveringNumber3 17 9 ≤ 13 :=
  coveringNumber3_le_of_exists seventeenPointBlocks_isTripleCovering

theorem fractional_seventeen_ninths_attained {K : ℝ} (hK : 0 < K) :
    ∃ (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ),
      IsThreeWiseIntersecting S ∧
      IsFeasibleWeighting S w K ∧
      ∑ s ∈ S, w s = (17 : ℝ) / 9 * K := by
  rcases tripleCovering_induces_feasibleWeighting (by decide) (by decide) (le_refl 13)
      seventeenPointBlocks_isTripleCovering with ⟨S, w0, h3, hfeas0, hsum0⟩
  let w : Finset (Fin 13) → ℝ := fun s => (K / 9) * w0 s
  refine ⟨S, w, h3, ?_, ?_⟩
  · constructor
    · intro s hs
      dsimp [w]
      exact mul_nonneg (by positivity) (hfeas0.1 s hs)
    · intro i
      dsimp [labelLoad, w]
      rw [← mul_sum]
      have hi := hfeas0.2 i
      dsimp [labelLoad] at hi
      have hK_nn : 0 ≤ K / 9 := by linarith
      calc
        K / 9 * ∑ s ∈ S.filter (i ∈ ·), w0 s ≤ K / 9 * (9 : ℝ) :=
          mul_le_mul_of_nonneg_left (by simpa using hi) hK_nn
        _ = K := by linarith
  · dsimp [w]
    rw [← mul_sum, hsum0]
    norm_num
    linarith

end TruthMines.ThirteenBlockTripleCoverings
