import TruthMines.GaussGroupFunction.Defs
import TruthMines.GaussGroupFunction.Embedding
import TruthMines.GaussGroupFunction.ModularGroup
import TruthMines.GaussGroupFunction.PGroupClassification
import TruthMines.GaussGroupFunction.ZGroupFormula
import TruthMines.GaussGroupFunction.SemidirectMonotonicity
import TruthMines.GaussGroupFunction.CyclicMaximalSylowTwo

/-!
# Classification of Finite Supersolvable Groups with Abelian Odd Sylow Subgroups Satisfying `gaussFun < 3`

Advances Problem 7.2 and Conjecture 7.1 (`conj:below-72`, below `3`) of Alejandro Rey Sanchez,
*Accumulation points and small values of the group-theoretical Gauss function*
(`arXiv:2611.36760v1`, November 2026), by classifying all finite supersolvable groups with
abelian odd Sylow subgroups (and in particular all finite supersolvable groups whose odd part of
`|G|` is cube-free) satisfying `gaussFun G < 3`:

* **Main theorem** (`supersolvable_abelianOddSylow_gaussFun_lt_three_iff`, together with
  `supersolvable_abelianOddSylow_gaussFun_values_lt_three`,
  `supersolvable_and_abelianOddSylow_and_gaussFun_lt_three_iff`, and
  `supersolvable_cubeFreeOdd_gaussFun_lt_three_iff`): for any finite supersolvable group `G`
  whose odd-prime Sylow subgroups are commutative, `gaussFun G < 3` holds if and only if `G`
  belongs to the four candidate families of Problem 7.2 (`IsBelowThreeGroup G`). Every such group
  has `gaussFun G ∈ {1, 2} ∪ {3 - 2 ^ (-k) | k ≥ 1}`, and conversely all four families satisfy
  `IsSupersolvable G` (`belowThreeGroup_isSupersolvable`) and cyclic odd Sylow subgroups
  (`belowThreeGroup_oddSylowCyclic`).
* **Supporting infrastructure** used directly in the inductive proof:
  1. Intrinsic Burnside–Roquette classification of finite `2`-groups possessing a cyclic subgroup
     of index at most `2` (`twoGroup_exists_cyclic_index_le_two_iff`) and the resulting reduction
     when all odd Sylow subgroups are cyclic (`oddSylowCyclic_cyclicIndexLeTwoSylowTwo_gaussFun_lt_three_iff`).
  2. Quotient-projected central-`Z_p × Z_p` embedding lower bound
     (`noncyclic_central_elemAb_two_quot_cyclic_sum_ge`) bounding the automorphism sum over
     noncyclic subgroups `K ≤ G` whose projection modulo a normal subgroup `P_sub ◁ G` is cyclic.
  3. Textbook `IsSupersolvable G` (closure under subgroups, quotients, equivalences,
     cyclic-by-cyclic extensions, and direct products with a cyclic group) and Zappa's theorem
     that the Sylow subgroup for the largest prime divisor of `|G|` is normal in `G`
     (`normal_sylow_of_max_prime_of_isSupersolvable`).
-/

set_option autoImplicit false

namespace GaussGroupFunction

open scoped BigOperators

/-! ### Section 1: Intrinsic classification of finite `2`-groups with a cyclic subgroup of index `≤ 2` -/

private theorem exists_cyclic_index_le_two_of_mulEquiv {H P : Type*} [Group H] [Fintype H]
    [Group P] [Fintype P] (e : H ≃* P)
    (hH : ∃ A : Subgroup H, IsCyclic A ∧ A.index ≤ 2) :
    ∃ B : Subgroup P, IsCyclic B ∧ B.index ≤ 2 := by
  obtain ⟨A, hAcyc, hAidx⟩ := hH
  refine ⟨A.map e.toMonoidHom, ?_, ?_⟩
  · exact (isCyclic_iff_of_mulEquiv
      (Subgroup.equivMapOfInjective A e.toMonoidHom e.injective)).mp hAcyc
  · have hlagA := Subgroup.card_mul_index A
    have hlagB := Subgroup.card_mul_index (A.map e.toMonoidHom)
    have hcardAB : Nat.card (A.map e.toMonoidHom) = Nat.card A :=
      (Nat.card_congr (Subgroup.equivMapOfInjective A e.toMonoidHom e.injective).toEquiv).symm
    have hcardHP : Nat.card P = Nat.card H := (Nat.card_congr e.toEquiv).symm
    rw [hcardAB, hcardHP, ← hlagA] at hlagB
    have hpos : 0 < Nat.card A := Nat.card_pos
    have heq : (A.map e.toMonoidHom).index = A.index := Nat.eq_of_mul_eq_mul_left hpos hlagB
    omega

private theorem exists_cyclic_index_le_two_of_range {M G : Type*} [Group M] [Fintype M]
    [Group G] [Fintype G] [IsCyclic M] (φ : M →* G) (hinj : Function.Injective φ)
    (hcard : Fintype.card G = 2 * Fintype.card M) :
    ∃ A : Subgroup G, IsCyclic A ∧ A.index ≤ 2 := by
  refine ⟨φ.range, (isCyclic_iff_of_mulEquiv (MonoidHom.ofInjective hinj)).mp inferInstance, ?_⟩
  have hlag := Subgroup.card_mul_index φ.range
  have hrcard : Nat.card φ.range = Fintype.card M := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_eq_fintype_card]
  rw [hrcard, Nat.card_eq_fintype_card, hcard, mul_comm 2 (Fintype.card M)] at hlag
  have hpos : 0 < Fintype.card M := Fintype.card_pos
  have hidx : φ.range.index = 2 := Nat.eq_of_mul_eq_mul_left hpos hlag
  omega

private theorem normal_of_index_two {P : Type*} [Group P] [Fintype P] {A : Subgroup P}
    (hidx : A.index = 2) : A.Normal := by
  constructor
  intro a ha g
  by_cases hg : g ∈ A
  · exact A.mul_mem (A.mul_mem hg ha) (A.inv_mem hg)
  · have hquot_card : Nat.card (P ⧸ A) = 2 := by
      rw [← Subgroup.index_eq_card]; exact hidx
    have h1_ne_g : (QuotientGroup.mk 1 : P ⧸ A) ≠ QuotientGroup.mk g := by
      intro hEq
      have hmem : (1 : P)⁻¹ * g ∈ A := QuotientGroup.leftRel_apply.mp (Quotient.exact' hEq)
      rw [inv_one, one_mul] at hmem
      exact hg hmem
    have hall : ∀ q : P ⧸ A, q = QuotientGroup.mk 1 ∨ q = QuotientGroup.mk g := by
      intro q
      by_contra hnot
      push Not at hnot
      let f : Fin 3 → P ⧸ A := ![QuotientGroup.mk 1, QuotientGroup.mk g, q]
      have hfinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact absurd hij h1_ne_g
        · exact absurd hij.symm hnot.1
        · exact absurd hij.symm h1_ne_g
        · exact absurd hij.symm hnot.2
        · exact absurd hij hnot.1
        · exact absurd hij hnot.2
      let : Fintype (P ⧸ A) := Fintype.ofFinite (P ⧸ A)
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hquot_card] at hle
      omega
    have hginv_not : g⁻¹ ∉ A := fun hgi => hg (by simpa using A.inv_mem hgi)
    have hginv_eq_g : (QuotientGroup.mk g⁻¹ : P ⧸ A) = QuotientGroup.mk g := by
      rcases hall (QuotientGroup.mk g⁻¹) with h1 | hg'
      · exfalso
        have hmem : (1 : P)⁻¹ * g⁻¹ ∈ A :=
          QuotientGroup.leftRel_apply.mp (Quotient.exact' h1.symm)
        rw [inv_one, one_mul] at hmem
        exact hginv_not hmem
      · exact hg'
    have hg2_mem : g * g ∈ A := by
      have hm : (g⁻¹)⁻¹ * g ∈ A :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact' hginv_eq_g)
      simpa using hm
    have haginv_not : a * g⁻¹ ∉ A := fun hag =>
      hginv_not (by simpa [← mul_assoc] using A.mul_mem (A.inv_mem ha) hag)
    have haginv_eq_g : (QuotientGroup.mk (a * g⁻¹) : P ⧸ A) = QuotientGroup.mk g := by
      rcases hall (QuotientGroup.mk (a * g⁻¹)) with h1 | hg'
      · exfalso
        have hmem : (1 : P)⁻¹ * (a * g⁻¹) ∈ A :=
          QuotientGroup.leftRel_apply.mp (Quotient.exact' h1.symm)
        rw [inv_one, one_mul] at hmem
        exact haginv_not hmem
      · exact hg'
    have hginv_aginv : g⁻¹ * (a * g⁻¹) ∈ A :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact' haginv_eq_g.symm)
    have hprod := A.mul_mem hg2_mem hginv_aginv
    have heq : (g * g) * (g⁻¹ * (a * g⁻¹)) = g * a * g⁻¹ := by group
    rwa [heq] at hprod

private theorem pow_add_mod_eq_mul {G : Type*} [Group G] {a : G} {N : ℕ}
    (hN : a ^ N = 1) (x y : ℕ) : a ^ ((x + y) % N) = a ^ x * a ^ y := by
  have hdiv : x + y = (x + y) % N + N * ((x + y) / N) := (Nat.mod_add_div (x + y) N).symm
  calc a ^ ((x + y) % N)
      = a ^ ((x + y) % N) * (a ^ N) ^ ((x + y) / N) := by rw [hN, one_pow, mul_one]
    _ = a ^ ((x + y) % N + N * ((x + y) / N)) := by rw [pow_add, pow_mul]
    _ = a ^ (x + y) := by rw [← hdiv]
    _ = a ^ x * a ^ y := pow_add a x y

private theorem pow_mod_eq_pow {G : Type*} [Group G] {a : G} {N : ℕ}
    (hN : a ^ N = 1) (x : ℕ) : a ^ (x % N) = a ^ x := by
  simpa using pow_add_mod_eq_mul hN x 0

private theorem zmod2_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 := by
   revert s; decide

private theorem kleinFour_pow_two
    (z : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : z ^ 2 = 1 := by
  revert z; decide

private noncomputable def mulEquivTwoPowMulTwo {P : Type*} [Group P] [Fintype P] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card P = 2 ^ (m + 1)) (a b : P)
    (ha_ord : orderOf a = 2 ^ m) (hb_not : b ∉ Subgroup.zpowers a)
    (hb2 : b ^ 2 = 1) (hcomm : b * a = a * b) :
    P ≃* (Multiplicative (ZMod (2 ^ m)) × Multiplicative (ZMod 2)) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hapow : a ^ (2 ^ m) = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have hc_pow : ∀ x y : ℕ, b ^ x * a ^ y = a ^ y * b ^ x := fun x y =>
    (Commute.pow_pow hcomm x y).eq
  let f : (Multiplicative (ZMod (2 ^ m)) × Multiplicative (ZMod 2)) →* P :=
    { toFun := fun g => a ^ (Multiplicative.toAdd g.1).val * b ^ (Multiplicative.toAdd g.2).val
      map_one' := by simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        have ha_add : a ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val =
            a ^ (Multiplicative.toAdd g₁.1).val * a ^ (Multiplicative.toAdd g₂.1).val := by
          change a ^ (Multiplicative.toAdd g₁.1 + Multiplicative.toAdd g₂.1).val = _
          rw [ZMod.val_add]
          exact pow_add_mod_eq_mul hapow _ _
        have hb_add : b ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val =
            b ^ (Multiplicative.toAdd g₁.2).val * b ^ (Multiplicative.toAdd g₂.2).val := by
          change b ^ (Multiplicative.toAdd g₁.2 + Multiplicative.toAdd g₂.2).val = _
          rw [ZMod.val_add]
          exact pow_add_mod_eq_mul hb2 _ _
        rw [Prod.fst_mul, Prod.snd_mul, ha_add, hb_add]
        calc (a ^ (Multiplicative.toAdd g₁.1).val * a ^ (Multiplicative.toAdd g₂.1).val) *
              (b ^ (Multiplicative.toAdd g₁.2).val * b ^ (Multiplicative.toAdd g₂.2).val)
            = a ^ (Multiplicative.toAdd g₁.1).val *
                (a ^ (Multiplicative.toAdd g₂.1).val * b ^ (Multiplicative.toAdd g₁.2).val) *
                b ^ (Multiplicative.toAdd g₂.2).val := by group
          _ = a ^ (Multiplicative.toAdd g₁.1).val *
                (b ^ (Multiplicative.toAdd g₁.2).val * a ^ (Multiplicative.toAdd g₂.1).val) *
                b ^ (Multiplicative.toAdd g₂.2).val := by rw [← hc_pow]
          _ = (a ^ (Multiplicative.toAdd g₁.1).val * b ^ (Multiplicative.toAdd g₁.2).val) *
                (a ^ (Multiplicative.toAdd g₂.1).val * b ^ (Multiplicative.toAdd g₂.2).val) := by
              group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    rintro ⟨x, y⟩
    constructor
    · intro hfg
      change a ^ (Multiplicative.toAdd x).val * b ^ (Multiplicative.toAdd y).val = 1 at hfg
      have hy_cases : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 :=
        zmod2_eq_zero_or_one (Multiplicative.toAdd y)
      rcases hy_cases with hy0 | hy1
      · rw [hy0, ZMod.val_zero, pow_zero, mul_one] at hfg
        have hdvd0 := orderOf_dvd_of_pow_eq_one hfg
        rw [ha_ord] at hdvd0
        have hlt : (Multiplicative.toAdd x).val < 2 ^ m := (Multiplicative.toAdd x).val_lt
        have hx0 : (Multiplicative.toAdd x).val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd0 hlt
        exact Prod.ext (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hx0))
          (Multiplicative.toAdd.injective hy0)
      · exfalso
        rw [hy1, show (1 : ZMod 2).val = 1 from rfl, pow_one] at hfg
        apply hb_not
        refine ⟨-((Multiplicative.toAdd x).val : ℤ), ?_⟩
        change a ^ (-((Multiplicative.toAdd x).val : ℤ)) = b
        rw [zpow_neg, zpow_natCast]
        calc (a ^ (Multiplicative.toAdd x).val)⁻¹
            = (a ^ (Multiplicative.toAdd x).val)⁻¹ * (a ^ (Multiplicative.toAdd x).val * b) := by
              rw [hfg, mul_one]
          _ = b := by group
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (Multiplicative (ZMod (2 ^ m)) × Multiplicative (ZMod 2)) =
      Fintype.card P := by
    simp [ZMod.card, hcard, pow_succ]
  have _ := hm
  exact (MulEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)).symm

private noncomputable def mulEquivDihedralFour {P : Type*} [Group P] [Fintype P]
    (hcard : Fintype.card P = 8) (a b : P) (ha_ord : orderOf a = 4)
    (hb_not : b ∉ Subgroup.zpowers a) (hb2 : b ^ 2 = 1) (hconj : b * a * b⁻¹ = a ^ 3) :
    P ≃* DihedralGroup 4 := by
  have hapow : a ^ 4 = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have hba : b * a = a ^ 3 * b := by
    calc b * a = (b * a * b⁻¹) * b := by group
      _ = a ^ 3 * b := by rw [hconj]
  have hab : a * b = b * a ^ 3 := by
    have ha4 : a * a ^ 3 = 1 := by rw [← pow_succ']; exact hapow
    calc a * b = (a * b) * (a * a ^ 3) := by rw [ha4, mul_one]
      _ = a * (b * a) * a ^ 3 := by group
      _ = a * (a ^ 3 * b) * a ^ 3 := by rw [hba]
      _ = (a * a ^ 3) * b * a ^ 3 := by group
      _ = b * a ^ 3 := by rw [ha4, one_mul]
  have hapow_b : ∀ k : ℕ, a ^ k * b = b * (a ^ 3) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 1) * b = a ^ k * (a * b) := by rw [pow_succ, mul_assoc]
        _ = a ^ k * (b * a ^ 3) := by rw [hab]
        _ = (a ^ k * b) * a ^ 3 := by rw [mul_assoc]
        _ = b * (a ^ 3) ^ k * a ^ 3 := by rw [ih]
        _ = b * (a ^ 3) ^ (k + 1) := by rw [mul_assoc, ← pow_succ (a ^ 3) k]
  have hneg_pow : ∀ i : ZMod 4, (a ^ 3) ^ i.val = a ^ (-i).val := by
    intro i
    rw [← pow_mul, ← pow_mod_eq_pow hapow (3 * i.val)]
    congr 1
    fin_cases i <;> decide
  have ha_sub : ∀ i j : ZMod 4, a ^ (-i).val * a ^ j.val = a ^ (j - i).val := by
    intro i j
    rw [sub_eq_add_neg, add_comm, ZMod.val_add]
    exact (pow_add_mod_eq_mul hapow _ _).symm
  let f : DihedralGroup 4 →* P :=
    { toFun := fun g =>
        match g with
        | DihedralGroup.r i => a ^ i.val
        | DihedralGroup.sr j => b * a ^ j.val
      map_one' := by change a ^ (0 : ZMod 4).val = 1; simp
      map_mul' := fun g₁ g₂ => by
        cases g₁ with
        | r i =>
          cases g₂ with
          | r j =>
            change a ^ (i + j).val = a ^ i.val * a ^ j.val
            rw [ZMod.val_add]; exact pow_add_mod_eq_mul hapow _ _
          | sr j =>
            change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
            rw [← mul_assoc, hapow_b, hneg_pow, mul_assoc, ha_sub]
        | sr i =>
          cases g₂ with
          | r j =>
            change b * a ^ (i + j).val = (b * a ^ i.val) * a ^ j.val
            rw [mul_assoc, ZMod.val_add, pow_add_mod_eq_mul hapow]
          | sr j =>
            change a ^ (j - i).val = (b * a ^ i.val) * (b * a ^ j.val)
            calc a ^ (j - i).val = a ^ (-i).val * a ^ j.val := (ha_sub i j).symm
              _ = (b * b) * ((a ^ 3) ^ i.val * a ^ j.val) := by
                rw [← sq, hb2, one_mul, hneg_pow]
              _ = b * ((b * (a ^ 3) ^ i.val) * a ^ j.val) := by group
              _ = b * ((a ^ i.val * b) * a ^ j.val) := by rw [← hapow_b]
              _ = (b * a ^ i.val) * (b * a ^ j.val) := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      cases g with
      | r i =>
        change a ^ i.val = 1 at hfg
        have hdvd := orderOf_dvd_of_pow_eq_one hfg
        rw [ha_ord] at hdvd
        have hi0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd i.val_lt
        rw [(ZMod.val_eq_zero i).mp hi0]; rfl
      | sr j =>
        exfalso
        change b * a ^ j.val = 1 at hfg
        apply hb_not
        refine ⟨-(j.val : ℤ), ?_⟩
        change a ^ (-(j.val : ℤ)) = b
        rw [zpow_neg, zpow_natCast]
        calc (a ^ j.val)⁻¹ = b * a ^ j.val * (a ^ j.val)⁻¹ := by rw [hfg, one_mul]
          _ = b := by group
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (DihedralGroup 4) = Fintype.card P := by
    rw [DihedralGroup.card, hcard]
  exact (MulEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)).symm

private noncomputable def mulEquivModularTwo {P : Type*} [Group P] [Fintype P] {m : ℕ}
    (hm : 3 ≤ m) (hcard : Fintype.card P = 2 ^ (m + 1)) (a b : P)
    (ha_ord : orderOf a = 2 ^ m) (hb_not : b ∉ Subgroup.zpowers a)
    (hb2 : b ^ 2 = 1) (hconj : b * a * b⁻¹ = a ^ (1 + 2 ^ (m - 1))) :
    P ≃* ModularPGroup 2 (m + 1) := by
  let N := m + 1 - 1
  have hN : N = m := Nat.add_sub_cancel m 1
  have : NeZero (2 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have hapow : a ^ (2 ^ N) = 1 := by
    rw [hN]; exact ha_ord ▸ pow_orderOf_eq_one a
  have hba_pow : ∀ k : ℕ, b * a ^ k = a ^ (k * (1 + 2 ^ (m - 1))) * b := by
    intro k
    calc b * a ^ k = (b * a ^ k * b⁻¹) * b := by group
      _ = (b * a * b⁻¹) ^ k * b := by rw [← conj_pow]
      _ = a ^ (k * (1 + 2 ^ (m - 1))) * b := by rw [hconj, ← pow_mul, mul_comm]
  have htwist0 : modTwist 2 (m + 1) 0 = 1 := by
    unfold modTwist; split_ifs <;> simp
  have htwist1 : modTwist 2 (m + 1) 1 = (((1 + 2 ^ (m - 1) : ℕ) : ZMod (2 ^ N))) := by
    unfold modTwist
    have hcond : 3 ≤ m + 1 ∧ 0 < 2 := ⟨by omega, by decide⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    have hsub2 : m + 1 - 2 = m - 1 := by omega
    rw [hsub2, show (1 : ZMod 2).val = 1 from rfl]
    push_cast
    ring
  let f : ModularPGroup 2 (m + 1) →* P :=
    { toFun := fun g => a ^ g.fst.val * b ^ g.snd.val
      map_one' := by
        change a ^ (0 : ZMod (2 ^ N)).val * b ^ (0 : ZMod 2).val = 1
        simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        change a ^ (g₁.fst + g₂.fst * modTwist 2 (m + 1) g₁.snd).val *
            b ^ (g₁.snd + g₂.snd).val =
          (a ^ g₁.fst.val * b ^ g₁.snd.val) * (a ^ g₂.fst.val * b ^ g₂.snd.val)
        rcases zmod2_eq_zero_or_one g₁.snd with hs₀ | hs₁
        · rw [hs₀, htwist0, mul_one, zero_add, ZMod.val_zero, pow_zero, mul_one,
            ZMod.val_add, pow_add_mod_eq_mul hapow, mul_assoc]
        · rw [hs₁, htwist1]
          have hcast_mul : (g₂.fst * ((1 + 2 ^ (m - 1) : ℕ) : ZMod (2 ^ N))).val =
              (g₂.fst.val * (1 + 2 ^ (m - 1))) % (2 ^ N) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val g₂.fst, ← Nat.cast_mul, ZMod.val_natCast]
          have hb_sum : b ^ ((1 : ZMod 2) + g₂.snd).val = b * b ^ g₂.snd.val := by
            rcases zmod2_eq_zero_or_one g₂.snd with hs₂0 | hs₂1
            · rw [hs₂0, add_zero, ZMod.val_zero, pow_zero, mul_one,
                show (1 : ZMod 2).val = 1 from rfl, pow_one]
            · rw [hs₂1]
              rw [show (1 + 1 : ZMod 2) = 0 by decide, ZMod.val_zero, pow_zero,
                show (1 : ZMod 2).val = 1 from rfl, pow_one, ← sq, hb2]
          rw [ZMod.val_add, pow_add_mod_eq_mul hapow, hcast_mul, pow_mod_eq_pow hapow,
            hb_sum, show (1 : ZMod 2).val = 1 from rfl, pow_one]
          calc a ^ g₁.fst.val * a ^ (g₂.fst.val * (1 + 2 ^ (m - 1))) * (b * b ^ g₂.snd.val)
              = a ^ g₁.fst.val * (a ^ (g₂.fst.val * (1 + 2 ^ (m - 1))) * b) *
                  b ^ g₂.snd.val := by group
            _ = a ^ g₁.fst.val * (b * a ^ g₂.fst.val) * b ^ g₂.snd.val := by rw [← hba_pow]
            _ = (a ^ g₁.fst.val * b) * (a ^ g₂.fst.val * b ^ g₂.snd.val) := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    rintro ⟨x, y⟩
    constructor
    · intro hfg
      change a ^ x.val * b ^ y.val = 1 at hfg
      rcases zmod2_eq_zero_or_one y with rfl | rfl
      · rw [ZMod.val_zero, pow_zero, mul_one] at hfg
        have hdvd := orderOf_dvd_of_pow_eq_one hfg
        rw [ha_ord] at hdvd
        have hlt : x.val < 2 ^ m := by simpa [N, hN] using x.val_lt
        have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact ModularPGroup.ext ((ZMod.val_eq_zero x).mp hx0) rfl
      · exfalso
        rw [show (1 : ZMod 2).val = 1 from rfl, pow_one] at hfg
        apply hb_not
        refine ⟨-(x.val : ℤ), ?_⟩
        change a ^ (-(x.val : ℤ)) = b
        rw [zpow_neg, zpow_natCast]
        calc (a ^ x.val)⁻¹ = (a ^ x.val)⁻¹ * (a ^ x.val * b) := by rw [hfg, mul_one]
          _ = b := by group
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (ModularPGroup 2 (m + 1)) = Fintype.card P := by
    rw [card_modularPGroup (by omega), hcard]
  exact (MulEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)).symm

/-- **Intrinsic Burnside–Roquette classification of finite `2`-groups possessing a cyclic subgroup
of index at most `2`:** a finite `2`-group `P` admits a cyclic subgroup `A ≤ P` with `A.index ≤ 2`
if and only if `P` is cyclic, `Z_{2^k} × Z_2` (`k ≥ 1`), `ModularPGroup 2 n` (`n ≥ 4`),
`DihedralGroup (2 ^ (n - 1))` (`n ≥ 3`), `QuaternionGroup (2 ^ (n - 2))` (`n ≥ 3`), or
`SemidihedralGroup n` (`n ≥ 4`). -/
theorem twoGroup_exists_cyclic_index_le_two_iff {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup 2 P) :
    (∃ A : Subgroup P, IsCyclic A ∧ A.index ≤ 2) ↔
      IsCyclic P ∨
      (∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) ∨
      (∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n)) ∨
      (∃ n ≥ 3, Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
      (∃ n ≥ 3, Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
      (∃ n ≥ 4, Nonempty (P ≃* SemidihedralGroup n)) := by
  classical
  constructor
  · rintro ⟨A, hAcyc, hAidx⟩
    by_cases hcyc : IsCyclic P
    · exact Or.inl hcyc
    · have hidx_pos : 0 < A.index := Subgroup.index_ne_zero_of_finite.pos
      have hidx_ne1 : A.index ≠ 1 := by
        intro h1
        have htop : A = ⊤ := Subgroup.index_eq_one.mp h1
        exact hcyc ((isCyclic_iff_of_mulEquiv
          ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)).mp hAcyc)
      have hidx2 : A.index = 2 := by omega
      have hAnorm : A.Normal := normal_of_index_two hidx2
      by_cases hexE : ∃ E : Subgroup P, E.Normal ∧
          Nonempty (E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
      · obtain ⟨E, hEnorm, ⟨eE⟩⟩ := hexE
        obtain ⟨m, hm_card⟩ := (hP.to_subgroup A).exists_card_eq
        have hP_card : Fintype.card P = 2 ^ (m + 1) := by
          have hlag := Subgroup.card_mul_index A
          rw [hm_card, hidx2, Nat.card_eq_fintype_card, ← pow_succ] at hlag
          exact hlag.symm
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have h0 : m = 0 := by omega
          subst h0
          have hcard2 : Nat.card P = 2 := by rw [Nat.card_eq_fintype_card, hP_card]; rfl
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          exact hcyc (isCyclic_of_prime_card hcard2)
        obtain ⟨a₀, ha₀_gen⟩ := hAcyc.exists_generator
        let a : P := a₀.1
        have ha_ord : orderOf a = 2 ^ m := by
          change orderOf (a₀ : P) = 2 ^ m
          rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers ha₀_gen, hm_card]
        have hA_eq : A = Subgroup.zpowers a := by
          refine le_antisymm ?_ (Subgroup.zpowers_le.mpr a₀.2)
          intro x hx
          obtain ⟨k, hk⟩ := ha₀_gen ⟨x, hx⟩
          exact ⟨k, congrArg Subtype.val hk⟩
        have hE_sq : ∀ x ∈ E, x ^ 2 = 1 := by
          intro x hx
          have h1 : (eE ⟨x, hx⟩) ^ 2 = 1 := kleinFour_pow_two (eE ⟨x, hx⟩)
          have h2 : (⟨x, hx⟩ : E) ^ 2 = 1 := eE.injective (by rw [map_pow, h1, map_one])
          exact congrArg Subtype.val h2
        have hE_card : Nat.card E = 4 := by
          rw [Nat.card_congr eE.toEquiv, Nat.card_eq_fintype_card]; decide
        have hnot_EA : ¬ E ≤ A := by
          intro hle
          let emb : E → {x : A // x ^ 2 = 1} := fun x =>
            ⟨⟨x.1, hle x.2⟩, Subtype.ext (hE_sq x.1 x.2)⟩
          have hinj : Function.Injective emb := fun x₁ x₂ h =>
            Subtype.ext (congrArg (fun z : {x : A // x ^ 2 = 1} => z.1.1) h)
          have hle_card := Nat.card_le_card_of_injective emb hinj
          have hcyc_le : Nat.card {x : A // x ^ 2 = 1} ≤ 2 := by
            rw [Nat.card_eq_fintype_card]
            simpa [Fintype.card_subtype] using
              IsCyclic.card_pow_eq_one_le (α := A) (by decide : 0 < 2)
          omega
        have hex_b : ∃ b ∈ E, b ∉ A := by
          by_contra hall
          push Not at hall
          exact hnot_EA hall
        obtain ⟨b, hbE, hb_notA⟩ := hex_b
        have hb_not : b ∉ Subgroup.zpowers a := hA_eq ▸ hb_notA
        have hb2 : b ^ 2 = 1 := hE_sq b hbE
        -- `[b, a] = (b * a * b⁻¹) * a⁻¹ ∈ E ⊓ A`, hence `[b, a] ^ 2 = 1`.
        let c : P := (b * a * b⁻¹) * a⁻¹
        have hcA : c ∈ A :=
          A.mul_mem (hAnorm.conj_mem a a₀.2 b) (A.inv_mem a₀.2)
        have hcE : c ∈ E := by
          have hconjE : a * b⁻¹ * a⁻¹ ∈ E := hEnorm.conj_mem b⁻¹ (E.inv_mem hbE) a
          have heq : c = b * (a * b⁻¹ * a⁻¹) := by simp [c, mul_assoc]
          rw [heq]
          exact E.mul_mem hbE hconjE
        have hc2 : c ^ 2 = 1 := hE_sq c hcE
        -- Since `c ∈ A = ⟨a⟩` and `c ^ 2 = 1`, either `c = 1` or `c = a ^ (2 ^ (m - 1))`.
        have hc_pow : ∃ t < 2 ^ m, c = a ^ t := by
          rw [hA_eq] at hcA
          obtain ⟨k, hk⟩ := hcA
          have hapow : a ^ (2 ^ m) = 1 := ha_ord ▸ pow_orderOf_eq_one a
          have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
          set r := (k : ZMod (2 ^ m)).val
          refine ⟨r, (k : ZMod (2 ^ m)).val_lt, ?_⟩
          rw [← hk]
          have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ k - (r : ℤ) := by
            dsimp only [r]
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
          obtain ⟨q, hq⟩ := hdvd
          have hk_eq : k = (r : ℤ) + ((2 ^ m : ℕ) : ℤ) * q := by linarith
          change a ^ k = a ^ r
          rw [hk_eq, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hapow, one_zpow, mul_one]
        obtain ⟨t, ht_lt, hct⟩ := hc_pow
        have hdvd_2t : 2 ^ m ∣ 2 * t := by
          have hd := orderOf_dvd_of_pow_eq_one (x := a) (n := 2 * t)
            (by rw [mul_comm 2 t, pow_mul, ← hct, hc2])
          rwa [ha_ord] at hd
        have hmul_m : 2 * 2 ^ (m - 1) = 2 ^ m := by
          rw [← pow_succ']; congr 1; omega
        have hdvd_t : 2 ^ (m - 1) ∣ t :=
          (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (hmul_m ▸ hdvd_2t)
        obtain ⟨u, hu⟩ := hdvd_t
        have hu_lt : u < 2 := by
          rw [hu, ← hmul_m, mul_comm 2 (2 ^ (m - 1))] at ht_lt
          exact (Nat.mul_lt_mul_left (pow_pos (by decide) (m - 1))).mp ht_lt
        have hu_cases : u = 0 ∨ u = 1 := by omega
        rcases hu_cases with rfl | rfl
        · -- `c = 1`: `b * a = a * b`, giving `P ≃* Z_{2^m} × Z_2`.
          have hc1 : c = 1 := by rw [hct, hu, mul_zero, pow_zero]
          have hcomm : b * a = a * b := by
            calc b * a = ((b * a * b⁻¹) * a⁻¹) * a * b := by group
              _ = c * a * b := rfl
              _ = a * b := by rw [hc1, one_mul]
          exact Or.inr (Or.inl ⟨m, hm1, ⟨mulEquivTwoPowMulTwo hm1 hP_card a b ha_ord hb_not hb2 hcomm⟩⟩)
        · -- `c = a ^ (2 ^ (m - 1))`: `b * a * b⁻¹ = a ^ (1 + 2 ^ (m - 1))`.
          have hconj : b * a * b⁻¹ = a ^ (1 + 2 ^ (m - 1)) := by
            calc b * a * b⁻¹ = c * a := by simp [c]
              _ = a ^ (2 ^ (m - 1)) * a := by rw [hct, hu, mul_one]
              _ = a ^ (1 + 2 ^ (m - 1)) := by rw [add_comm, pow_add, pow_one]
          have hm2 : 2 ≤ m := by
            by_contra hlt2
            have hm_eq1 : m = 1 := by omega
            subst hm_eq1
            simp only [Nat.sub_self, pow_zero] at hconj
            have ha2_1 : a ^ 2 = 1 := by
              have h := pow_orderOf_eq_one a
              simpa [ha_ord] using h
            rw [show 1 + 1 = 2 from rfl, ha2_1] at hconj
            have ha1 : a = 1 := by
              calc a = b⁻¹ * (b * a * b⁻¹) * b := by group
                _ = 1 := by rw [hconj]; group
            rw [ha1, orderOf_one] at ha_ord
            omega
          by_cases hm3 : 3 ≤ m
          · exact Or.inr (Or.inr (Or.inl ⟨m + 1, by omega,
              ⟨mulEquivModularTwo hm3 hP_card a b ha_ord hb_not hb2 hconj⟩⟩))
          · have hm_eq2 : m = 2 := by omega
            subst hm_eq2
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, le_rfl,
              ⟨mulEquivDihedralFour hP_card a b ha_ord hb_not hb2 hconj⟩⟩)))
      · obtain ⟨-, n, hn3, hcases⟩ :=
          exists_normal_elemAb_two_or_dihedral_quaternion_semidihedral Nat.prime_two hP hcyc
            (fun E hEn hEi => hexE ⟨E, hEn, hEi⟩)
        rcases hcases with hD | hQ | ⟨hn4, hSD⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn3, hD⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn3, hQ⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, hn4, hSD⟩))))
  · rintro (hcyc | ⟨k, hk, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩)
    · exact ⟨⊤, (isCyclic_iff_of_mulEquiv Subgroup.topEquiv.symm).mp hcyc,
        by rw [Subgroup.index_top]; decide⟩
    · have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      refine exists_cyclic_index_le_two_of_mulEquiv e.symm ?_
      let φ : Multiplicative (ZMod (2 ^ k)) →*
          Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2) :=
        MonoidHom.inl _ _
      refine exists_cyclic_index_le_two_of_range φ (fun _ _ h => congrArg Prod.fst h) ?_
      simp [ZMod.card, mul_comm]
    · have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
      refine exists_cyclic_index_le_two_of_mulEquiv e.symm ?_
      have htwist0 : modTwist 2 n 0 = 1 := by unfold modTwist; split_ifs <;> simp
      let φ : Multiplicative (ZMod (2 ^ (n - 1))) →* ModularPGroup 2 n :=
        { toFun := fun x => ⟨Multiplicative.toAdd x, 0⟩
          map_one' := rfl
          map_mul' := fun x y => by
            apply ModularPGroup.ext
            · change Multiplicative.toAdd (x * y) =
                Multiplicative.toAdd x + Multiplicative.toAdd y * modTwist 2 n 0
              rw [htwist0, mul_one, toAdd_mul]
            · change (0 : ZMod 2) = 0 + 0; simp }
      refine exists_cyclic_index_le_two_of_range φ
        (fun x y h => Multiplicative.toAdd.injective (congrArg ModularPGroup.fst h)) ?_
      rw [card_modularPGroup (by omega), Fintype.card_multiplicative, ZMod.card,
        ← pow_succ', Nat.sub_add_cancel (by omega)]
    · have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
      refine exists_cyclic_index_le_two_of_mulEquiv e.symm ?_
      let φ : Multiplicative (ZMod (2 ^ (n - 1))) →* DihedralGroup (2 ^ (n - 1)) :=
        { toFun := fun x => DihedralGroup.r (Multiplicative.toAdd x)
          map_one' := rfl
          map_mul' := fun x y => by rw [DihedralGroup.r_mul_r, toAdd_mul] }
      refine exists_cyclic_index_le_two_of_range φ
        (fun x y h => Multiplicative.toAdd.injective (DihedralGroup.r.inj h)) ?_
      rw [DihedralGroup.card, Fintype.card_multiplicative, ZMod.card]
    · have : NeZero (2 * 2 ^ (n - 2)) := ⟨by
        have : 0 < 2 ^ (n - 2) := pow_pos (by decide) _; omega⟩
      refine exists_cyclic_index_le_two_of_mulEquiv e.symm ?_
      let φ : Multiplicative (ZMod (2 * 2 ^ (n - 2))) →* QuaternionGroup (2 ^ (n - 2)) :=
        { toFun := fun x => QuaternionGroup.a (Multiplicative.toAdd x)
          map_one' := rfl
          map_mul' := fun x y => by rw [QuaternionGroup.a_mul_a, toAdd_mul] }
      refine exists_cyclic_index_le_two_of_range φ
        (fun x y h => Multiplicative.toAdd.injective (QuaternionGroup.a.inj h)) ?_
      rw [QuaternionGroup.card, Fintype.card_multiplicative, ZMod.card]
      ring
    · have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
      refine exists_cyclic_index_le_two_of_mulEquiv e.symm ?_
      have htwist0 : sdTwist n 0 = 1 := by simp [sdTwist]
      let φ : Multiplicative (ZMod (2 ^ (n - 1))) →* SemidihedralGroup n :=
        { toFun := fun x => ⟨Multiplicative.toAdd x, 0⟩
          map_one' := rfl
          map_mul' := fun x y => by
            apply SemidihedralGroup.ext
            · change Multiplicative.toAdd (x * y) =
                Multiplicative.toAdd x + Multiplicative.toAdd y * sdTwist n 0
              rw [htwist0, mul_one, toAdd_mul]
            · change (0 : ZMod 2) = 0 + 0; simp }
      refine exists_cyclic_index_le_two_of_range φ
        (fun x y h => Multiplicative.toAdd.injective (congrArg SemidihedralGroup.fst h)) ?_
      rw [card_semidihedral (by omega), Fintype.card_multiplicative, ZMod.card,
        ← pow_succ', Nat.sub_add_cancel (by omega)]

/-! ### Section 2: Problem 7.2 and Conjecture 7.1 below `3` for odd-Sylow-cyclic groups -/

/-- The four candidate isomorphism families of Rey Sanchez's Problem 7.2 (`arXiv:2611.36760v1`)
characterizing `gaussFun G < 3`. -/
abbrev IsBelowThreeGroup (G : Type*) [Group G] : Prop :=
  IsCyclic G ∨
  (∃ k ≥ 1, ∃ m ≥ 1, Odd m ∧
    Nonempty (G ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) ×
      Multiplicative (ZMod m))) ∨
  (∃ n ≥ 4, ∃ m ≥ 1, Odd m ∧
    Nonempty (G ≃* ModularPGroup 2 n × Multiplicative (ZMod m))) ∨
  (∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
    Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)))

/-- Exact value set on the four families of Problem 7.2: every group in `IsBelowThreeGroup`
satisfies `gaussFun G ∈ {1, 2} ∪ {3 - 2 ^ (-k) | k ≥ 1}`, and in particular `gaussFun G < 3`. -/
theorem belowThreeGroup_gaussFun_values {G : Type*} [Group G] [Fintype G]
    (hG : IsBelowThreeGroup G) :
    gaussFun G = 1 ∨ gaussFun G = 2 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k := by
  rcases hG with hcyc | ⟨k, hk, m, hm, hm_odd, ⟨e⟩⟩ | ⟨n, hn, m, hm, hm_odd, ⟨e⟩⟩ |
    ⟨k, hk, m, hm, hcop_m6, ⟨e⟩⟩
  · exact Or.inl ((gaussFun_eq_one_iff_isCyclic G).mpr hcyc)
  · right; right
    refine ⟨k, hk, ?_⟩
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hcop : Nat.Coprime
        (Fintype.card (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))
        (Fintype.card (Multiplicative (ZMod m))) := by
      simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, ← pow_succ]
      have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun h2 => Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr h2))
      exact h2m.pow_left (k + 1)
    rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop, gaussFun_two_pow_mul_two hk,
      (gaussFun_eq_one_iff_isCyclic (Multiplicative (ZMod m))).mpr inferInstance, mul_one]
  · right; right
    refine ⟨n - 1, by omega, ?_⟩
    have : NeZero m := ⟨by omega⟩
    have hcop : Nat.Coprime (Fintype.card (ModularPGroup 2 n))
        (Fintype.card (Multiplicative (ZMod m))) := by
      rw [card_modularPGroup (by omega), Fintype.card_multiplicative, ZMod.card]
      have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun h2 => Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr h2))
      exact h2m.pow_left n
    rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop, gaussFun_modularTwoGroup hn,
      (gaussFun_eq_one_iff_isCyclic (Multiplicative (ZMod m))).mpr inferInstance, mul_one]
  · right; left
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hcop_card : Nat.Coprime (Fintype.card (CoprimeMetacyclic 3 (2 ^ k) (-1)))
        (Fintype.card (Multiplicative (ZMod m))) := by
      rw [card_coprimeMetacyclic, Fintype.card_multiplicative, ZMod.card]
      have h3 : Nat.Coprime 3 m := (hcop_m6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
      have h2 : Nat.Coprime 2 m := (hcop_m6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
      exact h3.mul_left (h2.pow_left k)
    rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop_card,
      gaussFun_three_semidirect_two_pow hk,
      (gaussFun_eq_one_iff_isCyclic (Multiplicative (ZMod m))).mpr inferInstance, mul_one]

theorem belowThreeGroup_gaussFun_lt_three {G : Type*} [Group G] [Fintype G]
    (hG : IsBelowThreeGroup G) : gaussFun G < 3 := by
  rcases belowThreeGroup_gaussFun_values hG with h1 | h2 | ⟨k, _, hk_eq⟩
  · linarith
  · linarith
  · rw [hk_eq]
    have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ k := by positivity
    linarith

private theorem allSylowCyclic_of_oddSylowCyclic_of_sylowTwo_cyclic {G : Type*}
    [Group G] [Fintype G]
    (hOdd : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsCyclic Q)
    (P : Sylow 2 G) (hPcyc : IsCyclic (P : Subgroup G)) :
    ∀ (p : ℕ) [Fact p.Prime] (Q : Sylow p G), IsCyclic Q := by
  intro p hp Q
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
    have hg_sub : (Q : Subgroup G).map (MulAut.conj g).toMonoidHom = (P : Subgroup G) := by
      ext x; rw [← hg]; rfl
    let eQP : (Q : Subgroup G) ≃* (P : Subgroup G) :=
      (Subgroup.equivMapOfInjective (Q : Subgroup G) (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr hg_sub)
    exact (isCyclic_iff_of_mulEquiv eQP).mpr hPcyc
  · exact hOdd p (hp.out.odd_of_ne_two hp2) Q

private theorem allSylowCyclic_subgroup_of_odd_card {G : Type*} [Group G] [Fintype G]
    (hOdd : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsCyclic Q)
    (K : Subgroup G) (hKodd : Odd (Nat.card K)) :
    ∀ (p : ℕ) [Fact p.Prime] (Q : Sylow p K), IsCyclic Q := by
  intro p hp Q
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨a, ha⟩ := Q.2.exists_card_eq
    have ha0 : a = 0 := by
      by_contra hne
      have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 hne
      have hdvdK : Nat.card (Q : Subgroup K) ∣ Nat.card K :=
        Subgroup.card_subgroup_dvd_card (Q : Subgroup K)
      rw [ha] at hdvdK
      exact Nat.not_even_iff_odd.mpr hKodd (even_iff_two_dvd.mpr (h2dvd.trans hdvdK))
    have hcard1 : Nat.card (Q : Subgroup K) = 1 := by rw [ha, ha0, pow_zero]
    have hsub : Subsingleton (Q : Subgroup K) := Finite.card_le_one_iff_subsingleton.mp hcard1.le
    exact ⟨⟨1, fun x => ⟨0, hsub.elim _ _⟩⟩⟩
  · have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
    let Q_G : Subgroup G := (Q : Subgroup K).map K.subtype
    have hQGp : IsPGroup p Q_G := Q.2.map K.subtype
    obtain ⟨S, hle⟩ := hQGp.exists_le_sylow
    have hScyc : IsCyclic (S : Subgroup G) := hOdd p hp_odd S
    let φ : (Q : Subgroup K) →* (S : Subgroup G) :=
      { toFun := fun x => ⟨(x.1 : G), hle ⟨x.1, x.2, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hφ_inj : Function.Injective φ := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : (S : Subgroup G) => (z : G)) h))
    exact isCyclic_of_injective φ hφ_inj

private noncomputable def mulEquivProdOfComplementComm {G : Type*} [Group G]
    {K P : Subgroup G} (hKP : K.IsComplement' P)
    (hcomm : ∀ k ∈ K, ∀ x ∈ P, x * k = k * x) : G ≃* P × K := by
  let φ : P × K →* G :=
    { toFun := fun q => (q.1 : G) * (q.2 : G)
      map_one' := by simp
      map_mul' := fun q₁ q₂ => by
        change ((q₁.1 : G) * (q₂.1 : G)) * ((q₁.2 : G) * (q₂.2 : G)) =
          ((q₁.1 : G) * (q₁.2 : G)) * ((q₂.1 : G) * (q₂.2 : G))
        calc ((q₁.1 : G) * (q₂.1 : G)) * ((q₁.2 : G) * (q₂.2 : G))
            = (q₁.1 : G) * ((q₂.1 : G) * (q₁.2 : G)) * (q₂.2 : G) := by group
          _ = (q₁.1 : G) * ((q₁.2 : G) * (q₂.1 : G)) * (q₂.2 : G) := by
              rw [hcomm q₁.2.1 q₁.2.2 q₂.1.1 q₂.1.2]
          _ = ((q₁.1 : G) * (q₁.2 : G)) * ((q₂.1 : G) * (q₂.2 : G)) := by group }
  exact (MulEquiv.ofBijective φ hKP.symm).symm

/-- **Complete classification of `gaussFun G < 3` (Rey Sanchez Problem 7.2) for odd-Sylow-cyclic
finite groups admitting a normal `2`-complement:**
every such group satisfies `gaussFun G < 3` if and only if `IsBelowThreeGroup G`. -/
theorem oddSylowCyclic_normalTwoComplement_gaussFun_lt_three_iff {G : Type*}
    [Group G] [Fintype G]
    (hOdd : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsCyclic Q)
    (P : Sylow 2 G)
    (hcomp : ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K)) :
    gaussFun G < 3 ↔ IsBelowThreeGroup G := by
  classical
  constructor
  · intro hlt
    by_cases hPcyc : IsCyclic (P : Subgroup G)
    · have hall := allSylowCyclic_of_oddSylowCyclic_of_sylowTwo_cyclic hOdd P hPcyc
      rcases (allSylowCyclic_gaussFun_lt_three_iff hall).mp hlt with hcyc | hmeta
      · exact Or.inl hcyc
      · exact Or.inr (Or.inr (Or.inr hmeta))
    · obtain ⟨K, hKnorm, hKP, hKodd⟩ := hcomp
      have hinf : K ⊓ (P : Subgroup G) = ⊥ := hKP.disjoint.eq_bot
      have hsup : K ⊔ (P : Subgroup G) = ⊤ := hKP.sup_eq_top
      have hcop : Nat.Coprime (Fintype.card K) (Fintype.card (P : Subgroup G)) := by
        obtain ⟨a, ha⟩ := P.2.exists_card_eq
        rw [← Nat.card_eq_fintype_card (α := K),
          ← Nat.card_eq_fintype_card (α := (P : Subgroup G)), ha]
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
          Nat.not_even_iff_odd.mpr hKodd (even_iff_two_dvd.mpr h2)).symm).pow_right a
      have hP_le : gaussFun (P : Subgroup G) ≤ gaussFun G :=
        @gaussFun_le_of_coprime_complement G _ _ K (P : Subgroup G) hKnorm _ _ hinf hsup hcop
      have hP_lt3 : gaussFun (P : Subgroup G) < 3 := hP_le.trans_lt hlt
      have hcomm : ∀ k ∈ K, ∀ x ∈ (P : Subgroup G), x * k = k * x := by
        by_contra hact
        have hgt3 := @coprime_semidirect_nontrivial_action_gaussFun_gt_three G _ _ 2 Nat.prime_two
          K (P : Subgroup G) hKnorm _ _ P.2 hPcyc hinf hsup hcop hact
        linarith
      let eProd : G ≃* ↥(P : Subgroup G) × ↥K := mulEquivProdOfComplementComm hKP hcomm
      have hprod_gf : gaussFun G = gaussFun (P : Subgroup G) * gaussFun K := by
        rw [gaussFun_congr eProd, gaussFun_prod_of_coprime hcop.symm]
      have hP_ge52 : (5 : ℚ) / 2 ≤ gaussFun (P : Subgroup G) :=
        pgroup_noncyclic_gaussFun_ge_five_halves Nat.prime_two P.2 hPcyc
      have hK_z : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q K), IsCyclic Q :=
        allSylowCyclic_subgroup_of_odd_card hOdd K hKodd
      have hK_eq1 : gaussFun K = 1 := by
        rcases allSylowCyclic_gaussFun_no_gap_below_four hK_z with h1 | h2 | h3 | h4
        · exact h1
        · nlinarith
        · nlinarith
        · nlinarith
      have hK_cyc : IsCyclic K := (gaussFun_eq_one_iff_isCyclic K).mp hK_eq1
      set m := Fintype.card K
      have hm1 : 1 ≤ m := Fintype.card_pos
      have hm_odd : Odd m := by dsimp only [m]; rwa [← Nat.card_eq_fintype_card]
      obtain ⟨gK, hgK⟩ := hK_cyc.exists_generator
      have hgK_ord : orderOf gK = m := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hgK, Nat.card_eq_fintype_card]
      have : NeZero m := ⟨by omega⟩
      have hgK_pow : gK ^ m = 1 := hgK_ord ▸ pow_orderOf_eq_one gK
      let φK : Multiplicative (ZMod m) →* K :=
        { toFun := fun x => gK ^ (Multiplicative.toAdd x).val
          map_one' := by simp [ZMod.val_zero]
          map_mul' := fun x y => by
            change gK ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
            rw [ZMod.val_add]
            exact pow_add_mod_eq_mul hgK_pow _ _ }
      have hφK_inj : Function.Injective φK := by
        rw [injective_iff_map_eq_one']
        intro x
        constructor
        · intro hx
          change gK ^ (Multiplicative.toAdd x).val = 1 at hx
          have hdvd := orderOf_dvd_of_pow_eq_one hx
          rw [hgK_ord] at hdvd
          have hx0 := Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd x).val_lt
          exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hx0)
        · intro h; rw [h, map_one]
      have hcardK : Fintype.card (Multiplicative (ZMod m)) = Fintype.card K := by
        simp [ZMod.card, m]
      let eK : K ≃* Multiplicative (ZMod m) :=
        (MulEquiv.ofBijective φK
          ((Fintype.bijective_iff_injective_and_card φK).mpr ⟨hφK_inj, hcardK⟩)).symm
      rcases (pgroup_gaussFun_lt_three_iff Nat.prime_two P.2).mp hP_lt3 with
        hcyc2 | ⟨-, k, hk, ⟨eP⟩⟩ | ⟨-, n, hn, ⟨eP⟩⟩
      · exact absurd hcyc2 hPcyc
      · exact Or.inr (Or.inl ⟨k, hk, m, hm1, hm_odd, ⟨eProd.trans (eP.prodCongr eK)⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨n, hn, m, hm1, hm_odd, ⟨eProd.trans (eP.prodCongr eK)⟩⟩))
  · exact belowThreeGroup_gaussFun_lt_three

/-- Reduction of `gaussFun G < 3 ↔ IsBelowThreeGroup G` for finite groups whose odd Sylow
subgroups are cyclic and whose Sylow `2`-subgroup possesses a cyclic subgroup of index at most `2`. -/
theorem oddSylowCyclic_cyclicIndexLeTwoSylowTwo_gaussFun_lt_three_iff {G : Type*}
    [Group G] [Fintype G]
    (hOdd : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsCyclic Q)
    (P : Sylow 2 G)
    (hP : ∃ A : Subgroup (P : Subgroup G), IsCyclic A ∧ A.index ≤ 2) :
    gaussFun G < 3 ↔ IsBelowThreeGroup G := by
  classical
  constructor
  · intro hlt
    by_cases hcomp : ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K)
    · exact (oddSylowCyclic_normalTwoComplement_gaussFun_lt_three_iff hOdd P hcomp).mp hlt
    · rcases (twoGroup_exists_cyclic_index_le_two_iff P.2).mp hP with
        hPcyc | ⟨k, hk, ⟨e2⟩⟩ | hM | hD | hQ | hSD
      · have hall := allSylowCyclic_of_oddSylowCyclic_of_sylowTwo_cyclic hOdd P hPcyc
        rcases (allSylowCyclic_gaussFun_lt_three_iff hall).mp hlt with hcyc | hmeta
        · exact Or.inl hcyc
        · exact Or.inr (Or.inr (Or.inr hmeta))
      · exfalso
        by_cases hk2 : 2 ≤ k
        · have hge3 := no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three P hcomp
            (Or.inr (Or.inl ⟨k, hk2, ⟨e2⟩⟩))
          linarith
        · have hk_eq1 : k = 1 := by omega
          subst hk_eq1
          have hge3 := no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three P hcomp
            (Or.inl ⟨e2⟩)
          linarith
      · exfalso
        have hge3 := no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three P hcomp
          (Or.inr (Or.inr (Or.inl hM)))
        linarith
      · exfalso
        have hge3 := no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three P hcomp
          (Or.inr (Or.inr (Or.inr (Or.inl hD))))
        linarith
      · exfalso
        have hge3 := no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three P hcomp
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQ)))))
        linarith
      · exfalso
        have hge3 := no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three P hcomp
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hSD)))))
        linarith
  · exact belowThreeGroup_gaussFun_lt_three

/-! ### Converse structural properties of `IsBelowThreeGroup` -/

private theorem oddSylowCyclic_of_mulEquiv {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (e : G ≃* H)
    (hH : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p H, IsCyclic Q) :
    ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsCyclic Q := by
  intro p hp hodd Q
  let Q_H : Subgroup H := (Q : Subgroup G).map e.toMonoidHom
  have hQHp : IsPGroup p Q_H := Q.2.map e.toMonoidHom
  obtain ⟨S, hle⟩ := hQHp.exists_le_sylow
  have hScyc : IsCyclic (S : Subgroup H) := hH p hodd S
  let φ : (Q : Subgroup G) →* (S : Subgroup H) :=
    { toFun := fun x => ⟨e x.1, hle ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one e)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
  have hφ_inj : Function.Injective φ := fun x y h =>
    Subtype.ext (e.injective (congrArg (fun z : (S : Subgroup H) => (z : H)) h))
  exact isCyclic_of_injective φ hφ_inj

private theorem oddSylowCyclic_prod_of_coprime_left {A B : Type*} [Group A] [Fintype A]
    [Group B] [Fintype B] [IsCyclic B]
    (hA : ∀ (p : ℕ), p.Prime → Odd p → Nat.Coprime p (Fintype.card A)) :
    ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p (A × B), IsCyclic Q := by
  intro p hp hodd Q
  let φ : (Q : Subgroup (A × B)) →* B := (MonoidHom.snd A B).comp (Q : Subgroup (A × B)).subtype
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one']
    intro x
    constructor
    · intro hx
      have hy : x.1.2 = 1 := hx
      obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp Q.2 x
      have hxpow1 : x.1.1 ^ (p ^ c) = 1 := by
        have h1 : (x ^ (p ^ c) : (Q : Subgroup (A × B))) = 1 := hc ▸ pow_orderOf_eq_one x
        exact congrArg (fun z : (Q : Subgroup (A × B)) => z.1.1) h1
      have hxpow2 : x.1.1 ^ Fintype.card A = 1 := pow_card_eq_one
      have hcop : Nat.Coprime (p ^ c) (Fintype.card A) := (hA p hp.out hodd).pow_left c
      have hd1 : orderOf x.1.1 ∣ p ^ c := orderOf_dvd_of_pow_eq_one hxpow1
      have hd2 : orderOf x.1.1 ∣ Fintype.card A := orderOf_dvd_of_pow_eq_one hxpow2
      have hord1 : orderOf x.1.1 = 1 :=
        Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
      have hx1 : x.1.1 = 1 := orderOf_eq_one_iff.mp hord1
      exact Subtype.ext (Prod.ext hx1 hy)
    · intro h; rw [h, map_one]
  exact isCyclic_of_injective φ hφ_inj

/-- Every group in the four families of Problem 7.2 (`IsBelowThreeGroup G`) has all odd Sylow
subgroups cyclic. -/
theorem belowThreeGroup_oddSylowCyclic {G : Type*} [Group G] [Fintype G]
    (hG : IsBelowThreeGroup G) :
    ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsCyclic Q := by
  rcases hG with hcyc | ⟨k, _, m, hm, _, ⟨e⟩⟩ | ⟨n, hn, m, hm, _, ⟨e⟩⟩ |
    ⟨k, _, m, hm, hcop_m6, ⟨e⟩⟩
  · intro p _ _ Q
    exact isCyclic_of_injective (Q : Subgroup G).subtype Subtype.val_injective
  · have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    refine oddSylowCyclic_of_mulEquiv e (oddSylowCyclic_prod_of_coprime_left ?_)
    intro p hp hodd
    simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, ← pow_succ]
    have h2 : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)).symm
    exact h2.pow_right (k + 1)
  · have : NeZero m := ⟨by omega⟩
    refine oddSylowCyclic_of_mulEquiv e (oddSylowCyclic_prod_of_coprime_left ?_)
    intro p hp hodd
    rw [card_modularPGroup (by omega)]
    have h2 : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)).symm
    exact h2.pow_right n
  · have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    let H4 := CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)
    refine oddSylowCyclic_of_mulEquiv e ?_
    intro p hp hodd Q
    by_cases hp3 : p = 3
    · subst hp3
      obtain ⟨c, hc⟩ := Q.2.exists_card_eq
      have hdvd : 3 ^ c ∣ Fintype.card H4 := by
        rw [← hc, ← Nat.card_eq_fintype_card]
        exact Subgroup.card_subgroup_dvd_card (Q : Subgroup H4)
      rw [Fintype.card_prod, card_coprimeMetacyclic, Fintype.card_multiplicative,
        ZMod.card, mul_assoc] at hdvd
      have h3m : Nat.Coprime 3 m := (hcop_m6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
      have h32 : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
      have hcop3 : Nat.Coprime 3 (2 ^ k * m) := h32.mul_right h3m
      have hc_le1 : c ≤ 1 := by
        by_contra hgt
        have hc2 : 2 ≤ c := by omega
        have hd32 : 3 * 3 ∣ 3 ^ c := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hc2
          rw [pow_add]
          exact dvd_mul_of_dvd_left (by decide) _
        have hd_mul : 3 * 3 ∣ 3 * (2 ^ k * m) := hd32.trans hdvd
        have hd3 : 3 ∣ 2 ^ k * m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd_mul
        exact absurd (Nat.dvd_gcd (dvd_refl 3) hd3) (by rw [hcop3.gcd_eq_one]; decide)
      rcases ( by omega : c = 0 ∨ c = 1 ) with rfl | rfl
      · have h1 : Nat.card (Q : Subgroup H4) = 1 := by rw [hc, pow_zero]
        have hsub : Subsingleton (Q : Subgroup H4) := Finite.card_le_one_iff_subsingleton.mp h1.le
        exact ⟨⟨1, fun x => ⟨0, hsub.elim _ _⟩⟩⟩
      · rw [pow_one] at hc
        exact isCyclic_of_prime_card hc
    · let φ : (Q : Subgroup H4) →* Multiplicative (ZMod m) :=
        (MonoidHom.snd (CoprimeMetacyclic 3 (2 ^ k) (-1)) (Multiplicative (ZMod m))).comp
          (Q : Subgroup H4).subtype
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_one']
        intro x
        constructor
        · intro hx
          have hy : x.1.2 = 1 := hx
          obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp Q.2 x
          have hxpow1 : x.1.1 ^ (p ^ c) = 1 := by
            have h1 : (x ^ (p ^ c) : (Q : Subgroup H4)) = 1 := hc ▸ pow_orderOf_eq_one x
            exact congrArg (fun z : (Q : Subgroup H4) => z.1.1) h1
          have hxpow2 : x.1.1 ^ Fintype.card (CoprimeMetacyclic 3 (2 ^ k) (-1)) = 1 :=
            pow_card_eq_one
          rw [card_coprimeMetacyclic] at hxpow2
          have hp2 : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
            Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)).symm
          have hp3' : Nat.Coprime p 3 := hp.out.coprime_iff_not_dvd.mpr fun hd3 =>
            hp3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 |>.resolve_left hp.out.ne_one)
          have hcop : Nat.Coprime (p ^ c) (3 * 2 ^ k) :=
            (hp3'.mul_right (hp2.pow_right k)).pow_left c
          have hd1 : orderOf x.1.1 ∣ p ^ c := orderOf_dvd_of_pow_eq_one hxpow1
          have hd2 : orderOf x.1.1 ∣ 3 * 2 ^ k := orderOf_dvd_of_pow_eq_one hxpow2
          have hord1 : orderOf x.1.1 = 1 :=
            Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
          exact Subtype.ext (Prod.ext (orderOf_eq_one_iff.mp hord1) hy)
        · intro h; rw [h, map_one]
      exact isCyclic_of_injective φ hφ_inj

private theorem complement_and_cyclicIndexLeTwo_of_witness {G : Type*} [Group G] [Fintype G]
    (K P₀ : Subgroup G) (a : ℕ) [hKnorm : K.Normal] (hKodd : Odd (Nat.card K))
    (hP₀_card : Nat.card P₀ = 2 ^ a)
    (hP₀_cyc : ∃ A : Subgroup P₀, IsCyclic A ∧ A.index ≤ 2)
    (hG_card : Nat.card G = Nat.card K * 2 ^ a) (P : Sylow 2 G) :
    (∃ K' : Subgroup G, K'.Normal ∧ K'.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K')) ∧
    (∃ A : Subgroup (P : Subgroup G), IsCyclic A ∧ A.index ≤ 2) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP₀_2 : IsPGroup 2 P₀ := IsPGroup.of_card hP₀_card
  obtain ⟨P₁, hle₁⟩ := hP₀_2.exists_le_sylow
  obtain ⟨b, hb⟩ := P₁.2.exists_card_eq
  have hdvd_ab : 2 ^ a ∣ 2 ^ b := by
    rw [← hP₀_card, ← hb]
    exact Subgroup.card_dvd_of_le hle₁
  have hdvd_bG : 2 ^ b ∣ Nat.card K * 2 ^ a := by
    rw [← hG_card, ← hb]
    exact Subgroup.card_subgroup_dvd_card (P₁ : Subgroup G)
  have hcop_bK : Nat.Coprime (2 ^ b) (Nat.card K) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      Nat.not_even_iff_odd.mpr hKodd (even_iff_two_dvd.mpr h2)).pow_left b
  have hdvd_ba : 2 ^ b ∣ 2 ^ a := hcop_bK.dvd_of_dvd_mul_left hdvd_bG
  have hcard_P₁ : Nat.card (P₁ : Subgroup G) = Nat.card P₀ := by
    rw [hb, hP₀_card, Nat.dvd_antisymm hdvd_ba hdvd_ab]
  have hP₀_eq : P₀ = (P₁ : Subgroup G) := Subgroup.eq_of_le_of_card_ge hle₁ hcard_P₁.le
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₁ P
  have hg_sub : (P₁ : Subgroup G).map (MulAut.conj g).toMonoidHom = (P : Subgroup G) := by
    ext x; rw [← hg]; rfl
  let eP₀P : P₀ ≃* (P : Subgroup G) :=
    (MulEquiv.subgroupCongr hP₀_eq).trans
      ((Subgroup.equivMapOfInjective (P₁ : Subgroup G) (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr hg_sub))
  have hP_card : Nat.card (P : Subgroup G) = 2 ^ a := by
    rw [← Nat.card_congr eP₀P.toEquiv, hP₀_card]
  refine ⟨⟨K, hKnorm, ?_, hKodd⟩, exists_cyclic_index_le_two_of_mulEquiv eP₀P hP₀_cyc⟩
  classical
  have hinf : K ⊓ (P : Subgroup G) = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x ⟨hxK, hxP⟩
    rw [Subgroup.mem_bot]
    have hpowK : x ^ Fintype.card K = 1 := by
      have h1 : (⟨x, hxK⟩ : K) ^ Fintype.card K = 1 := pow_card_eq_one
      exact congrArg Subtype.val h1
    have hpowP : x ^ (2 ^ a) = 1 := by
      have hcardP' : Fintype.card (P : Subgroup G) = 2 ^ a := by
        rw [← Nat.card_eq_fintype_card, hP_card]
      have h1 : (⟨x, hxP⟩ : (P : Subgroup G)) ^ (2 ^ a) = 1 :=
        hcardP' ▸ (pow_card_eq_one (x := (⟨x, hxP⟩ : (P : Subgroup G))))
      exact congrArg Subtype.val h1
    have hKodd' : Odd (Fintype.card K) := by rwa [← Nat.card_eq_fintype_card]
    have hcop : Nat.Coprime (Fintype.card K) (2 ^ a) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
        Nat.not_even_iff_odd.mpr hKodd' (even_iff_two_dvd.mpr h2)).symm).pow_right a
    have hd1 : orderOf x ∣ Fintype.card K := orderOf_dvd_of_pow_eq_one hpowK
    have hd2 : orderOf x ∣ 2 ^ a := orderOf_dvd_of_pow_eq_one hpowP
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
  let f : K × (P : Subgroup G) → G := fun q => (q.1 : G) * (q.2 : G)
  change Function.Bijective f
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ h
    change (k₁ : G) * (p₁ : G) = (k₂ : G) * (p₂ : G) at h
    have heq : (k₂ : G)⁻¹ * (k₁ : G) = (p₂ : G) * (p₁ : G)⁻¹ := by
      calc (k₂ : G)⁻¹ * (k₁ : G) = (k₂ : G)⁻¹ * ((k₁ : G) * (p₁ : G)) * (p₁ : G)⁻¹ := by group
        _ = (k₂ : G)⁻¹ * ((k₂ : G) * (p₂ : G)) * (p₁ : G)⁻¹ := by rw [h]
        _ = (p₂ : G) * (p₁ : G)⁻¹ := by group
    have hmem : (k₂ : G)⁻¹ * (k₁ : G) ∈ K ⊓ (P : Subgroup G) :=
      ⟨K.mul_mem (K.inv_mem k₂.2) k₁.2,
       heq.symm ▸ (P : Subgroup G).mul_mem p₂.2 ((P : Subgroup G).inv_mem p₁.2)⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    have hk : k₁ = k₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm
    have hp : p₁ = p₂ := by
      rw [hmem] at heq
      exact Subtype.ext (mul_inv_eq_one.mp heq.symm).symm
    exact Prod.ext hk hp
  · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card (α := G), hP_card, hG_card]

private theorem complement_and_cyclicIndexLeTwo_of_equiv_witness {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H] (e : G ≃* H)
    (KH PH : Subgroup H) (a : ℕ) [KH.Normal] (hKodd : Odd (Nat.card KH))
    (hPH_card : Nat.card PH = 2 ^ a)
    (hPH_cyc : ∃ A : Subgroup PH, IsCyclic A ∧ A.index ≤ 2)
    (hH_card : Nat.card H = Nat.card KH * 2 ^ a) (P : Sylow 2 G) :
    (∃ K' : Subgroup G, K'.Normal ∧ K'.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K')) ∧
    (∃ A : Subgroup (P : Subgroup G), IsCyclic A ∧ A.index ≤ 2) := by
  classical
  let K : Subgroup G := KH.comap e.toMonoidHom
  let P₀ : Subgroup G := PH.comap e.toMonoidHom
  have hK_eq : K = KH.map e.symm.toMonoidHom := by
    ext x
    simp only [K, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ => by rw [← hyx, e.apply_symm_apply]; exact hy⟩
  have hP₀_eq : P₀ = PH.map e.symm.toMonoidHom := by
    ext x
    simp only [P₀, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ => by rw [← hyx, e.apply_symm_apply]; exact hy⟩
  let eK : KH ≃* K :=
    (Subgroup.equivMapOfInjective KH e.symm.toMonoidHom e.symm.injective).trans
      (MulEquiv.subgroupCongr hK_eq.symm)
  let eP₀ : PH ≃* P₀ :=
    (Subgroup.equivMapOfInjective PH e.symm.toMonoidHom e.symm.injective).trans
      (MulEquiv.subgroupCongr hP₀_eq.symm)
  have hK_card : Nat.card K = Nat.card KH := (Nat.card_congr eK.toEquiv).symm
  have hP₀_card : Nat.card P₀ = 2 ^ a := by
    rw [← Nat.card_congr eP₀.toEquiv, hPH_card]
  have hG_card : Nat.card G = Nat.card K * 2 ^ a := by
    rw [Nat.card_congr e.toEquiv, hH_card, hK_card]
  exact complement_and_cyclicIndexLeTwo_of_witness K P₀ a (hK_card ▸ hKodd) hP₀_card
    (exists_cyclic_index_le_two_of_mulEquiv eP₀ hPH_cyc) hG_card P

private theorem complement_and_cyclicIndexLeTwo_of_belowThreeGroup {G : Type*}
    [Group G] [Fintype G] (hG : IsBelowThreeGroup G) (P : Sylow 2 G) :
    (∃ K' : Subgroup G, K'.Normal ∧ K'.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K')) ∧
    (∃ A : Subgroup (P : Subgroup G), IsCyclic A ∧ A.index ≤ 2) := by
  classical
  rcases hG with hcyc | ⟨k, hk, m, hm, hm_odd, ⟨e⟩⟩ | ⟨n, hn, m, hm, hm_odd, ⟨e⟩⟩ |
    ⟨k, hk, m, hm, hcop_m6, ⟨e⟩⟩
  · have hPcyc : IsCyclic (P : Subgroup G) :=
      isCyclic_of_injective (P : Subgroup G).subtype Subtype.val_injective
    obtain ⟨a, ha⟩ := P.2.exists_card_eq
    set idx := (P : Subgroup G).index
    have hG_eq : Nat.card G = idx * 2 ^ a := by
      have h := Subgroup.card_mul_index (P : Subgroup G)
      rw [ha, mul_comm] at h
      exact h.symm
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hg_ord : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
    have hidx_pos : 0 < idx := by
      have hpos : 0 < Nat.card G := Nat.card_pos
      rw [hG_eq] at hpos
      exact Nat.pos_of_mul_pos_right hpos
    have hidx_odd : Odd idx := by
      by_contra hnot
      rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hnot
      obtain ⟨r, hr⟩ := hnot
      have hr_pos : 0 < r := by omega
      have hord_pow : orderOf (g ^ r) = 2 ^ (a + 1) := by
        rw [orderOf_pow' g hr_pos.ne', hg_ord, hG_eq, hr]
        have hmul : 2 * r * 2 ^ a = r * 2 ^ (a + 1) := by rw [pow_succ]; ring
        rw [hmul, Nat.gcd_eq_right (dvd_mul_right r _), Nat.mul_div_cancel_left _ hr_pos]
      let H2 : Subgroup G := Subgroup.zpowers (g ^ r)
      have hH2_card : Nat.card H2 = 2 ^ (a + 1) := by
        rw [Nat.card_zpowers, hord_pow]
      have hH2_p : IsPGroup 2 H2 := IsPGroup.of_card hH2_card
      obtain ⟨P₂, hle₂⟩ := hH2_p.exists_le_sylow
      obtain ⟨g₂, hg₂⟩ := MulAction.exists_smul_eq G P P₂
      have hg₂_sub : (P : Subgroup G).map (MulAut.conj g₂).toMonoidHom = (P₂ : Subgroup G) := by
        ext x; rw [← hg₂]; rfl
      have hP₂_card : Nat.card (P₂ : Subgroup G) = 2 ^ a := by
        rw [← ha]
        exact (Nat.card_congr ((Subgroup.equivMapOfInjective (P : Subgroup G)
          (MulAut.conj g₂).toMonoidHom (MulAut.conj g₂).injective).trans
          (MulEquiv.subgroupCongr hg₂_sub)).toEquiv).symm
      have hle_card : 2 ^ (a + 1) ≤ 2 ^ a := by
        rw [← hH2_card, ← hP₂_card]
        exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle₂)
      have hpow_pos : 0 < 2 ^ a := pow_pos (by decide) a
      rw [pow_succ] at hle_card
      omega
    let K : Subgroup G := Subgroup.zpowers (g ^ (2 ^ a))
    have hG_comm : ∀ x y : G, x * y = y * x := by
      intro x y
      obtain ⟨ix, rfl⟩ := hg x
      obtain ⟨iy, rfl⟩ := hg y
      rw [← zpow_add, ← zpow_add, add_comm]
    have hK_norm : K.Normal := ⟨fun n hn x => by
      have hcomm := hG_comm x n
      have hconj : x * n * x⁻¹ = n := by
        calc x * n * x⁻¹ = n * x * x⁻¹ := by rw [hcomm]
          _ = n := by group
      rwa [hconj]⟩
    have hK_card : Nat.card K = idx := by
      rw [Nat.card_zpowers, orderOf_pow' g (pow_ne_zero a (by decide)), hg_ord, hG_eq,
        Nat.gcd_eq_right (dvd_mul_left (2 ^ a) idx),
        Nat.mul_div_cancel _ (pow_pos (by decide) a)]
    have hP_top_cyc : ∃ A : Subgroup (P : Subgroup G), IsCyclic A ∧ A.index ≤ 2 := by
      refine ⟨⊤, ?_, by rw [Subgroup.index_top]; omega⟩
      exact (isCyclic_iff_of_mulEquiv Subgroup.topEquiv.symm).mp hPcyc
    exact complement_and_cyclicIndexLeTwo_of_witness K (P : Subgroup G) a
      (hK_card ▸ hidx_odd) ha hP_top_cyc (hK_card ▸ hG_eq) P
  · have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    let A := Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)
    let B := Multiplicative (ZMod m)
    let KH : Subgroup (A × B) := (MonoidHom.fst A B).ker
    let PH : Subgroup (A × B) := (MonoidHom.inl A B).range
    have hKH_card : Nat.card KH = m := by
      let eB : B ≃* KH :=
        { toFun := fun b => ⟨(1, b), rfl⟩
          invFun := fun x => x.1.2
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl)
          map_mul' := fun _ _ => Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
      rw [← Nat.card_congr eB.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
        ZMod.card]
    have hA_card : Fintype.card A = 2 ^ (k + 1) := by
      simp [A, ZMod.card, pow_succ]
    have hPH_equiv : A ≃* PH := MonoidHom.ofInjective (fun _ _ h => congrArg Prod.fst h)
    have hPH_card : Nat.card PH = 2 ^ (k + 1) := by
      rw [← Nat.card_congr hPH_equiv.toEquiv, Nat.card_eq_fintype_card, hA_card]
    have hA_p : IsPGroup 2 A := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hA_card])
    have hA_cyc : ∃ C : Subgroup A, IsCyclic C ∧ C.index ≤ 2 :=
      (twoGroup_exists_cyclic_index_le_two_iff hA_p).mpr
        (Or.inr (Or.inl ⟨k, hk, ⟨MulEquiv.refl A⟩⟩))
    have hH_card : Nat.card (A × B) = Nat.card KH * 2 ^ (k + 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, hA_card, Fintype.card_multiplicative,
        ZMod.card, hKH_card, mul_comm]
    exact complement_and_cyclicIndexLeTwo_of_equiv_witness e KH PH (k + 1)
      (hKH_card.symm ▸ hm_odd) hPH_card (exists_cyclic_index_le_two_of_mulEquiv hPH_equiv hA_cyc)
      hH_card P
  · have : NeZero m := ⟨by omega⟩
    let A := ModularPGroup 2 n
    let B := Multiplicative (ZMod m)
    let KH : Subgroup (A × B) := (MonoidHom.fst A B).ker
    let PH : Subgroup (A × B) := (MonoidHom.inl A B).range
    have hKH_card : Nat.card KH = m := by
      let eB : B ≃* KH :=
        { toFun := fun b => ⟨(1, b), rfl⟩
          invFun := fun x => x.1.2
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl)
          map_mul' := fun _ _ => Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
      rw [← Nat.card_congr eB.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
        ZMod.card]
    have hA_card : Fintype.card A = 2 ^ n := card_modularPGroup (by omega)
    have hPH_equiv : A ≃* PH := MonoidHom.ofInjective (fun _ _ h => congrArg Prod.fst h)
    have hPH_card : Nat.card PH = 2 ^ n := by
      rw [← Nat.card_congr hPH_equiv.toEquiv, Nat.card_eq_fintype_card, hA_card]
    have hA_p : IsPGroup 2 A := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hA_card])
    have hA_cyc : ∃ C : Subgroup A, IsCyclic C ∧ C.index ≤ 2 :=
      (twoGroup_exists_cyclic_index_le_two_iff hA_p).mpr
        (Or.inr (Or.inr (Or.inl ⟨n, hn, ⟨MulEquiv.refl A⟩⟩)))
    have hH_card : Nat.card (A × B) = Nat.card KH * 2 ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, hA_card, Fintype.card_multiplicative,
        ZMod.card, hKH_card, mul_comm]
    exact complement_and_cyclicIndexLeTwo_of_equiv_witness e KH PH n
      (hKH_card.symm ▸ hm_odd) hPH_card (exists_cyclic_index_le_two_of_mulEquiv hPH_equiv hA_cyc)
      hH_card P
  · have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    let A := CoprimeMetacyclic 3 (2 ^ k) (-1)
    let B := Multiplicative (ZMod m)
    let sndA : A →* Multiplicative (ZMod (2 ^ k)) :=
      { toFun := fun g => Multiplicative.ofAdd g.snd
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let inrA : Multiplicative (ZMod (2 ^ k)) →* A :=
      { toFun := fun y => ⟨0, Multiplicative.toAdd y⟩
        map_one' := rfl
        map_mul' := fun y₁ _ => by
          apply CoprimeMetacyclic.ext
          · change (0 : ZMod 3) +
              (metacyclicTwist 3 (2 ^ k) (-1) (Multiplicative.toAdd y₁) : ZMod 3) * 0 = 0
            ring
          · rfl }
    let π : A × B →* Multiplicative (ZMod (2 ^ k)) := sndA.comp (MonoidHom.fst A B)
    let KH : Subgroup (A × B) := π.ker
    let ι : Multiplicative (ZMod (2 ^ k)) →* A × B := (MonoidHom.inl A B).comp inrA
    let PH : Subgroup (A × B) := ι.range
    have hπ_surj : Function.Surjective π := fun y => ⟨(inrA y, 1), rfl⟩
    have hKH_idx : KH.index = 2 ^ k := by
      let eQ : (A × B) ⧸ KH ≃* Multiplicative (ZMod (2 ^ k)) :=
        QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
      rw [Subgroup.index_eq_card, Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card]
    have hAB_card : Nat.card (A × B) = (3 * m) * 2 ^ k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, card_coprimeMetacyclic,
        Fintype.card_multiplicative, ZMod.card]
      ring
    have hKH_card : Nat.card KH = 3 * m := by
      have hlag := Subgroup.card_mul_index KH
      rw [hKH_idx, hAB_card] at hlag
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) k) hlag
    have hm_odd : Odd m := by
      have h2m : Nat.Coprime 2 m := (hcop_m6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
      exact Nat.not_even_iff_odd.mp fun hev =>
        absurd (even_iff_two_dvd.mp hev) (Nat.prime_two.coprime_iff_not_dvd.mp h2m)
    have hKH_odd : Odd (Nat.card KH) := by
      rw [hKH_card]
      exact Odd.mul (by decide : Odd 3) hm_odd
    have hι_inj : Function.Injective ι := fun x y h =>
      Multiplicative.toAdd.injective (congrArg (fun q : A × B => q.1.snd) h)
    have hPH_equiv : Multiplicative (ZMod (2 ^ k)) ≃* PH := MonoidHom.ofInjective hι_inj
    have hPH_card : Nat.card PH = 2 ^ k := by
      rw [← Nat.card_congr hPH_equiv.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card]
    have hPH_cyc : ∃ C : Subgroup PH, IsCyclic C ∧ C.index ≤ 2 := by
      refine ⟨⊤, ?_, by rw [Subgroup.index_top]; omega⟩
      exact (isCyclic_iff_of_mulEquiv (hPH_equiv.trans Subgroup.topEquiv.symm)).mp inferInstance
    have hH_card : Nat.card (A × B) = Nat.card KH * 2 ^ k := by
      rw [hKH_card, hAB_card]
    exact complement_and_cyclicIndexLeTwo_of_equiv_witness e KH PH k hKH_odd hPH_card hPH_cyc
      hH_card P

/-- Every group in `IsBelowThreeGroup G` has Sylow `2`-subgroups admitting a cyclic subgroup of
index at most `2`. -/
theorem belowThreeGroup_sylowTwo_exists_cyclic_index_le_two {G : Type*} [Group G] [Fintype G]
    (hG : IsBelowThreeGroup G) (P : Sylow 2 G) :
    ∃ A : Subgroup (P : Subgroup G), IsCyclic A ∧ A.index ≤ 2 :=
  (complement_and_cyclicIndexLeTwo_of_belowThreeGroup hG P).2

/-! ### Section 3: General central-`Z_p × Z_p` embedding bound for arbitrary finite groups -/

private theorem exists_mul_mod_eq_one_of_coprime {a m : ℕ} (hm : 1 < m) (hcop : Nat.Coprime a m) :
    ∃ k : ℕ, 1 + m * ((a * k) / m) = a * k := by
  have : Fact (1 < m) := ⟨hm⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime a hcop
  refine ⟨((u⁻¹ : (ZMod m)ˣ) : ZMod m).val, ?_⟩
  have hcast : (((a * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℕ)) : ZMod m) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact Units.mul_inv u
  have hval : (a * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val) % m = 1 := by
    have h1 := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_one] at h1
  have hdiv := Nat.mod_add_div (a * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val) m
  rwa [hval] at hdiv

private theorem eq_of_pow_eq_of_coprime_order {C : Type*} [Group C] [Fintype C]
    {u₁ u₂ : C} {n : ℕ} (hpow : u₁ ^ n = u₂ ^ n)
    (hcop₁ : Nat.Coprime n (orderOf u₁)) (hcop₂ : Nat.Coprime n (orderOf u₂)) :
    u₁ = u₂ := by
  set m := orderOf u₁ * orderOf u₂
  have hpos₁ : 0 < orderOf u₁ := orderOf_pos u₁
  have hpos₂ : 0 < orderOf u₂ := orderOf_pos u₂
  have hm_pos : 0 < m := Nat.mul_pos hpos₁ hpos₂
  by_cases hm1 : m = 1
  · dsimp only [m] at hm1
    have h1 : orderOf u₁ = 1 := by nlinarith
    have h2 : orderOf u₂ = 1 := by nlinarith
    rw [orderOf_eq_one_iff.mp h1, orderOf_eq_one_iff.mp h2]
  · have hm_gt1 : 1 < m := by omega
    obtain ⟨k, hk⟩ := exists_mul_mod_eq_one_of_coprime hm_gt1 (hcop₁.mul_right hcop₂)
    have hu₁_m : u₁ ^ m = 1 := by
      dsimp only [m]; rw [pow_mul, pow_orderOf_eq_one, one_pow]
    have hu₂_m : u₂ ^ m = 1 := by
      dsimp only [m]; rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    have hnk : u₁ ^ (n * k) = u₂ ^ (n * k) := by
      rw [pow_mul, pow_mul, hpow]
    rw [← hk, pow_add, pow_one, pow_mul, hu₁_m, one_pow, mul_one,
      pow_add, pow_one, pow_mul, hu₂_m, one_pow, mul_one] at hnk
    exact hnk

private theorem mem_of_pow_mem_of_pow_prime_eq_one {C : Type*} [Group C]
    {S : Subgroup C} {v : C} {p b : ℕ} (hp : p.Prime) (hv : v ^ p = 1)
    (hb0 : 0 < b) (hbp : b < p) (hmem : v ^ b ∈ S) : v ∈ S := by
  have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr fun hd =>
    not_lt_of_ge (Nat.le_of_dvd hb0 hd) hbp).symm
  obtain ⟨k, hk⟩ := exists_mul_mod_eq_one_of_coprime hp.one_lt hcop
  have hpow : (v ^ b) ^ k = v := by
    rw [← pow_mul, ← hk, pow_add, pow_one, pow_mul, hv, one_pow, mul_one]
  exact hpow ▸ S.pow_mem hmem k

private theorem card_filter_dvd_orderOf_ge_of_central_elemAb_two {C : Type*}
    [Group C] [Fintype C] {p : ℕ} (hp : p.Prime) (E : Subgroup C) [Fintype E]
    (hE_cent : E ≤ Subgroup.center C)
    (eE : E ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    (p ^ 2 - 1) * Fintype.card C ≤
      p ^ 2 * (Finset.univ.filter (fun u : C => p ∣ orderOf u)).card := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hE_card : Fintype.card E = p ^ 2 := by
    rw [Fintype.card_congr eE.toEquiv]
    simp [ZMod.card, sq]
  have hzp_pow : ∀ z : Multiplicative (ZMod p), z ^ p = 1 := by
    intro z
    have h := pow_card_eq_one (x := z)
    rwa [Fintype.card_multiplicative, ZMod.card] at h
  have hE_pow : ∀ v : E, (v : C) ^ p = 1 := by
    intro v
    have h1 : eE (v ^ p) = 1 := by
      rw [map_pow]
      exact Prod.ext (hzp_pow (eE v).1) (hzp_pow (eE v).2)
    have hv1 : v ^ p = 1 := eE.injective (h1.trans (map_one eE).symm)
    exact congrArg Subtype.val hv1
  let Scop := Finset.univ.filter (fun u : C => ¬ p ∣ orderOf u)
  let Sdiv := Finset.univ.filter (fun u : C => p ∣ orderOf u)
  let Φ : E × {u : C // u ∈ Scop} → C := fun q => (q.1 : C) * q.2.1
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨v₁, u₁, hu₁⟩ ⟨v₂, u₂, hu₂⟩ h
    change (v₁ : C) * u₁ = (v₂ : C) * u₂ at h
    have hc₁ : Commute (v₁ : C) u₁ := (Subgroup.mem_center_iff.mp (hE_cent v₁.2) u₁).symm
    have hc₂ : Commute (v₂ : C) u₂ := (Subgroup.mem_center_iff.mp (hE_cent v₂.2) u₂).symm
    have hp₁ : ((v₁ : C) * u₁) ^ p = u₁ ^ p := by
      rw [hc₁.mul_pow, hE_pow v₁, one_mul]
    have hp₂ : ((v₂ : C) * u₂) ^ p = u₂ ^ p := by
      rw [hc₂.mul_pow, hE_pow v₂, one_mul]
    have hup : u₁ ^ p = u₂ ^ p := by rw [← hp₁, h, hp₂]
    have hnd₁ : ¬ p ∣ orderOf u₁ := (Finset.mem_filter.mp hu₁).2
    have hnd₂ : ¬ p ∣ orderOf u₂ := (Finset.mem_filter.mp hu₂).2
    have hu_eq : u₁ = u₂ := eq_of_pow_eq_of_coprime_order hup
      (hp.coprime_iff_not_dvd.mpr hnd₁) (hp.coprime_iff_not_dvd.mpr hnd₂)
    subst hu_eq
    have hv_eq : v₁ = v₂ := Subtype.ext (mul_right_cancel h)
    exact Prod.ext hv_eq rfl
  have hle_cop : p ^ 2 * Scop.card ≤ Fintype.card C := by
    have hcard_prod : Fintype.card (E × {u : C // u ∈ Scop}) = p ^ 2 * Scop.card := by
      rw [Fintype.card_prod, hE_card, Fintype.card_coe]
    rw [← hcard_prod]
    exact Fintype.card_le_of_injective Φ hΦ_inj
  have hpart : Sdiv.card + Scop.card = Fintype.card C := by
    simpa [Sdiv, Scop, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C))
        (fun u : C => p ∣ orderOf u)
  have hmulp : p ^ 2 * Sdiv.card + p ^ 2 * Scop.card = p ^ 2 * Fintype.card C := by
    rw [← mul_add, hpart]
  have hp2_ge1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  dsimp only [Sdiv] at hmulp ⊢
  rw [Nat.sub_mul, one_mul]
  omega

open Classical in
/-- **General central-`Z_p × Z_p` embedding bound with cyclic quotient projection:**
if `C ≤ G` contains a central subgroup `E ≤ Z(C)` with `E ≃* Z_p × Z_p` (`p` prime) whose image
in `G` lies in a normal subgroup `P_sub ◁ G`, then the noncyclic subgroups `K ≤ G` projecting
to cyclic subgroups of `G ⧸ P_sub` satisfy
`(p - 1) ^ 2 * (p + 1) * Fintype.card C ≤ p * ∑_{K} Nat.card (MulAut K)`. -/
theorem noncyclic_central_elemAb_two_quot_cyclic_sum_ge {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (C P_sub : Subgroup G) [P_sub.Normal] [Fintype C]
    (E : Subgroup C) [Fintype E] (hE_cent : E ≤ Subgroup.center C)
    (hE_iso : Nonempty (E ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)))
    (hE_le : E.map C.subtype ≤ P_sub) :
    (p - 1) ^ 2 * (p + 1) * Fintype.card C ≤
      p * ∑ K ∈ Finset.univ.filter
        (fun K : Subgroup G => ¬ IsCyclic K ∧ IsCyclic (K.map (QuotientGroup.mk' P_sub))),
        Nat.card (MulAut K) := by
  obtain ⟨eE⟩ := hE_iso
  have : NeZero p := ⟨hp.ne_zero⟩
  have hE_card : Fintype.card E = p ^ 2 := by
    rw [Fintype.card_congr eE.toEquiv]
    simp [ZMod.card, sq]
  have hzp_pow : ∀ z : Multiplicative (ZMod p), z ^ p = 1 := by
    intro z
    have h := pow_card_eq_one (x := z)
    rwa [Fintype.card_multiplicative, ZMod.card] at h
  have hE_pow : ∀ v : E, (v : C) ^ p = 1 := by
    intro v
    have h1 : eE (v ^ p) = 1 := by
      rw [map_pow]
      exact Prod.ext (hzp_pow (eE v).1) (hzp_pow (eE v).2)
    exact congrArg Subtype.val (eE.injective (h1.trans (map_one eE).symm))
  let D : Finset ℕ := (Fintype.card C).divisors.filter (fun d => p ∣ d)
  let ι := {d : ℕ // d ∈ D}
  have hpos_i : ∀ i : ι, 0 < i.1 := fun i =>
    Nat.pos_of_mem_divisors (Finset.mem_filter.mp i.2).1
  have hdvd_i : ∀ i : ι, p ∣ i.1 := fun i => (Finset.mem_filter.mp i.2).2
  have hgt1_i : ∀ i : ι, 1 < i.1 := fun i =>
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (hpos_i i) (hdvd_i i))
  have : ∀ i : ι, NeZero i.1 := fun i => ⟨(hpos_i i).ne'⟩
  let H : ι → Type := fun i => Multiplicative (ZMod i.1) × Multiplicative (ZMod p)
  have hH_nc : ∀ i ∈ (Finset.univ : Finset ι), ¬ IsCyclic (H i) := by
    intro i _ hcyc
    set q := i.1 / p
    have hqp : q * p = i.1 := Nat.div_mul_cancel (hdvd_i i)
    have hq_pos : 0 < q :=
      Nat.pos_of_ne_zero fun hq0 => (hpos_i i).ne' (by rw [← hqp, hq0, zero_mul])
    let ψ : ZMod p × ZMod p → {z : H i // z ^ p = 1} := fun ab =>
      ⟨(Multiplicative.ofAdd (((ab.1.val * q : ℕ) : ZMod i.1)), Multiplicative.ofAdd ab.2), by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          change p • (((ab.1.val * q : ℕ) : ZMod i.1)) = 0
          rw [nsmul_eq_mul, ← Nat.cast_mul]
          have hmul_eq : p * (ab.1.val * q) = ab.1.val * i.1 := by
            calc p * (ab.1.val * q) = ab.1.val * (q * p) := by ring
              _ = ab.1.val * i.1 := by rw [hqp]
          rw [hmul_eq, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        · exact hzp_pow _⟩
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 := congrArg (fun z : {z : H i // z ^ p = 1} => (Multiplicative.toAdd z.1.1).val) h
      have h2 := congrArg (fun z : {z : H i // z ^ p = 1} => Multiplicative.toAdd z.1.2) h
      dsimp only [ψ, toAdd_ofAdd] at h1 h2
      have hlt₁ : a₁.val * q < i.1 := by
        rw [← hqp, mul_comm q p]
        exact Nat.mul_lt_mul_of_pos_right a₁.val_lt hq_pos
      have hlt₂ : a₂.val * q < i.1 := by
        rw [← hqp, mul_comm q p]
        exact Nat.mul_lt_mul_of_pos_right a₂.val_lt hq_pos
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at h1
      have ha : a₁ = a₂ := ZMod.val_injective p (Nat.eq_of_mul_eq_mul_right hq_pos h1)
      exact Prod.ext ha h2
    have hle₁ : p ^ 2 ≤ Fintype.card {z : H i // z ^ p = 1} := by
      have hc : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by simp [ZMod.card, sq]
      rw [← hc]
      exact Fintype.card_le_of_injective ψ hψ_inj
    have hle₂ : Fintype.card {z : H i // z ^ p = 1} ≤ p := by
      have h := IsCyclic.card_pow_eq_one_le (α := H i) hp.pos
      simpa [Fintype.card_subtype] using h
    have hp2 : p < p ^ 2 := by nlinarith [hp.two_le]
    omega
  have hH_ni : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι),
      i ≠ j → ¬ Nonempty (H i ≃* H j) := by
    intro i _ j _ hij ⟨e⟩
    have hcard := Fintype.card_congr e.toEquiv
    simp only [H, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card] at hcard
    exact hij (Subtype.ext (Nat.eq_of_mul_eq_mul_right hp.pos hcard))
  let Ppred : Subgroup G → Prop :=
    fun K => ¬ IsCyclic K ∧ IsCyclic (K.map (QuotientGroup.mk' P_sub))
  let Qpred : Subgroup G → Prop := fun K => IsCyclic (K.map (QuotientGroup.mk' P_sub))
  have hsum_ge := sum_subgroup_ge_sum_inj_and (G := G) (Finset.univ : Finset ι) H
    Ppred Qpred
    (fun i hi K ⟨eK⟩ hQ => ⟨fun hKc => hH_nc i hi ((isCyclic_iff_of_mulEquiv eK).mpr hKc), hQ⟩)
    hH_ni
  have hterm_ge : ∀ i : ι,
      p * (p - 1) * (Finset.univ.filter (fun u : C => orderOf u = i.1)).card ≤
        Nat.card {f : H i →* G // Function.Injective f ∧ Qpred f.range} := by
    intro i
    have : Fact (1 < i.1) := ⟨hgt1_i i⟩
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    set q := i.1 / p
    have hqp : q * p = i.1 := Nat.div_mul_cancel (hdvd_i i)
    have hq_pos : 0 < q :=
      Nat.pos_of_ne_zero fun hq0 => (hpos_i i).ne' (by rw [← hqp, hq0, zero_mul])
    let Ui := {u : C // u ∈ Finset.univ.filter (fun u : C => orderOf u = i.1)}
    let Vu : Ui → Type _ := fun u => {v : E // (v : C) ∉ Subgroup.zpowers (u.1 ^ q)}
    have hVu_card : ∀ u : Ui, p * (p - 1) ≤ Fintype.card (Vu u) := by
      intro u
      have hu_ord : orderOf u.1 = i.1 := (Finset.mem_filter.mp u.2).2
      have huq_ord : orderOf (u.1 ^ q) = p := by
        rw [orderOf_pow' u.1 hq_pos.ne', hu_ord]
        have hgcd : Nat.gcd i.1 q = q := Nat.gcd_eq_right ⟨p, by rw [← hqp, mul_comm]⟩
        rw [hgcd]
        exact Nat.div_eq_of_eq_mul_right hq_pos hqp.symm
      let Win := {v : E // (v : C) ∈ Subgroup.zpowers (u.1 ^ q)}
      let ιW : Win → Subgroup.zpowers (u.1 ^ q) := fun v => ⟨(v.1 : C), v.2⟩
      have hιW_inj : Function.Injective ιW := fun v₁ v₂ h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : Subgroup.zpowers (u.1 ^ q) => (z : C)) h))
      have hWin_le : Fintype.card Win ≤ p := by
        have hle := Fintype.card_le_of_injective ιW hιW_inj
        rw [← Nat.card_eq_fintype_card (α := Subgroup.zpowers (u.1 ^ q)),
          Nat.card_zpowers, huq_ord] at hle
        exact hle
      have hsum_E : Fintype.card (Vu u) + Fintype.card Win = p ^ 2 := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset E))
          (fun v : E => (v : C) ∉ Subgroup.zpowers (u.1 ^ q))
        simp only [Vu, Win, Fintype.card_subtype, Finset.card_univ, hE_card,
          Decidable.not_not] at h1 ⊢
        exact h1
      have hsub : p * (p - 1) = p ^ 2 - p := by
        rw [Nat.mul_sub_left_distrib, mul_one, sq]
      rw [hsub]
      omega
    let mkHom : (Σ u : Ui, Vu u) → {f : H i →* G // Function.Injective f ∧ Qpred f.range} :=
      fun ⟨u, v⟩ =>
        have hu_ord : orderOf u.1 = i.1 := (Finset.mem_filter.mp u.2).2
        have hu_pow : u.1 ^ i.1 = 1 := by simpa only [hu_ord] using pow_orderOf_eq_one u.1
        have hv_pow : (v.1 : C) ^ p = 1 := hE_pow v.1
        have hv_comm : ∀ c : C, c * (v.1 : C) = (v.1 : C) * c :=
          Subgroup.mem_center_iff.mp (hE_cent v.1.2)
        let φ : H i →* C :=
          { toFun := fun xy =>
              u.1 ^ (Multiplicative.toAdd xy.1).val *
                (v.1 : C) ^ (Multiplicative.toAdd xy.2).val
            map_one' := by simp [ZMod.val_zero]
            map_mul' := fun xy₁ xy₂ => by
              change u.1 ^ (Multiplicative.toAdd xy₁.1 + Multiplicative.toAdd xy₂.1).val *
                  (v.1 : C) ^ (Multiplicative.toAdd xy₁.2 + Multiplicative.toAdd xy₂.2).val = _
              rw [ZMod.val_add, ZMod.val_add, pow_add_mod_eq_mul hu_pow,
                pow_add_mod_eq_mul hv_pow]
              have hmid : u.1 ^ (Multiplicative.toAdd xy₂.1).val *
                    (v.1 : C) ^ (Multiplicative.toAdd xy₁.2).val =
                  (v.1 : C) ^ (Multiplicative.toAdd xy₁.2).val *
                    u.1 ^ (Multiplicative.toAdd xy₂.1).val :=
                ((Commute.pow_right (hv_comm _) _).pow_left _).eq
              calc u.1 ^ (Multiplicative.toAdd xy₁.1).val *
                      u.1 ^ (Multiplicative.toAdd xy₂.1).val *
                      ((v.1 : C) ^ (Multiplicative.toAdd xy₁.2).val *
                        (v.1 : C) ^ (Multiplicative.toAdd xy₂.2).val)
                  = u.1 ^ (Multiplicative.toAdd xy₁.1).val *
                      (u.1 ^ (Multiplicative.toAdd xy₂.1).val *
                        (v.1 : C) ^ (Multiplicative.toAdd xy₁.2).val) *
                      (v.1 : C) ^ (Multiplicative.toAdd xy₂.2).val := by group
                _ = u.1 ^ (Multiplicative.toAdd xy₁.1).val *
                      ((v.1 : C) ^ (Multiplicative.toAdd xy₁.2).val *
                        u.1 ^ (Multiplicative.toAdd xy₂.1).val) *
                      (v.1 : C) ^ (Multiplicative.toAdd xy₂.2).val := by rw [hmid]
                _ = (u.1 ^ (Multiplicative.toAdd xy₁.1).val *
                      (v.1 : C) ^ (Multiplicative.toAdd xy₁.2).val) *
                      (u.1 ^ (Multiplicative.toAdd xy₂.1).val *
                        (v.1 : C) ^ (Multiplicative.toAdd xy₂.2).val) := by group }
        have hφ_inj : Function.Injective φ := by
          rw [injective_iff_map_eq_one']
          rintro ⟨x, y⟩
          constructor
          · intro hxy
            set a := (Multiplicative.toAdd x).val
            set b := (Multiplicative.toAdd y).val
            change u.1 ^ a * (v.1 : C) ^ b = 1 at hxy
            by_cases hb0 : b = 0
            · rw [hb0, pow_zero, mul_one] at hxy
              have ha0 : a = 0 := Nat.eq_zero_of_dvd_of_lt
                (hu_ord ▸ orderOf_dvd_of_pow_eq_one hxy) (Multiplicative.toAdd x).val_lt
              exact Prod.ext
                (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp ha0))
                (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hb0))
            · exfalso
              have hc_ab : Commute (u.1 ^ a) ((v.1 : C) ^ b) :=
                ((Commute.pow_right (hv_comm _) _).pow_left _).eq
              have hup1 : u.1 ^ (a * p) = 1 := by
                have h1 := congrArg (· ^ p) hxy
                rw [one_pow, hc_ab.mul_pow, ← pow_mul u.1 a p, ← pow_mul (v.1 : C) b p,
                  mul_comm b p, pow_mul (v.1 : C) p b, hv_pow, one_pow, mul_one] at h1
                exact h1
              have hdvd_ap : q * p ∣ a * p := by
                rw [hqp, ← hu_ord]
                exact orderOf_dvd_of_pow_eq_one hup1
              obtain ⟨r, hr⟩ := (Nat.mul_dvd_mul_iff_right hp.pos).mp hdvd_ap
              have hua_mem : u.1 ^ a ∈ Subgroup.zpowers (u.1 ^ q) := by
                rw [hr, pow_mul]
                exact Subgroup.npow_mem_zpowers (u.1 ^ q) r
              have hvb_eq : (v.1 : C) ^ b = (u.1 ^ a)⁻¹ :=
                eq_inv_of_mul_eq_one_right hxy
              have hvb_mem : (v.1 : C) ^ b ∈ Subgroup.zpowers (u.1 ^ q) := by
                rw [hvb_eq]
                exact (Subgroup.zpowers (u.1 ^ q)).inv_mem hua_mem
              exact v.2 (mem_of_pow_mem_of_pow_prime_eq_one hp hv_pow
                (Nat.pos_of_ne_zero hb0) (Multiplicative.toAdd y).val_lt hvb_mem)
          · intro h; rw [h, map_one]
        let f : H i →* G := C.subtype.comp φ
        have hf_inj : Function.Injective f := Subtype.val_injective.comp hφ_inj
        have hf_quot : Qpred f.range := by
          let π := QuotientGroup.mk' P_sub
          have hle_z : f.range.map π ≤ Subgroup.zpowers (π (u.1 : G)) := by
            rintro _ ⟨_, ⟨xy, rfl⟩, rfl⟩
            change π ((u.1 : G) ^ (Multiplicative.toAdd xy.1).val *
              ((v.1 : C) : G) ^ (Multiplicative.toAdd xy.2).val) ∈ _
            have hvP : ((v.1 : C) : G) ∈ P_sub := hE_le ⟨v.1, v.1.2, rfl⟩
            have hπv : π ((v.1 : C) : G) = 1 := (QuotientGroup.eq_one_iff _).mpr hvP
            rw [map_mul, map_pow, map_pow, hπv, one_pow, mul_one]
            exact Subgroup.npow_mem_zpowers _ _
          exact isCyclic_of_injective (Subgroup.inclusion hle_z) (Subgroup.inclusion_injective hle_z)
        ⟨f, hf_inj, hf_quot⟩
    have hmk_inj : Function.Injective mkHom := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      have hf1 := congrArg (fun w : {f : H i →* G // Function.Injective f ∧ Qpred f.range} =>
        w.1 (Multiplicative.ofAdd (1 : ZMod i.1), 1)) h
      have hf2 := congrArg (fun w : {f : H i →* G // Function.Injective f ∧ Qpred f.range} =>
        w.1 (1, Multiplicative.ofAdd (1 : ZMod p))) h
      change ((u₁.1 : C) : G) ^ (1 : ZMod i.1).val * ((v₁.1 : C) : G) ^ (0 : ZMod p).val =
        ((u₂.1 : C) : G) ^ (1 : ZMod i.1).val * ((v₂.1 : C) : G) ^ (0 : ZMod p).val at hf1
      change ((u₁.1 : C) : G) ^ (0 : ZMod i.1).val * ((v₁.1 : C) : G) ^ (1 : ZMod p).val =
        ((u₂.1 : C) : G) ^ (0 : ZMod i.1).val * ((v₂.1 : C) : G) ^ (1 : ZMod p).val at hf2
      rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one, pow_one, pow_zero,
        mul_one] at hf1
      rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, pow_zero, pow_one,
        one_mul] at hf2
      have hu_eq : u₁ = u₂ := Subtype.ext (Subtype.ext hf1)
      subst hu_eq
      have hv_eq : v₁ = v₂ := Subtype.ext (Subtype.ext (Subtype.ext hf2))
      subst hv_eq
      rfl
    have : Finite {f : H i →* G // Function.Injective f ∧ Qpred f.range} :=
      Finite.of_injective (fun w => (w.1 : H i → G)) (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
    let : Fintype {f : H i →* G // Function.Injective f ∧ Qpred f.range} :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hle_sig := Fintype.card_le_of_injective mkHom hmk_inj
    rw [Fintype.card_sigma] at hle_sig
    have hsum_lb : p * (p - 1) * (Finset.univ.filter (fun u : C => orderOf u = i.1)).card ≤
        ∑ u : Ui, Fintype.card (Vu u) := by
      calc p * (p - 1) * (Finset.univ.filter (fun u : C => orderOf u = i.1)).card
          = ∑ _u : Ui, p * (p - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
        _ ≤ ∑ u : Ui, Fintype.card (Vu u) := Finset.sum_le_sum fun u _ => hVu_card u
    exact hsum_lb.trans hle_sig
  let Sdiv := Finset.univ.filter (fun u : C => p ∣ orderOf u)
  have hSdiv_eq : Sdiv.card =
      ∑ i : ι, (Finset.univ.filter (fun u : C => orderOf u = i.1)).card := by
    have hmap : ∀ u ∈ Sdiv, orderOf u ∈ D := by
      intro u hu
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨orderOf_dvd_card, Fintype.card_ne_zero⟩, (Finset.mem_filter.mp hu).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine (Finset.sum_congr rfl fun d hd => ?_).trans
      (Finset.sum_coe_sort D (fun d =>
        (Finset.univ.filter (fun u : C => orderOf u = d)).card)).symm
    congr 1
    ext u
    simp only [Sdiv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp hd).2, h⟩⟩
  have hsum_div : p * (p - 1) * Sdiv.card ≤
      ∑ K ∈ Finset.univ.filter Ppred, Nat.card (MulAut K) := by
    rw [hSdiv_eq, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => hterm_ge i).trans hsum_ge
  have hcard_div := card_filter_dvd_orderOf_ge_of_central_elemAb_two hp E hE_cent eE
  have hp1 : 1 ≤ p := hp.pos
  have halg : (p - 1) ^ 2 * (p + 1) = (p - 1) * (p ^ 2 - 1) := by
    zify [hp1, Nat.one_le_pow 2 p hp.pos]
    ring
  calc (p - 1) ^ 2 * (p + 1) * Fintype.card C
      = (p - 1) * ((p ^ 2 - 1) * Fintype.card C) := by rw [halg, mul_assoc]
    _ ≤ (p - 1) * (p ^ 2 * Sdiv.card) := Nat.mul_le_mul_left _ hcard_div
    _ = p * (p * (p - 1) * Sdiv.card) := by ring
    _ ≤ p * ∑ K ∈ Finset.univ.filter Ppred, Nat.card (MulAut K) :=
        Nat.mul_le_mul_left p hsum_div

/-! ### Section 4: Supersolvable groups, Zappa's theorem, and Problem 7.2 classification -/

/-- A group `G` is supersolvable if it possesses a finite normal series
`⊥ = s 0 ≤ s 1 ≤ ⋯ ≤ s r = ⊤` of normal subgroups of `G` with cyclic factors
`s (i + 1) / s i`. -/
def IsSupersolvable (G : Type*) [Group G] : Prop :=
  ∃ (r : ℕ) (s : ℕ → Subgroup G),
    s 0 = ⊥ ∧ s r = ⊤ ∧
    ∀ i ≤ r, ∃ (_ : (s i).Normal),
      i < r → s i ≤ s (i + 1) ∧
        IsCyclic (↥(s (i + 1)) ⧸ (s i).subgroupOf (s (i + 1)))

private theorem isCyclic_of_surjective_hom {A B : Type*} [Group A] [Group B] [IsCyclic A]
    (f : A →* B) (hf : Function.Surjective f) : IsCyclic B := by
  obtain ⟨g, hg⟩ := ‹IsCyclic A›.exists_generator
  refine ⟨⟨f g, fun y => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨k, rfl⟩ := hg x
  exact ⟨k, (map_zpow f g k).symm⟩

theorem IsSupersolvable.of_isCyclic {G : Type*} [Group G] (hG : IsCyclic G) :
    IsSupersolvable G := by
  let s : ℕ → Subgroup G
    | 0 => ⊥
    | _ => ⊤
  refine ⟨1, s, rfl, rfl, fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine ⟨inferInstance, fun _ => ⟨bot_le, ?_⟩⟩
    have : IsCyclic (↥(s 1)) :=
      (isCyclic_iff_of_mulEquiv (Subgroup.topEquiv (G := G)).symm).mp hG
    exact isCyclic_of_surjective_hom
      (QuotientGroup.mk' ((s 0).subgroupOf (s 1))) (QuotientGroup.mk'_surjective _)
  · exact ⟨inferInstance, fun hlt => absurd hlt (Nat.lt_irrefl 1)⟩

theorem IsSupersolvable.comap_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (hH : IsSupersolvable H) :
    IsSupersolvable G := by
  obtain ⟨r, s, hs0, hsr, hstep⟩ := hH
  let sG : ℕ → Subgroup G := fun i => (s i).comap f
  have hsG0 : sG 0 = ⊥ := by
    ext x
    simp only [sG, hs0, Subgroup.mem_comap, Subgroup.mem_bot]
    exact ⟨fun hx => hf (hx.trans (map_one f).symm), fun hx => by rw [hx, map_one]⟩
  refine ⟨r, sG, hsG0, by simp [sG, hsr], fun i hi => ?_⟩
  obtain ⟨_, hfi⟩ := hstep i hi
  refine ⟨inferInstance, fun hlt => ?_⟩
  obtain ⟨hle, _⟩ := hfi hlt
  refine ⟨Subgroup.comap_mono hle, ?_⟩
  let N_G := (sG i).subgroupOf (sG (i + 1))
  let N_H := (s i).subgroupOf (s (i + 1))
  let ψ : ↥(sG (i + 1)) →* ↥(s (i + 1)) ⧸ N_H :=
    (QuotientGroup.mk' N_H).comp
      { toFun := fun x => ⟨f x.1, x.2⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun x y => Subtype.ext (map_mul f x.1 y.1) }
  have hker : ∀ x ∈ N_G, ψ x = 1 := fun x hx =>
    (QuotientGroup.eq_one_iff _).mpr hx
  let Ψ := QuotientGroup.lift N_G ψ hker
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_one']
    intro q
    refine QuotientGroup.induction_on q fun x => ?_
    constructor
    · intro h1
      change QuotientGroup.mk' N_H ⟨f x.1, x.2⟩ = 1 at h1
      have hmem : (⟨f x.1, x.2⟩ : ↥(s (i + 1))) ∈ N_H := (QuotientGroup.eq_one_iff _).mp h1
      exact (QuotientGroup.eq_one_iff _).mpr hmem
    · intro h1; rw [h1, map_one]
  exact isCyclic_of_injective Ψ hΨ_inj

theorem IsSupersolvable.subgroup {G : Type*} [Group G] (hG : IsSupersolvable G)
    (H : Subgroup G) : IsSupersolvable H :=
  hG.comap_of_injective H.subtype Subtype.val_injective

theorem IsSupersolvable.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hH : IsSupersolvable H) : IsSupersolvable G :=
  hH.comap_of_injective e.toMonoidHom e.injective

theorem IsSupersolvable.quotient {G : Type*} [Group G] (hG : IsSupersolvable G)
    (K : Subgroup G) [K.Normal] : IsSupersolvable (G ⧸ K) := by
  obtain ⟨r, s, hs0, hsr, hstep⟩ := hG
  let π := QuotientGroup.mk' K
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective K
  let sQ : ℕ → Subgroup (G ⧸ K) := fun i => (s i).map π
  have hsQ_top : sQ r = ⊤ := by
    ext q
    obtain ⟨g, rfl⟩ := hπ_surj q
    simp only [sQ, hsr, Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨g, rfl⟩
  refine ⟨r, sQ, by simp [sQ, hs0], hsQ_top, fun i hi => ?_⟩
  obtain ⟨hNi, hfi⟩ := hstep i hi
  have : (sQ i).Normal := ⟨fun y ⟨x, hx, hy⟩ q => by
    subst hy
    obtain ⟨g, rfl⟩ := hπ_surj q
    refine ⟨g * x * g⁻¹, hNi.conj_mem x hx g, ?_⟩
    simp [map_mul]⟩
  refine ⟨inferInstance, fun hlt => ?_⟩
  obtain ⟨hle, _⟩ := hfi hlt
  refine ⟨Subgroup.map_mono hle, ?_⟩
  let N_G := (s i).subgroupOf (s (i + 1))
  let N_Q := (sQ i).subgroupOf (sQ (i + 1))
  let α : ↥(s (i + 1)) →* ↥(sQ (i + 1)) :=
    { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
  have hα_surj : Function.Surjective α := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let Φ : ↥(s (i + 1)) →* ↥(sQ (i + 1)) ⧸ N_Q := (QuotientGroup.mk' N_Q).comp α
  have hker : ∀ x ∈ N_G, Φ x = 1 := fun x hx =>
    (QuotientGroup.eq_one_iff _).mpr ⟨x.1, hx, rfl⟩
  let Ψ := QuotientGroup.lift N_G Φ hker
  have hΨ_surj : Function.Surjective Ψ := by
    intro q
    refine QuotientGroup.induction_on q fun y => ?_
    obtain ⟨x, rfl⟩ := hα_surj y
    exact ⟨QuotientGroup.mk' N_G x, rfl⟩
  exact isCyclic_of_surjective_hom Ψ hΨ_surj

theorem IsSupersolvable.of_normal_cyclic_quotient {G : Type*} [Group G]
    (N : Subgroup G) [hN_norm : N.Normal] (hN : IsCyclic N) (hQ : IsCyclic (G ⧸ N)) :
    IsSupersolvable G := by
  let s : ℕ → Subgroup G
    | 0 => ⊥
    | 1 => N
    | _ => ⊤
  refine ⟨2, s, rfl, rfl, fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · refine ⟨(inferInstance : (⊥ : Subgroup G).Normal), fun _ => ⟨bot_le, ?_⟩⟩
    exact @isCyclic_of_surjective_hom _ _ _ _ hN
      (QuotientGroup.mk' ((s 0).subgroupOf (s 1))) (QuotientGroup.mk'_surjective _)
  · refine ⟨hN_norm, fun _ => ⟨le_top, ?_⟩⟩
    have : IsCyclic (G ⧸ N) := hQ
    let N_top : Subgroup (⊤ : Subgroup G) := N.subgroupOf ⊤
    let ψ : ↥(⊤ : Subgroup G) →* G ⧸ N := (QuotientGroup.mk' N).comp (⊤ : Subgroup G).subtype
    have hker : ∀ x ∈ N_top, ψ x = 1 := fun x hx => (QuotientGroup.eq_one_iff _).mpr hx
    let Ψ := QuotientGroup.lift N_top ψ hker
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_one']
      intro q
      refine QuotientGroup.induction_on q fun x => ?_
      constructor
      · intro h1
        change QuotientGroup.mk' N (x : G) = 1 at h1
        have hmem : (x : G) ∈ N := (QuotientGroup.eq_one_iff _).mp h1
        exact (QuotientGroup.eq_one_iff _).mpr hmem
      · intro h1; rw [h1, map_one]
    exact isCyclic_of_injective Ψ hΨ_inj
  · exact ⟨(inferInstance : (⊤ : Subgroup G).Normal), fun hlt => absurd hlt (Nat.lt_irrefl 2)⟩

theorem IsSupersolvable.prod_cyclic_right {A B : Type*} [Group A] [Group B]
    (hA : IsSupersolvable A) [IsCyclic B] : IsSupersolvable (A × B) := by
  obtain ⟨r, s, hs0, hsr, hstep⟩ := hA
  let fstHom := MonoidHom.fst A B
  let sP : ℕ → Subgroup (A × B)
    | 0 => ⊥
    | j + 1 => (s j).comap fstHom
  have hsP_top : sP (r + 1) = ⊤ := by
    change (s r).comap fstHom = ⊤
    rw [hsr]
    rfl
  refine ⟨r + 1, sP, rfl, hsP_top, fun k hk => ?_⟩
  cases k with
  | zero =>
    refine ⟨(inferInstance : (⊥ : Subgroup (A × B)).Normal), fun _ => ⟨bot_le, ?_⟩⟩
    have hsP1 : sP 1 = fstHom.ker := by
      change (s 0).comap fstHom = fstHom.ker
      rw [hs0]; rfl
    let eB : B ≃* ↥(sP 1) :=
      { toFun := fun b => ⟨(1, b), by rw [hsP1]; rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun x => by
          have hx2 : x.1 ∈ (s 0).comap fstHom := x.2
          rw [hs0] at hx2
          have hx1 : x.1.1 = 1 := hx2
          exact Subtype.ext (Prod.ext hx1.symm rfl)
        map_mul' := fun _ _ => Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
    have hcyc1 : IsCyclic ↥(sP 1) := (isCyclic_iff_of_mulEquiv eB).mp inferInstance
    exact @isCyclic_of_surjective_hom _ _ _ _ hcyc1
      (QuotientGroup.mk' ((sP 0).subgroupOf (sP 1))) (QuotientGroup.mk'_surjective _)
  | succ j =>
    obtain ⟨_, hfj⟩ := hstep j (by omega)
    refine ⟨inferInstance, fun hlt => ?_⟩
    obtain ⟨hle, _⟩ := hfj (by omega)
    refine ⟨Subgroup.comap_mono hle, ?_⟩
    let N_P := (sP (j + 1)).subgroupOf (sP (j + 1 + 1))
    let N_A := (s j).subgroupOf (s (j + 1))
    let ψ : ↥(sP (j + 1 + 1)) →* ↥(s (j + 1)) ⧸ N_A :=
      (QuotientGroup.mk' N_A).comp
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
    have hker : ∀ x ∈ N_P, ψ x = 1 := fun x hx =>
      (QuotientGroup.eq_one_iff _).mpr hx
    let Ψ := QuotientGroup.lift N_P ψ hker
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_one']
      intro q
      refine QuotientGroup.induction_on q fun x => ?_
      constructor
      · intro h1
        change QuotientGroup.mk' N_A ⟨x.1.1, x.2⟩ = 1 at h1
        have hmem : (⟨x.1.1, x.2⟩ : ↥(s (j + 1))) ∈ N_A := (QuotientGroup.eq_one_iff _).mp h1
        exact (QuotientGroup.eq_one_iff _).mpr hmem
      · intro h1; rw [h1, map_one]
    exact isCyclic_of_injective Ψ hΨ_inj

/-- Every group in the four families of Problem 7.2 (`IsBelowThreeGroup G`) is supersolvable. -/
theorem belowThreeGroup_isSupersolvable {G : Type*} [Group G] [Fintype G]
    (hG : IsBelowThreeGroup G) : IsSupersolvable G := by
  rcases hG with hcyc | ⟨k, _, m, hm, _, ⟨e⟩⟩ | ⟨n, hn, m, hm, _, ⟨e⟩⟩ |
    ⟨k, _, m, hm, _, ⟨e⟩⟩
  · exact IsSupersolvable.of_isCyclic hcyc
  · have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have h1 : IsSupersolvable (Multiplicative (ZMod (2 ^ k))) :=
      IsSupersolvable.of_isCyclic inferInstance
    exact IsSupersolvable.of_mulEquiv e (h1.prod_cyclic_right.prod_cyclic_right)
  · have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
    let sndM : ModularPGroup 2 n →* Multiplicative (ZMod 2) :=
      { toFun := fun g => Multiplicative.ofAdd g.snd
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsnd_surj : Function.Surjective sndM := fun y =>
      ⟨⟨0, Multiplicative.toAdd y⟩, ofAdd_toAdd y⟩
    let eKer : Multiplicative (ZMod (2 ^ (n - 1))) ≃* sndM.ker :=
      { toFun := fun x => ⟨⟨Multiplicative.toAdd x, 0⟩, rfl⟩
        invFun := fun g => Multiplicative.ofAdd g.1.fst
        left_inv := fun x => ofAdd_toAdd x
        right_inv := fun g => Subtype.ext (by
          have hg2 : g.1.snd = 0 := Multiplicative.ofAdd.injective g.2
          cases g with | mk g hg => cases g; simp_all)
        map_mul' := fun x y => Subtype.ext (by
          symm
          apply ModularPGroup.ext
          · change Multiplicative.toAdd x +
              Multiplicative.toAdd y * modTwist 2 n 0 =
              Multiplicative.toAdd x + Multiplicative.toAdd y
            have ht0 : modTwist 2 n 0 = 1 := by unfold modTwist; split_ifs <;> simp
            rw [ht0, mul_one]
          · exact add_zero 0) }
    have hker_cyc : IsCyclic sndM.ker :=
      (isCyclic_iff_of_mulEquiv eKer).mp inferInstance
    have hquot_cyc : IsCyclic (ModularPGroup 2 n ⧸ sndM.ker) :=
      (isCyclic_iff_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective sndM hsnd_surj)).mpr
        inferInstance
    exact IsSupersolvable.of_mulEquiv e
      ((IsSupersolvable.of_normal_cyclic_quotient sndM.ker hker_cyc hquot_cyc).prod_cyclic_right)
  · have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    let sndC : CoprimeMetacyclic 3 (2 ^ k) (-1) →* Multiplicative (ZMod (2 ^ k)) :=
      { toFun := fun g => Multiplicative.ofAdd g.snd
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsnd_surj : Function.Surjective sndC := fun y =>
      ⟨⟨0, Multiplicative.toAdd y⟩, ofAdd_toAdd y⟩
    let eKer : Multiplicative (ZMod 3) ≃* sndC.ker :=
      { toFun := fun x => ⟨⟨Multiplicative.toAdd x, 0⟩, rfl⟩
        invFun := fun g => Multiplicative.ofAdd g.1.fst
        left_inv := fun x => ofAdd_toAdd x
        right_inv := fun g => Subtype.ext (by
          have hg2 : g.1.snd = 0 := Multiplicative.ofAdd.injective g.2
          cases g with | mk g hg => cases g; simp_all)
        map_mul' := fun x y => Subtype.ext (by
          symm
          apply CoprimeMetacyclic.ext
          · change Multiplicative.toAdd x +
              (metacyclicTwist 3 (2 ^ k) (-1) 0 : ZMod 3) * Multiplicative.toAdd y =
              Multiplicative.toAdd x + Multiplicative.toAdd y
            have ht0 : metacyclicTwist 3 (2 ^ k) (-1) 0 = 1 := by
              unfold metacyclicTwist; split_ifs <;> simp
            rw [ht0, Units.val_one, one_mul]
          · exact add_zero 0) }
    have hker_cyc : IsCyclic sndC.ker :=
      (isCyclic_iff_of_mulEquiv eKer).mp inferInstance
    have hquot_cyc : IsCyclic (CoprimeMetacyclic 3 (2 ^ k) (-1) ⧸ sndC.ker) :=
      (isCyclic_iff_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective sndC hsnd_surj)).mpr
        inferInstance
    exact IsSupersolvable.of_mulEquiv e
      ((IsSupersolvable.of_normal_cyclic_quotient sndC.ker hker_cyc hquot_cyc).prod_cyclic_right)

private theorem exists_normal_prime_card_of_isSupersolvable {G : Type*} [Group G] [Fintype G]
    (hG : IsSupersolvable G) (hcard : 1 < Fintype.card G) :
    ∃ (G₁ : Subgroup G) (q : ℕ), G₁.Normal ∧ q.Prime ∧ Nat.card G₁ = q := by
  classical
  obtain ⟨r, s, hs0, hsr, hstep⟩ := hG
  have hex_i : ∃ i < r, s i = ⊥ ∧ s (i + 1) ≠ ⊥ := by
    have hsr_ne : s r ≠ ⊥ := by
      rw [hsr]
      intro htop
      have h1 : Fintype.card G = 1 := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv,
          htop, Subgroup.card_bot]
      omega
    have haux : ∀ k ≤ r, s k ≠ ⊥ → ∃ i < k, s i = ⊥ ∧ s (i + 1) ≠ ⊥ := by
      intro k
      induction k with
      | zero => intro _ hne; exact absurd hs0 hne
      | succ k ih =>
        intro hk hne
        by_cases hsk : s k = ⊥
        · exact ⟨k, Nat.lt_succ_self k, hsk, hne⟩
        · obtain ⟨i, hik, hi0, hi1⟩ := ih (Nat.le_of_succ_le hk) hsk
          exact ⟨i, Nat.lt_succ_of_lt hik, hi0, hi1⟩
    exact haux r (le_refl r) hsr_ne
  obtain ⟨i, hi_lt, hsi0, hsi1_ne⟩ := hex_i
  obtain ⟨_, hfi⟩ := hstep i (Nat.le_of_lt hi_lt)
  obtain ⟨hNi1, _⟩ := hstep (i + 1) hi_lt
  obtain ⟨_, _⟩ := hfi hi_lt
  let M := s (i + 1)
  have hM_cyc : IsCyclic M := by
    let N0 := (s i).subgroupOf M
    let π0 := QuotientGroup.mk' N0
    have hπ0_inj : Function.Injective π0 := by
      rw [injective_iff_map_eq_one']
      intro x
      constructor
      · intro h1
        have hmem : x ∈ N0 := (QuotientGroup.eq_one_iff x).mp h1
        have hmemG : (x : G) ∈ s i := hmem
        rw [hsi0, Subgroup.mem_bot] at hmemG
        exact Subtype.ext hmemG
      · intro h1; rw [h1, map_one]
    exact isCyclic_of_injective π0 hπ0_inj
  have hM_gt1 : 1 < Nat.card M := by
    have : Nontrivial M := (Subgroup.bot_or_nontrivial M).resolve_left hsi1_ne
    exact Finite.one_lt_card
  set q := (Nat.card M).minFac
  have hq_prime : q.Prime := Nat.minFac_prime hM_gt1.ne'
  have hq_dvd : q ∣ Nat.card M := Nat.minFac_dvd (Nat.card M)
  obtain ⟨m₀, hm₀⟩ := hM_cyc.exists_generator
  have hM_comm : ∀ x y : M, x * y = y * x := by
    intro x y
    obtain ⟨ix, rfl⟩ := hm₀ x
    obtain ⟨iy, rfl⟩ := hm₀ y
    rw [← zpow_add, ← zpow_add, add_comm]
  let G₁ : Subgroup G :=
    { carrier := {x : G | x ∈ M ∧ x ^ q = 1}
      one_mem' := ⟨M.one_mem, one_pow q⟩
      mul_mem' := fun {x y} ⟨hxM, hxq⟩ ⟨hyM, hyq⟩ => by
        refine ⟨M.mul_mem hxM hyM, ?_⟩
        have hc : Commute x y := congrArg Subtype.val (hM_comm ⟨x, hxM⟩ ⟨y, hyM⟩)
        rw [hc.mul_pow, hxq, hyq, one_mul]
      inv_mem' := fun {x} ⟨hxM, hxq⟩ => ⟨M.inv_mem hxM, by rw [inv_pow, hxq, inv_one]⟩ }
  have hG₁_norm : G₁.Normal := ⟨fun x ⟨hxM, hxq⟩ g => by
    refine ⟨hNi1.conj_mem x hxM g, ?_⟩
    have hcp : ∀ k : ℕ, (g * x * g⁻¹) ^ k = g * x ^ k * g⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (g * x * g⁻¹) ^ (k + 1) = (g * x * g⁻¹) ^ k * (g * x * g⁻¹) := pow_succ _ _
          _ = (g * x ^ k * g⁻¹) * (g * x * g⁻¹) := by rw [ih]
          _ = g * x ^ (k + 1) * g⁻¹ := by rw [pow_succ]; group
    rw [hcp, hxq, mul_one, mul_inv_cancel]⟩
  have hm₀_ord : orderOf (m₀ : G) = Nat.card M := by
    have h1 : orderOf m₀ = Nat.card M := orderOf_eq_card_of_forall_mem_zpowers hm₀
    rwa [← Subgroup.orderOf_coe] at h1
  set d := Nat.card M / q
  have hdq : d * q = Nat.card M := Nat.div_mul_cancel hq_dvd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
    rw [hd0, zero_mul] at hdq; omega
  have hz_ord : orderOf ((m₀ : G) ^ d) = q := by
    rw [orderOf_pow' (m₀ : G) hd_pos.ne', hm₀_ord,
      Nat.gcd_eq_right ⟨q, by rw [← hdq, mul_comm]⟩]
    exact Nat.div_eq_of_eq_mul_right hd_pos hdq.symm
  have hz_mem : (m₀ : G) ^ d ∈ G₁ :=
    ⟨M.pow_mem m₀.2 d, by rw [← pow_mul, hdq, ← hm₀_ord, pow_orderOf_eq_one]⟩
  have hge_q : q ≤ Nat.card G₁ := by
    have hle_sub : Subgroup.zpowers ((m₀ : G) ^ d) ≤ G₁ := Subgroup.zpowers_le.mpr hz_mem
    have hdvd := Subgroup.card_dvd_of_le hle_sub
    rw [Nat.card_zpowers, hz_ord] at hdvd
    exact Nat.le_of_dvd Nat.card_pos hdvd
  have hle_q : Nat.card G₁ ≤ q := by
    let ιM : G₁ → {y : M // y ^ q = 1} := fun x =>
      ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
    have hιM_inj : Function.Injective ιM := fun x₁ x₂ h =>
      Subtype.ext (congrArg (fun z : {y : M // y ^ q = 1} => (z.1 : G)) h)
    rw [Nat.card_eq_fintype_card]
    have h1 := Fintype.card_le_of_injective ιM hιM_inj
    have h2 : Fintype.card {y : M // y ^ q = 1} ≤ q := by
      have h := IsCyclic.card_pow_eq_one_le (α := M) hq_prime.pos
      simpa [Fintype.card_subtype] using h
    exact h1.trans h2
  exact ⟨G₁, q, hG₁_norm, hq_prime, le_antisymm hle_q hge_q⟩

private theorem card_mulAut_prime_card_le {M : Type*} [Group M] [Fintype M]
    {q : ℕ} (hq : q.Prime) (hcard : Nat.card M = q) :
    Nat.card (MulAut M) ≤ q - 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hcyc : IsCyclic M := isCyclic_of_prime_card hcard
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have hg₀_ne1 : g₀ ≠ 1 := by
    intro h1
    have hcard1 : Nat.card M ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_le_one_iff.mpr fun x y => ?_
      obtain ⟨ix, rfl⟩ := hg₀ x
      obtain ⟨iy, rfl⟩ := hg₀ y
      dsimp only
      rw [h1, one_zpow, one_zpow]
    have := hq.two_le
    omega
  let evalGen : MulAut M → {x : M // x ≠ 1} := fun f =>
    ⟨f g₀, fun h => hg₀_ne1 (f.injective (h.trans (map_one f).symm))⟩
  have heval_inj : Function.Injective evalGen := by
    intro f₁ f₂ h
    have hfg : f₁ g₀ = f₂ g₀ := congrArg Subtype.val h
    ext x
    obtain ⟨k, rfl⟩ := hg₀ x
    rw [map_zpow, map_zpow, hfg]
  have : Finite (MulAut M) :=
    Finite.of_injective (fun f : MulAut M => (f : M → M)) DFunLike.coe_injective
  let : Fintype (MulAut M) := Fintype.ofFinite (MulAut M)
  rw [Nat.card_eq_fintype_card]
  have hle := Fintype.card_le_of_injective evalGen heval_inj
  have hcompl : Fintype.card {x : M // x ≠ 1} = q - 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M))
      (fun x : M => x ≠ 1)
    have h2 : (Finset.univ.filter (fun x : M => ¬ x ≠ 1)).card = 1 := by
      have heq : Finset.univ.filter (fun x : M => ¬ x ≠ 1) = ({1} : Finset M) := by
        ext x; simp
      rw [heq, Finset.card_singleton]
    rw [Fintype.card_subtype]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, h2] at h1
    omega
  rwa [hcompl] at hle

/-- **Zappa's largest-prime normal Sylow theorem:** in a finite supersolvable group `G`,
for every prime `p` that is at least every prime divisor of `|G|`, every Sylow `p`-subgroup
of `G` is normal in `G`. -/
theorem normal_sylow_of_max_prime_of_isSupersolvable.{u} {G : Type u} [Group G] [Fintype G]
    (hG : IsSupersolvable G) {p : ℕ} [hp : Fact p.Prime]
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p)
    (P : Sylow p G) : (P : Subgroup G).Normal := by
  classical
  suffices hmain : ∀ (n : ℕ) (G : Type u) [Group G] [Fintype G],
      Fintype.card G = n → IsSupersolvable G →
      (∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p) →
      ∀ P : Sylow p G, (P : Subgroup G).Normal from
    hmain (Fintype.card G) G rfl hG hmax P
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcardG hGsup hmaxG P
    by_cases hle1 : Fintype.card G ≤ 1
    · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hle1
      exact ⟨fun x hx g => by rw [hsub.elim (g * x * g⁻¹) x]; exact hx⟩
    · have hgt1 : 1 < Fintype.card G := by omega
      obtain ⟨G₁, q, hG₁_norm, hq_prime, hG₁_card⟩ :=
        exists_normal_prime_card_of_isSupersolvable hGsup hgt1
      have hq_dvd_G : q ∣ Fintype.card G := by
        rw [← hG₁_card, ← Nat.card_eq_fintype_card (α := G)]
        exact Subgroup.card_subgroup_dvd_card G₁
      have hq_le_p : q ≤ p := hmaxG q hq_prime hq_dvd_G
      let π := QuotientGroup.mk' G₁
      have hQ_mul : Fintype.card (G ⧸ G₁) * q = Fintype.card G := by
        have h1 := Subgroup.card_mul_index G₁
        rw [hG₁_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, mul_comm] at h1
        exact h1
      have hQ_lt : Fintype.card (G ⧸ G₁) < n := by
        rw [← hcardG]
        have hQ_pos : 0 < Fintype.card (G ⧸ G₁) := Fintype.card_pos
        have := hq_prime.one_lt
        nlinarith
      have hmaxQ : ∀ r : ℕ, r.Prime → r ∣ Fintype.card (G ⧸ G₁) → r ≤ p := fun r hr hrd =>
        hmaxG r hr (dvd_trans hrd ⟨q, hQ_mul.symm⟩)
      let Sbar : Sylow p (G ⧸ G₁) := Classical.arbitrary (Sylow p (G ⧸ G₁))
      have hSbar_norm : (Sbar : Subgroup (G ⧸ G₁)).Normal :=
        ih (Fintype.card (G ⧸ G₁)) hQ_lt (G ⧸ G₁) rfl (hGsup.quotient G₁) hmaxQ Sbar
      let K : Subgroup G := (Sbar : Subgroup (G ⧸ G₁)).comap π
      have hK_norm : K.Normal := inferInstance
      have hP_le_K : (P : Subgroup G) ≤ K := by
        let Pbar : Subgroup (G ⧸ G₁) := (P : Subgroup G).map π
        have hPbar_p : IsPGroup p Pbar := P.2.map π
        obtain ⟨S', hleS'⟩ := hPbar_p.exists_le_sylow
        obtain ⟨zbar, hzbar⟩ := MulAction.exists_smul_eq (G ⧸ G₁) Sbar S'
        have hS'_eq : (S' : Subgroup (G ⧸ G₁)) = (Sbar : Subgroup (G ⧸ G₁)) := by
          ext y
          rw [← hzbar]
          change y ∈ (Sbar : Subgroup (G ⧸ G₁)).map (MulAut.conj zbar).toMonoidHom ↔ _
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact hSbar_norm.conj_mem w hw zbar
          · intro hy
            refine ⟨zbar⁻¹ * y * zbar, ?_,
              by change zbar * (zbar⁻¹ * y * zbar) * zbar⁻¹ = y; group⟩
            have h1 := hSbar_norm.conj_mem y hy zbar⁻¹
            rwa [inv_inv] at h1
        intro x hx
        change π x ∈ (Sbar : Subgroup (G ⧸ G₁))
        rw [← hS'_eq]
        exact hleS' ⟨x, hx, rfl⟩
      have hG₁_le_K : G₁ ≤ K := fun x hx => by
        change QuotientGroup.mk' G₁ x ∈ (Sbar : Subgroup (G ⧸ G₁))
        have h1 : QuotientGroup.mk' G₁ x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
        rw [h1]
        exact (Sbar : Subgroup (G ⧸ G₁)).one_mem
      obtain ⟨b, hb⟩ := Sbar.2.exists_card_eq
      have hK_card : Nat.card K = q * p ^ b := by
        let πK : K →* (Sbar : Subgroup (G ⧸ G₁)) :=
          { toFun := fun k => ⟨π k.1, k.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
        have hπK_surj : Function.Surjective πK := by
          rintro ⟨y, hy⟩
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective G₁ y
          exact ⟨⟨g, hy⟩, rfl⟩
        have hker_eq : πK.ker = G₁.subgroupOf K := by
          ext k
          change (⟨π k.1, k.2⟩ : (Sbar : Subgroup (G ⧸ G₁))) = 1 ↔ k.1 ∈ G₁
          rw [Subtype.ext_iff]
          exact QuotientGroup.eq_one_iff k.1
        have hlag := Subgroup.card_mul_index πK.ker
        have hidx : πK.ker.index = p ^ b := by
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πK hπK_surj).toEquiv, hb]
        have hker_card : Nat.card πK.ker = q := by
          rw [hker_eq]
          let eG₁ : G₁ ≃* G₁.subgroupOf K :=
            { toFun := fun x => ⟨⟨x.1, hG₁_le_K x.2⟩, x.2⟩
              invFun := fun x => ⟨x.1.1, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }
          rw [← Nat.card_congr eG₁.toEquiv, hG₁_card]
        rw [← hlag, hker_card, hidx]
      by_cases hqp : q = p
      · subst hqp
        have hK_p : IsPGroup q K := IsPGroup.of_card (n := b + 1) (by rw [hK_card, pow_succ'])
        obtain ⟨S_K, hK_le_S⟩ := hK_p.exists_le_sylow
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P S_K
        have hg_sub : (P : Subgroup G).map (MulAut.conj g).toMonoidHom = (S_K : Subgroup G) := by
          ext x; rw [← hg]; rfl
        have hcard_eq : Nat.card (S_K : Subgroup G) = Nat.card (P : Subgroup G) :=
          (Nat.card_congr ((Subgroup.equivMapOfInjective (P : Subgroup G)
            (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).trans
            (MulEquiv.subgroupCongr hg_sub)).toEquiv).symm
        have hK_le_card : Nat.card K ≤ Nat.card (P : Subgroup G) := by
          rw [← hcard_eq]
          exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hK_le_S)
        have hPK_eq : (P : Subgroup G) = K := Subgroup.eq_of_le_of_card_ge hP_le_K hK_le_card
        rwa [hPK_eq]
      · have hq_lt_p : q < p := lt_of_le_of_ne hq_le_p hqp
        have hcop_pq : Nat.Coprime p q := hp.out.coprime_iff_not_dvd.mpr fun hd =>
          not_lt_of_ge (Nat.le_of_dvd hq_prime.pos hd) hq_lt_p
        obtain ⟨a, ha⟩ := P.2.exists_card_eq
        have hdvd_ab : p ^ a ∣ q * p ^ b := by
          rw [← ha, ← hK_card]
          exact Subgroup.card_dvd_of_le hP_le_K
        have hdvd_pab : p ^ a ∣ p ^ b := (hcop_pq.pow_left a).dvd_of_dvd_mul_left hdvd_ab
        obtain ⟨P_K0, _⟩ := Sylow.exists_subgroup_card_pow_prime p
          (show p ^ b ∣ Nat.card K by rw [hK_card]; exact dvd_mul_left _ _)
        have hP_K0_G : IsPGroup p (P_K0.map K.subtype) :=
          (IsPGroup.of_card ‹Nat.card P_K0 = p ^ b›).map K.subtype
        obtain ⟨P₂, hle₂⟩ := hP_K0_G.exists_le_sylow
        obtain ⟨g₂, hg₂⟩ := MulAction.exists_smul_eq G P P₂
        have hg₂_sub : (P : Subgroup G).map (MulAut.conj g₂).toMonoidHom = (P₂ : Subgroup G) := by
          ext x; rw [← hg₂]; rfl
        have hP₂_card : Nat.card (P₂ : Subgroup G) = p ^ a := by
          rw [← ha]
          exact (Nat.card_congr ((Subgroup.equivMapOfInjective (P : Subgroup G)
            (MulAut.conj g₂).toMonoidHom (MulAut.conj g₂).injective).trans
            (MulEquiv.subgroupCongr hg₂_sub)).toEquiv).symm
        have hdvd_pba : p ^ b ∣ p ^ a := by
          have h1 : Nat.card (P_K0.map K.subtype) = p ^ b := by
            rw [← ‹Nat.card P_K0 = p ^ b›]
            exact (Nat.card_congr (Subgroup.equivMapOfInjective P_K0 K.subtype
              Subtype.val_injective).toEquiv).symm
          rw [← h1, ← hP₂_card]
          exact Subgroup.card_dvd_of_le hle₂
        have hP_card : Nat.card (P : Subgroup G) = p ^ b := by
          rw [ha, Nat.dvd_antisymm hdvd_pab hdvd_pba]
        let G₁K := G₁.subgroupOf K
        let PK := (P : Subgroup G).subgroupOf K
        have eG₁K : G₁ ≃* G₁K :=
          { toFun := fun x => ⟨⟨x.1, hG₁_le_K x.2⟩, x.2⟩
            invFun := fun x => ⟨x.1.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        have ePK : (P : Subgroup G) ≃* PK :=
          { toFun := fun x => ⟨⟨x.1, hP_le_K x.2⟩, x.2⟩
            invFun := fun x => ⟨x.1.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        have hG₁K_card : Nat.card G₁K = q := by rw [← Nat.card_congr eG₁K.toEquiv, hG₁_card]
        have hPK_card : Nat.card PK = p ^ b := by rw [← Nat.card_congr ePK.toEquiv, hP_card]
        let conjHom : K →* MulAut G₁K :=
          { toFun := fun k =>
              { toFun := fun z => ⟨k * z.1 * k⁻¹, hG₁_norm.conj_mem z.1.1 z.2 k.1⟩
                invFun := fun z => ⟨k⁻¹ * z.1 * k, by
                  change (k.1)⁻¹ * z.1.1 * k.1 ∈ G₁
                  have h1 := hG₁_norm.conj_mem z.1.1 z.2 (k.1)⁻¹
                  rwa [inv_inv] at h1⟩
                left_inv := fun z => Subtype.ext (Subtype.ext (by
                  change k.1⁻¹ * (k.1 * z.1.1 * k.1⁻¹) * k.1 = z.1.1; group))
                right_inv := fun z => Subtype.ext (Subtype.ext (by
                  change k.1 * (k.1⁻¹ * z.1.1 * k.1) * k.1⁻¹ = z.1.1; group))
                map_mul' := fun z₁ z₂ => Subtype.ext (Subtype.ext (by
                  change k.1 * (z₁.1.1 * z₂.1.1) * k.1⁻¹ =
                    (k.1 * z₁.1.1 * k.1⁻¹) * (k.1 * z₂.1.1 * k.1⁻¹); group)) }
            map_one' := by ext z; change (1 : G) * z.1.1 * (1 : G)⁻¹ = z.1.1; group
            map_mul' := fun k₁ k₂ => by
              ext z
              change (k₁.1 * k₂.1) * z.1.1 * (k₁.1 * k₂.1)⁻¹ =
                k₁.1 * (k₂.1 * z.1.1 * k₂.1⁻¹) * k₁.1⁻¹
              group }
        have hG₁K_le_ker : G₁K ≤ conjHom.ker := by
          have : Fact q.Prime := ⟨hq_prime⟩
          have hG₁K_cyc : IsCyclic G₁K := isCyclic_of_prime_card hG₁K_card
          obtain ⟨z₀, hz₀⟩ := hG₁K_cyc.exists_generator
          intro k hk
          rw [MonoidHom.mem_ker]
          ext z
          obtain ⟨ik, hzk⟩ := hz₀ ⟨k, hk⟩
          obtain ⟨iz, hzz⟩ := hz₀ z
          have hcomm_z : (⟨k, hk⟩ : G₁K) * z = z * ⟨k, hk⟩ := by
            rw [← hzk, ← hzz, ← zpow_add, ← zpow_add, add_comm]
          have hval := congrArg (fun w : G₁K => (w.1 : G)) hcomm_z
          change (k : G) * (z.1 : G) = (z.1 : G) * (k : G) at hval
          change (k : G) * (z.1 : G) * (k : G)⁻¹ = (z.1 : G)
          rw [hval]; group
        have hker_idx_le : conjHom.ker.index ≤ q - 1 := by
          have h1 : conjHom.ker.index = Nat.card conjHom.range := by
            rw [Subgroup.index_eq_card]
            exact Nat.card_congr (QuotientGroup.quotientKerEquivRange conjHom).toEquiv
          have h2 : Nat.card conjHom.range ≤ Nat.card (MulAut G₁K) := by
            have : Finite (MulAut G₁K) :=
              Finite.of_injective (fun f : MulAut G₁K => (f : G₁K → G₁K)) DFunLike.coe_injective
            exact Nat.card_le_card_of_injective conjHom.range.subtype Subtype.val_injective
          exact (h1 ▸ h2).trans (card_mulAut_prime_card_le hq_prime hG₁K_card)
        have hker_idx_dvd : conjHom.ker.index ∣ p ^ b := by
          have hlag1 := Subgroup.card_mul_index conjHom.ker
          have hlag2 := Subgroup.card_dvd_of_le hG₁K_le_ker
          rw [hG₁K_card] at hlag2
          obtain ⟨m_c, hm_c⟩ := hlag2
          rw [hm_c, hK_card, mul_assoc] at hlag1
          have hmul_eq : m_c * conjHom.ker.index = p ^ b :=
            Nat.eq_of_mul_eq_mul_left hq_prime.pos hlag1
          exact ⟨m_c, by rw [← hmul_eq, mul_comm]⟩
        have hker_idx_eq1 : conjHom.ker.index = 1 := by
          by_contra hne1
          have hpos : 0 < conjHom.ker.index := by
            have hlag := Subgroup.card_mul_index conjHom.ker
            have hKpos : 0 < Nat.card K := Nat.card_pos
            rw [← hlag] at hKpos
            exact Nat.pos_of_mul_pos_left hKpos
          set r := conjHom.ker.index.minFac
          have hr_prime : r.Prime := Nat.minFac_prime hne1
          have hr_dvd_idx : r ∣ conjHom.ker.index := Nat.minFac_dvd _
          have hr_dvd_p : r ∣ p :=
            hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd_idx hker_idx_dvd)
          have hr_eq_p : r = p :=
            (Nat.dvd_prime hp.out).mp hr_dvd_p |>.resolve_left hr_prime.ne_one
          have hp_le_idx : p ≤ conjHom.ker.index :=
            hr_eq_p ▸ Nat.le_of_dvd hpos hr_dvd_idx
          omega
        have hker_top : conjHom.ker = ⊤ := Subgroup.index_eq_one.mp hker_idx_eq1
        have hcomm_G₁K : ∀ z ∈ G₁, ∀ k ∈ K, z * k = k * z := by
          intro z hz k hk
          have hk_ker : (⟨k, hk⟩ : K) ∈ conjHom.ker := hker_top ▸ Subgroup.mem_top _
          rw [MonoidHom.mem_ker] at hk_ker
          have hz_eq := congrArg (fun f : MulAut G₁K =>
            ((f ⟨⟨z, hG₁_le_K hz⟩, hz⟩).1 : G)) hk_ker
          change k * z * k⁻¹ = z at hz_eq
          exact (calc k * z = (k * z * k⁻¹) * k := by group
            _ = z * k := by rw [hz_eq]).symm
        have hG₁_fcard : Fintype.card G₁ = q := by
          rw [← Nat.card_eq_fintype_card, hG₁_card]
        have hG₁_pow : ∀ z ∈ G₁, z ^ q = 1 := fun z hz => by
          have h1 : (⟨z, hz⟩ : G₁) ^ q = 1 :=
            hG₁_fcard ▸ (pow_card_eq_one (x := (⟨z, hz⟩ : G₁)))
          exact congrArg Subtype.val h1
        have hinf_KP : G₁K ⊓ PK = ⊥ := by
          refine le_antisymm ?_ bot_le
          intro x ⟨hx1, hx2⟩
          rw [Subgroup.mem_bot]
          have hpow1 : (x : G) ^ q = 1 := hG₁_pow (x : G) hx1
          have hpow2 : (x : G) ^ (p ^ b) = 1 := by
            have hcardP' : Fintype.card (P : Subgroup G) = p ^ b := by
              rw [← Nat.card_eq_fintype_card, hP_card]
            have h1 : (⟨(x : G), hx2⟩ : (P : Subgroup G)) ^ (p ^ b) = 1 :=
              hcardP' ▸ (pow_card_eq_one (x := (⟨(x : G), hx2⟩ : (P : Subgroup G))))
            exact congrArg Subtype.val h1
          have hcop_qp : Nat.Coprime q (p ^ b) := hcop_pq.symm.pow_right b
          have hd1 : orderOf (x : G) ∣ q := orderOf_dvd_of_pow_eq_one hpow1
          have hd2 : orderOf (x : G) ∣ p ^ b := orderOf_dvd_of_pow_eq_one hpow2
          have h1 : (x : G) = 1 := orderOf_eq_one_iff.mp
            (Nat.eq_one_of_dvd_one (hcop_qp.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
          exact Subtype.ext h1
        let mulKP : G₁K × PK → K := fun zw => zw.1.1 * zw.2.1
        have hmulKP_bij : Function.Bijective mulKP := by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨?_, ?_⟩
          · rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ h
            change z₁.1 * w₁.1 = z₂.1 * w₂.1 at h
            have heq : z₂.1⁻¹ * z₁.1 = w₂.1 * w₁.1⁻¹ := by
              calc z₂.1⁻¹ * z₁.1 = z₂.1⁻¹ * (z₁.1 * w₁.1) * w₁.1⁻¹ := by group
                _ = z₂.1⁻¹ * (z₂.1 * w₂.1) * w₁.1⁻¹ := by rw [h]
                _ = w₂.1 * w₁.1⁻¹ := by group
            have hmem : z₂.1⁻¹ * z₁.1 ∈ G₁K ⊓ PK :=
              ⟨G₁K.mul_mem (G₁K.inv_mem z₂.2) z₁.2,
               heq.symm ▸ PK.mul_mem w₂.2 (PK.inv_mem w₁.2)⟩
            rw [hinf_KP, Subgroup.mem_bot] at hmem
            have hz : z₁ = z₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm
            have hw : w₁ = w₂ := by
              rw [hmem] at heq
              exact Subtype.ext (mul_inv_eq_one.mp heq.symm).symm
            exact Prod.ext hz hw
          · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              ← Nat.card_eq_fintype_card (α := K), hG₁K_card, hPK_card, hK_card]
        refine ⟨fun x hxP g => ?_⟩
        have hyK : g * x * g⁻¹ ∈ K := hK_norm.conj_mem x (hP_le_K hxP) g
        obtain ⟨⟨z, w⟩, hzw⟩ := hmulKP_bij.2 ⟨g * x * g⁻¹, hyK⟩
        have hy_eq : g * x * g⁻¹ = (z.1 : G) * (w.1 : G) :=
          (congrArg Subtype.val hzw).symm
        have hcardP' : Fintype.card (P : Subgroup G) = p ^ b := by
          rw [← Nat.card_eq_fintype_card, hP_card]
        have hx_pow : x ^ (p ^ b) = 1 := by
          have h1 : (⟨x, hxP⟩ : (P : Subgroup G)) ^ (p ^ b) = 1 :=
            hcardP' ▸ (pow_card_eq_one (x := (⟨x, hxP⟩ : (P : Subgroup G))))
          exact congrArg Subtype.val h1
        have hw_pow : (w.1 : G) ^ (p ^ b) = 1 := by
          have h1 : (⟨(w.1 : G), w.2⟩ : (P : Subgroup G)) ^ (p ^ b) = 1 :=
            hcardP' ▸ (pow_card_eq_one (x := (⟨(w.1 : G), w.2⟩ : (P : Subgroup G))))
          exact congrArg Subtype.val h1
        have hy_pow : (g * x * g⁻¹) ^ (p ^ b) = 1 := by
          have hcp : ∀ k : ℕ, (g * x * g⁻¹) ^ k = g * x ^ k * g⁻¹ := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              calc (g * x * g⁻¹) ^ (k + 1) = (g * x * g⁻¹) ^ k * (g * x * g⁻¹) := pow_succ _ _
                _ = (g * x ^ k * g⁻¹) * (g * x * g⁻¹) := by rw [ih]
                _ = g * x ^ (k + 1) * g⁻¹ := by rw [pow_succ]; group
          rw [hcp, hx_pow, mul_one, mul_inv_cancel]
        have hc_zw : Commute (z.1 : G) (w.1 : G) :=
          hcomm_G₁K (z.1 : G) z.2 (w.1 : G) w.1.2
        have hz_pow1 : (z.1 : G) ^ (p ^ b) = 1 := by
          rw [hy_eq, hc_zw.mul_pow, hw_pow, mul_one] at hy_pow
          exact hy_pow
        have hz_pow2 : (z.1 : G) ^ q = 1 := hG₁_pow (z.1 : G) z.2
        have hcop_qp : Nat.Coprime q (p ^ b) := hcop_pq.symm.pow_right b
        have hz1 : (z.1 : G) = 1 := orderOf_eq_one_iff.mp
          (Nat.eq_one_of_dvd_one (hcop_qp.gcd_eq_one ▸
            Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_pow2)
              (orderOf_dvd_of_pow_eq_one hz_pow1)))
        rw [hy_eq, hz1, one_mul]
        exact w.2

private theorem isCyclic_of_comm_pgroup_card_pow_p_le.{u} {p : ℕ} (hp : p.Prime)
    {P : Type u} [Group P] [Fintype P] [hcomm : IsMulCommutative P] (hP : IsPGroup p P)
    (htor : Nat.card {x : P // x ^ p = 1} ≤ p) : IsCyclic P := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  suffices hmain : ∀ (n : ℕ) (P : Type u) [Group P] [Fintype P] [IsMulCommutative P],
      Fintype.card P = n → IsPGroup p P →
      Nat.card {x : P // x ^ p = 1} ≤ p → IsCyclic P from
    hmain (Fintype.card P) P rfl hP htor
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ hcommP hcardP hPp htorP
    by_cases hle_p : Fintype.card P ≤ p
    · obtain ⟨a, ha⟩ := hPp.exists_card_eq
      rw [Nat.card_eq_fintype_card] at ha
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · rw [pow_zero] at ha
        have hsub : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp ha.le
        exact ⟨⟨1, fun x => ⟨0, hsub.elim _ _⟩⟩⟩
      · have ha1 : a = 1 := by
          by_contra hne1
          have ha2 : 2 ≤ a := by omega
          have hge : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
          have hgt : p < p ^ 2 := by nlinarith [hp.two_le]
          omega
        rw [ha1, pow_one, ← Nat.card_eq_fintype_card] at ha
        exact isCyclic_of_prime_card ha
    · have hgt_p : p < Fintype.card P := by omega
      let φ : P →* P :=
        { toFun := fun x => x ^ p
          map_one' := one_pow p
          map_mul' := fun x y => Commute.mul_pow (hcommP.is_comm.comm x y) p }
      have hker_card : Fintype.card φ.ker ≤ p := by
        let eKer : φ.ker ≃ {x : P // x ^ p = 1} :=
          ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
        rw [← Nat.card_eq_fintype_card, Nat.card_congr eKer]
        exact htorP
      have hker_gt1 : 1 < Fintype.card φ.ker := by
        have hgt1 : 1 < Fintype.card P := lt_trans hp.one_lt hgt_p
        have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hgt1
        obtain ⟨u, hu1⟩ := exists_ne (1 : P)
        obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp hPp u
        have hc1 : 1 ≤ c := by
          by_contra h0
          have hc0 : c = 0 := by omega
          rw [hc0, pow_zero] at hc
          exact hu1 (orderOf_eq_one_iff.mp hc)
        set w := u ^ (p ^ (c - 1))
        have hw_ord : orderOf w = p := by
          have hpos : 0 < p ^ (c - 1) := pow_pos hp.pos (c - 1)
          have hmul : p ^ (c - 1) * p = p ^ c := by rw [← pow_succ, Nat.sub_add_cancel hc1]
          rw [orderOf_pow' u hpos.ne', hc,
            Nat.gcd_eq_right ⟨p, by rw [← hmul, mul_comm]⟩]
          exact Nat.div_eq_of_eq_mul_right hpos hmul.symm
        have hw_ne1 : w ≠ 1 := fun h => by
          rw [h, orderOf_one] at hw_ord; exact hp.ne_one hw_ord.symm
        have hw_mem : w ∈ φ.ker := by
          change w ^ p = 1
          rw [← hw_ord, pow_orderOf_eq_one]
        have : Nontrivial φ.ker := ⟨⟨⟨w, hw_mem⟩, 1, fun h => hw_ne1 (congrArg Subtype.val h)⟩⟩
        exact Fintype.one_lt_card
      have hmul_kr : Fintype.card φ.ker * Fintype.card φ.range = Fintype.card P := by
        have h1 := Subgroup.card_mul_index φ.ker
        have h2 : φ.ker.index = Fintype.card φ.range := by
          rw [Subgroup.index_eq_card, ← Nat.card_eq_fintype_card (α := φ.range)]
          exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
        rw [h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
        exact h1
      have hrange_lt : Fintype.card φ.range < n := by
        rw [← hcardP]
        have hr_pos : 0 < Fintype.card φ.range := Fintype.card_pos
        nlinarith
      have hcommR : IsMulCommutative φ.range :=
        ⟨⟨fun a b => Subtype.ext (hcommP.is_comm.comm a.1 b.1)⟩⟩
      have htorR : Nat.card {y : φ.range // y ^ p = 1} ≤ p := by
        let ιR : {y : φ.range // y ^ p = 1} → {x : P // x ^ p = 1} := fun y =>
          ⟨y.1.1, congrArg Subtype.val y.2⟩
        have hιR_inj : Function.Injective ιR := fun y₁ y₂ h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : {x : P // x ^ p = 1} => z.1) h))
        exact (Nat.card_le_card_of_injective ιR hιR_inj).trans htorP
      have hcycR : IsCyclic φ.range :=
        @ih (Fintype.card φ.range) hrange_lt φ.range _ _ hcommR rfl (hPp.to_subgroup φ.range) htorR
      obtain ⟨y₀, hy₀⟩ := hcycR.exists_generator
      obtain ⟨g, hg_eq⟩ := y₀.2
      have hy₀_ne1 : y₀ ≠ 1 := by
        intro hy1
        have hker_eq_top : φ.ker = ⊤ := by
          ext x
          simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
          obtain ⟨k, hk⟩ := hy₀ ⟨φ x, ⟨x, rfl⟩⟩
          dsimp only at hk
          rw [hy1, one_zpow] at hk
          exact (congrArg Subtype.val hk).symm
        have hcard_eq : Nat.card φ.ker = Nat.card P := by
          rw [hker_eq_top]
          exact Nat.card_congr (Subgroup.topEquiv (G := P)).toEquiv
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
        omega
      have hgp_ne1 : g ^ p ≠ 1 := by
        intro h1
        apply hy₀_ne1
        apply Subtype.ext
        change y₀.1 = 1
        rw [← hg_eq]
        exact h1
      obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp hPp g
      have hc2 : 2 ≤ c := by
        by_contra hlt2
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
        · rw [pow_zero] at hc
          exact hgp_ne1 (by rw [orderOf_eq_one_iff.mp hc, one_pow])
        · rw [pow_one] at hc
          exact hgp_ne1 (hc ▸ pow_orderOf_eq_one g)
      set z := g ^ (p ^ (c - 1))
      have hz_ord : orderOf z = p := by
        have hpos : 0 < p ^ (c - 1) := pow_pos hp.pos (c - 1)
        have hmul : p ^ (c - 1) * p = p ^ c := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [orderOf_pow' g hpos.ne', hc,
          Nat.gcd_eq_right ⟨p, by rw [← hmul, mul_comm]⟩]
        exact Nat.div_eq_of_eq_mul_right hpos hmul.symm
      have hz_le_ker : Subgroup.zpowers z ≤ φ.ker := by
        rw [Subgroup.zpowers_le]
        change z ^ p = 1
        rw [← hz_ord, pow_orderOf_eq_one]
      have hz_card : Nat.card (Subgroup.zpowers z) = p := by
        rw [Nat.card_zpowers, hz_ord]
      have hker_le_card : Nat.card φ.ker ≤ Nat.card (Subgroup.zpowers z) := by
        rw [hz_card, Nat.card_eq_fintype_card]
        exact hker_card
      have hz_eq_ker : Subgroup.zpowers z = φ.ker :=
        Subgroup.eq_of_le_of_card_ge hz_le_ker hker_le_card
      have hker_le_g : φ.ker ≤ Subgroup.zpowers g := by
        rw [← hz_eq_ker, Subgroup.zpowers_le]
        exact Subgroup.npow_mem_zpowers g (p ^ (c - 1))
      refine ⟨⟨g, fun x => ?_⟩⟩
      obtain ⟨k, hk⟩ := hy₀ ⟨φ x, ⟨x, rfl⟩⟩
      have hk_val : (g ^ p) ^ k = x ^ p := by
        have h1 := congrArg Subtype.val hk
        change y₀.1 ^ k = x ^ p at h1
        rwa [← hg_eq] at h1
      have hφ_gk : φ (g ^ k) = φ x := by
        change (g ^ k) ^ p = x ^ p
        have hgk : (g ^ k) ^ p = (g ^ p) ^ k := by
          rw [← zpow_natCast (g ^ k) p, ← zpow_mul, mul_comm k (p : ℤ), zpow_mul,
            zpow_natCast]
        rw [hgk, hk_val]
      have hmem_ker : x * (g ^ k)⁻¹ ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hφ_gk, mul_inv_cancel]
      have hmem_z : x * (g ^ k)⁻¹ ∈ Subgroup.zpowers g := hker_le_g hmem_ker
      have hx_eq : x = (x * (g ^ k)⁻¹) * g ^ k := by group
      rw [hx_eq]
      exact (Subgroup.zpowers g).mul_mem hmem_z (Subgroup.zpow_mem_zpowers g k)

private theorem mulEquivElemAbTwoOfCardPrimeSq {E : Type*} [Group E] [Fintype E]
    [hcomm : IsMulCommutative E] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card E = p ^ 2) (hexp : ∀ x : E, x ^ p = 1) :
    Nonempty (E ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hgt1 : 1 < Fintype.card E := by
    rw [hcard]; nlinarith [hp.two_le]
  have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨a, ha1⟩ := exists_ne (1 : E)
  have ha_ord : orderOf a = p := by
    have hd := orderOf_dvd_of_pow_eq_one (hexp a)
    exact (Nat.dvd_prime hp).mp hd |>.resolve_left fun h1 => ha1 (orderOf_eq_one_iff.mp h1)
  have hex_b : ∃ b : E, b ∉ Subgroup.zpowers a := by
    by_contra hall
    push Not at hall
    let ι : E → Subgroup.zpowers a := fun x => ⟨x, hall x⟩
    have hι_inj : Function.Injective ι := fun _ _ h => congrArg Subtype.val h
    have hle := Fintype.card_le_of_injective ι hι_inj
    rw [← Nat.card_eq_fintype_card (α := Subgroup.zpowers a), Nat.card_zpowers,
      ha_ord, hcard] at hle
    have : p < p ^ 2 := by nlinarith [hp.two_le]
    omega
  obtain ⟨b, hb_not⟩ := hex_b
  let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* E :=
    { toFun := fun xy =>
        a ^ (Multiplicative.toAdd xy.1).val * b ^ (Multiplicative.toAdd xy.2).val
      map_one' := by simp [ZMod.val_zero]
      map_mul' := fun xy₁ xy₂ => by
        change a ^ (Multiplicative.toAdd xy₁.1 + Multiplicative.toAdd xy₂.1).val *
            b ^ (Multiplicative.toAdd xy₁.2 + Multiplicative.toAdd xy₂.2).val = _
        rw [ZMod.val_add, ZMod.val_add, pow_add_mod_eq_mul (hexp a),
          pow_add_mod_eq_mul (hexp b)]
        have hmid : a ^ (Multiplicative.toAdd xy₂.1).val * b ^ (Multiplicative.toAdd xy₁.2).val =
            b ^ (Multiplicative.toAdd xy₁.2).val * a ^ (Multiplicative.toAdd xy₂.1).val :=
          hcomm.is_comm.comm _ _
        calc a ^ (Multiplicative.toAdd xy₁.1).val * a ^ (Multiplicative.toAdd xy₂.1).val *
                (b ^ (Multiplicative.toAdd xy₁.2).val * b ^ (Multiplicative.toAdd xy₂.2).val)
            = a ^ (Multiplicative.toAdd xy₁.1).val *
                (a ^ (Multiplicative.toAdd xy₂.1).val * b ^ (Multiplicative.toAdd xy₁.2).val) *
                b ^ (Multiplicative.toAdd xy₂.2).val := by group
          _ = a ^ (Multiplicative.toAdd xy₁.1).val *
                (b ^ (Multiplicative.toAdd xy₁.2).val * a ^ (Multiplicative.toAdd xy₂.1).val) *
                b ^ (Multiplicative.toAdd xy₂.2).val := by rw [hmid]
          _ = (a ^ (Multiplicative.toAdd xy₁.1).val * b ^ (Multiplicative.toAdd xy₁.2).val) *
                (a ^ (Multiplicative.toAdd xy₂.1).val * b ^ (Multiplicative.toAdd xy₂.2).val) := by
              group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one']
    rintro ⟨x, y⟩
    constructor
    · intro hxy
      set i := (Multiplicative.toAdd x).val
      set j := (Multiplicative.toAdd y).val
      change a ^ i * b ^ j = 1 at hxy
      by_cases hj0 : j = 0
      · rw [hj0, pow_zero, mul_one] at hxy
        have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt
          (ha_ord ▸ orderOf_dvd_of_pow_eq_one hxy) (Multiplicative.toAdd x).val_lt
        exact Prod.ext
          (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hi0))
          (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hj0))
      · exfalso
        have hbj : b ^ j ∈ Subgroup.zpowers a := by
          rw [eq_inv_of_mul_eq_one_right hxy]
          exact (Subgroup.zpowers a).inv_mem (Subgroup.npow_mem_zpowers a i)
        exact hb_not (mem_of_pow_mem_of_pow_prime_eq_one hp (hexp b)
          (Nat.pos_of_ne_zero hj0) (Multiplicative.toAdd y).val_lt hbj)
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) =
      Fintype.card E := by
    simp [ZMod.card, hcard, sq]
  exact ⟨(MulEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩)).symm⟩

private theorem exists_step_pow_one_two {p r : ℕ} (hp : p.Prime) {f : ℕ → ℕ}
    (hf0 : f 0 = 1) (hfr : p ^ 2 ≤ f r)
    (hstep : ∀ i < r, f (i + 1) = f i ∨ f (i + 1) = f i * p) :
    ∃ i₁ i₂ : ℕ, i₁ ≤ i₂ ∧ i₂ ≤ r ∧ f i₁ = p ∧ f i₂ = p ^ 2 := by
  have hpow : ∀ k ≤ r, ∃ c : ℕ, f k = p ^ c := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, by rw [hf0, pow_zero]⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hk)
      rcases hstep k (Nat.lt_of_succ_le hk) with h1 | h2
      · exact ⟨c, by rw [h1, hc]⟩
      · exact ⟨c + 1, by rw [h2, hc, pow_succ]⟩
  have hhit : ∀ (t : ℕ) (k : ℕ), k ≤ r → p ^ t ≤ f k → ∃ j ≤ k, f j = p ^ t := by
    intro t k
    induction k with
    | zero =>
      intro _ hle
      rw [hf0] at hle
      have ht0 : t = 0 := by
        by_contra hne
        have hge : p ^ 1 ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
        rw [pow_one] at hge
        have := hp.two_le
        omega
      exact ⟨0, le_refl 0, by rw [hf0, ht0, pow_zero]⟩
    | succ k ih =>
      intro hk hle
      by_cases hlek : p ^ t ≤ f k
      · obtain ⟨j, hjk, hfj⟩ := ih (Nat.le_of_succ_le hk) hlek
        exact ⟨j, Nat.le_succ_of_le hjk, hfj⟩
      · obtain ⟨c, hc⟩ := hpow k (Nat.le_of_succ_le hk)
        have hlt_ct : c < t := by
          by_contra hge
          exact hlek (hc ▸ Nat.pow_le_pow_right hp.pos (by omega))
        rcases hstep k (Nat.lt_of_succ_le hk) with h1 | h2
        · rw [h1] at hle
          exact absurd hle hlek
        · rw [h2, hc, ← pow_succ] at hle
          have hge_ct : t ≤ c + 1 :=
            (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
          have hct_eq : c + 1 = t := by omega
          exact ⟨k + 1, le_refl _, by rw [h2, hc, ← pow_succ, hct_eq]⟩
  obtain ⟨i₂, hi₂_le, hfi₂⟩ := hhit 2 r (le_refl r) hfr
  have hge_p : p ^ 1 ≤ f i₂ := by
    rw [hfi₂]; exact Nat.pow_le_pow_right hp.pos (by decide)
  obtain ⟨i₁, hi₁_le, hfi₁⟩ := hhit 1 i₂ hi₂_le hge_p
  rw [pow_one] at hfi₁
  exact ⟨i₁, i₂, hi₁_le, hi₂_le, hfi₁, hfi₂⟩

private theorem exists_normal_flag_elemAb_two_of_isSupersolvable {G : Type*}
    [Group G] [Fintype G] (hG : IsSupersolvable G) {p : ℕ} (hp : p.Prime)
    (P : Subgroup G) [hP_norm : P.Normal] (hPp : IsPGroup p P)
    [hP_comm : IsMulCommutative P] (hP_nc : ¬ IsCyclic P) :
    ∃ (N₁ E : Subgroup G), N₁.Normal ∧ E.Normal ∧ N₁ ≤ E ∧ E ≤ P ∧
      Nat.card N₁ = p ∧ Nat.card E = p ^ 2 ∧
      (∀ e ∈ E, e ^ p = 1) ∧
      Nonempty (E ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  classical
  let Ω : Subgroup G :=
    { carrier := {x : G | x ∈ P ∧ x ^ p = 1}
      one_mem' := ⟨P.one_mem, one_pow p⟩
      mul_mem' := fun {x y} ⟨hxP, hxp⟩ ⟨hyP, hyp⟩ => by
        refine ⟨P.mul_mem hxP hyP, ?_⟩
        have hc : Commute x y :=
          congrArg Subtype.val (hP_comm.is_comm.comm ⟨x, hxP⟩ ⟨y, hyP⟩)
        rw [hc.mul_pow, hxp, hyp, one_mul]
      inv_mem' := fun {x} ⟨hxP, hxp⟩ => ⟨P.inv_mem hxP, by rw [inv_pow, hxp, inv_one]⟩ }
  have hΩ_norm : Ω.Normal := ⟨fun x ⟨hxP, hxp⟩ g => by
    refine ⟨hP_norm.conj_mem x hxP g, ?_⟩
    have hcp : ∀ k : ℕ, (g * x * g⁻¹) ^ k = g * x ^ k * g⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (g * x * g⁻¹) ^ (k + 1) = (g * x * g⁻¹) ^ k * (g * x * g⁻¹) := pow_succ _ _
          _ = (g * x ^ k * g⁻¹) * (g * x * g⁻¹) := by rw [ih]
          _ = g * x ^ (k + 1) * g⁻¹ := by rw [pow_succ]; group
    rw [hcp, hxp, mul_one, mul_inv_cancel]⟩
  have hΩ_le_P : Ω ≤ P := fun _ hx => hx.1
  have hΩ_gt_p : p < Nat.card Ω := by
    by_contra hle
    push Not at hle
    let eΩ : {x : P // x ^ p = 1} ≃ Ω :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, congrArg Subtype.val x.2⟩⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have htor_le : Nat.card {x : P // x ^ p = 1} ≤ p := by
      rw [Nat.card_congr eΩ]
      exact hle
    exact hP_nc (isCyclic_of_comm_pgroup_card_pow_p_le hp hPp htor_le)
  have : Fact p.Prime := ⟨hp⟩
  have hΩ_p : IsPGroup p Ω := IsPGroup.iff_orderOf.mpr fun x => by
    obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp hPp ⟨x.1, x.2.1⟩
    refine ⟨c, ?_⟩
    rw [← Subgroup.orderOf_coe] at hc
    rwa [← Subgroup.orderOf_coe]
  obtain ⟨rΩ, hrΩ⟩ := hΩ_p.exists_card_eq
  have hrΩ2 : 2 ≤ rΩ := by
    by_contra hlt2
    rcases (by omega : rΩ = 0 ∨ rΩ = 1) with rfl | rfl
    · rw [pow_zero] at hrΩ; have := hp.two_le; omega
    · rw [pow_one] at hrΩ; omega
  have hΩ_ge_p2 : p ^ 2 ≤ Nat.card Ω := by
    rw [hrΩ]; exact Nat.pow_le_pow_right hp.pos hrΩ2
  obtain ⟨r, s, hs0, hsr, hstep⟩ := hG
  let t : ℕ → Subgroup G := fun i => s i ⊓ Ω
  have ht_norm : ∀ i ≤ r, (t i).Normal := fun i hi => by
    obtain ⟨hNi, _⟩ := hstep i hi
    exact ⟨fun x ⟨hx1, hx2⟩ g => ⟨hNi.conj_mem x hx1 g, hΩ_norm.conj_mem x hx2 g⟩⟩
  have ht_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ r → t i ≤ t j := by
    intro i j hij hjr
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_refl _
    | succ j ih =>
      rcases Nat.of_le_succ hij with hle_j | rfl
      · obtain ⟨_, hfj⟩ := hstep j (Nat.le_of_lt hjr)
        obtain ⟨hlej, _⟩ := hfj hjr
        exact (ih hle_j (Nat.le_of_lt hjr)).trans (inf_le_inf_right Ω hlej)
      · exact le_refl _
  have ht0_card : Nat.card (t 0) = 1 := by
    have ht0 : t 0 = ⊥ := by simp [t, hs0]
    rw [ht0, Subgroup.card_bot]
  have htr_card : p ^ 2 ≤ Nat.card (t r) := by
    have htr : t r = Ω := by simp [t, hsr]
    rwa [htr]
  have ht_step : ∀ i < r,
      Nat.card (t (i + 1)) = Nat.card (t i) ∨
      Nat.card (t (i + 1)) = Nat.card (t i) * p := by
    intro i hi
    obtain ⟨hNi, hfi⟩ := hstep i (Nat.le_of_lt hi)
    obtain ⟨hle_si, _⟩ := hfi hi
    have : (t i).Normal := ht_norm i (Nat.le_of_lt hi)
    let N_t := (t i).subgroupOf (t (i + 1))
    let N_s := (s i).subgroupOf (s (i + 1))
    let ψ : ↥(t (i + 1)) →* ↥(s (i + 1)) ⧸ N_s :=
      (QuotientGroup.mk' N_s).comp
        { toFun := fun x => ⟨x.1, x.2.1⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
    have hker : ∀ x ∈ N_t, ψ x = 1 := fun x hx =>
      (QuotientGroup.eq_one_iff _).mpr hx.1
    let Ψ := QuotientGroup.lift N_t ψ hker
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_one']
      intro q
      refine QuotientGroup.induction_on q fun x => ?_
      constructor
      · intro h1
        change QuotientGroup.mk' N_s ⟨x.1, x.2.1⟩ = 1 at h1
        have hmem_s : (⟨x.1, x.2.1⟩ : ↥(s (i + 1))) ∈ N_s :=
          (QuotientGroup.eq_one_iff _).mp h1
        have hmem_t : x ∈ N_t := ⟨hmem_s, x.2.2⟩
        exact (QuotientGroup.eq_one_iff x).mpr hmem_t
      · intro h1; rw [h1, map_one]
    have hQ_cyc : IsCyclic (↥(t (i + 1)) ⧸ N_t) := isCyclic_of_injective Ψ hΨ_inj
    obtain ⟨q₀, hq₀⟩ := hQ_cyc.exists_generator
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective N_t q₀
    have hx₀_pow : x₀ ^ p = 1 := Subtype.ext x₀.2.2.2
    have hq₀_pow : (QuotientGroup.mk' N_t x₀) ^ p = 1 := by
      rw [← map_pow, hx₀_pow, map_one]
    have hQ_card_dvd : Nat.card (↥(t (i + 1)) ⧸ N_t) ∣ p := by
      rw [← orderOf_eq_card_of_forall_mem_zpowers hq₀]
      exact orderOf_dvd_of_pow_eq_one hq₀_pow
    have hlag := Subgroup.card_mul_index N_t
    have hNt_card : Nat.card N_t = Nat.card (t i) := by
      have hle_ti : t i ≤ t (i + 1) := inf_le_inf_right Ω hle_si
      let eNt : ↥(t i) ≃* N_t :=
        { toFun := fun x => ⟨⟨x.1, hle_ti x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact (Nat.card_congr eNt.toEquiv).symm
    rw [hNt_card, Subgroup.index_eq_card] at hlag
    rcases (Nat.dvd_prime hp).mp hQ_card_dvd with h1 | hp_eq
    · left; rw [← hlag, h1, mul_one]
    · right; rw [← hlag, hp_eq]
  obtain ⟨i₁, i₂, hi₁₂, hi₂r, hcard1, hcard2⟩ :=
    @exists_step_pow_one_two p r hp (fun i => Nat.card (t i)) ht0_card htr_card ht_step
  let N₁ := t i₁
  let E := t i₂
  have hE_le_P : E ≤ P := inf_le_right.trans hΩ_le_P
  have hE_comm : IsMulCommutative E :=
    ⟨⟨fun a b => Subtype.ext
      (congrArg (fun z : P => (z : G))
        (hP_comm.is_comm.comm ⟨a.1, hE_le_P a.2⟩ ⟨b.1, hE_le_P b.2⟩))⟩⟩
  have hE_exp : ∀ e ∈ E, e ^ p = 1 := fun _ he => he.2.2
  have hE_fcard : Fintype.card E = p ^ 2 := by rw [← Nat.card_eq_fintype_card, hcard2]
  have hE_iso := @mulEquivElemAbTwoOfCardPrimeSq E _ _ hE_comm p hp hE_fcard
    (fun x => Subtype.ext (hE_exp x.1 x.2))
  exact ⟨N₁, E, ht_norm i₁ (hi₁₂.trans hi₂r), ht_norm i₂ hi₂r, ht_mono hi₁₂ hi₂r,
    hE_le_P, hcard1, hcard2, hE_exp, hE_iso⟩

private theorem exists_injective_hom_mulAut_to_units {M : Type*} [Group M] [Fintype M]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card M = p) :
    ∃ ψ : MulAut M →* (ZMod p)ˣ, Function.Injective ψ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcyc : IsCyclic M := isCyclic_of_prime_card hcard
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have hg₀_ord : orderOf g₀ = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, hcard]
  have hg₀_pow : g₀ ^ p = 1 := hg₀_ord ▸ pow_orderOf_eq_one g₀
  let φ : Multiplicative (ZMod p) →* M :=
    { toFun := fun x => g₀ ^ (Multiplicative.toAdd x).val
      map_one' := by simp [ZMod.val_zero]
      map_mul' := fun x y => by
        change g₀ ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
        rw [ZMod.val_add]
        exact pow_add_mod_eq_mul hg₀_pow _ _ }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one']
    intro x
    constructor
    · intro hx
      change g₀ ^ (Multiplicative.toAdd x).val = 1 at hx
      have hdvd := orderOf_dvd_of_pow_eq_one hx
      rw [hg₀_ord] at hdvd
      have hx0 := Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd x).val_lt
      exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hx0)
    · intro h; rw [h, map_one]
  have hφ_card : Fintype.card (Multiplicative (ZMod p)) = Fintype.card M := by
    rw [Fintype.card_multiplicative, ZMod.card, ← Nat.card_eq_fintype_card, hcard]
  let eM : Multiplicative (ZMod p) ≃* M :=
    MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hφ_card⟩)
  let conjAut : MulAut M →* MulAut (Multiplicative (ZMod p)) :=
    { toFun := fun f => eM.trans (f.trans eM.symm)
      map_one' := by ext x; simp
      map_mul' := fun f₁ f₂ => by ext x; simp [MulAut.mul_apply] }
  have hconj_inj : Function.Injective conjAut := by
    intro f₁ f₂ h
    ext y
    obtain ⟨x, rfl⟩ := eM.surjective y
    have hx := congrArg (fun α : MulAut (Multiplicative (ZMod p)) => eM (α x)) h
    simpa [conjAut] using hx
  have hofAdd_pow : ∀ a : ZMod p,
      (Multiplicative.ofAdd (1 : ZMod p)) ^ a.val = Multiplicative.ofAdd a := by
    intro a
    apply Multiplicative.toAdd.injective
    change a.val • (1 : ZMod p) = a
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  let zmodAutToUnits : MulAut (Multiplicative (ZMod p)) →* (ZMod p)ˣ :=
    { toFun := fun α =>
        Units.mk0 (Multiplicative.toAdd (α (Multiplicative.ofAdd (1 : ZMod p)))) (by
          intro h0
          have h1 : α (Multiplicative.ofAdd (1 : ZMod p)) = 1 :=
            Multiplicative.toAdd.injective h0
          have h2 : Multiplicative.ofAdd (1 : ZMod p) = 1 :=
            α.injective (h1.trans (map_one α).symm)
          have h3 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective h2
          exact one_ne_zero h3)
      map_one' := by ext; rfl
      map_mul' := fun α β => by
        ext
        change Multiplicative.toAdd (α (β (Multiplicative.ofAdd (1 : ZMod p)))) =
          Multiplicative.toAdd (α (Multiplicative.ofAdd (1 : ZMod p))) *
            Multiplicative.toAdd (β (Multiplicative.ofAdd (1 : ZMod p)))
        set cβ : ZMod p := Multiplicative.toAdd (β (Multiplicative.ofAdd (1 : ZMod p)))
        have hβ_eq : β (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd cβ := rfl
        rw [hβ_eq, ← hofAdd_pow cβ, map_pow]
        change cβ.val • Multiplicative.toAdd (α (Multiplicative.ofAdd (1 : ZMod p))) = _
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] }
  have hzmod_inj : Function.Injective zmodAutToUnits := by
    rw [injective_iff_map_eq_one']
    intro α
    constructor
    · intro h1
      have hval : Multiplicative.toAdd (α (Multiplicative.ofAdd (1 : ZMod p))) = 1 :=
        congrArg Units.val h1
      have hα1 : α (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd (1 : ZMod p) :=
        Multiplicative.toAdd.injective hval
      ext x
      rw [← ofAdd_toAdd x, ← hofAdd_pow (Multiplicative.toAdd x), map_pow, hα1]
      rfl
    · intro h; rw [h, map_one]
  exact ⟨zmodAutToUnits.comp conjAut, hzmod_inj.comp hconj_inj⟩
private theorem centralizer_index_bounds_of_normal_flag_elemAb_two {G : Type*}
    [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (P H : Subgroup G) [hP_norm : P.Normal] [Fintype P] [Fintype H]
    [hP_comm : IsMulCommutative P]
    (hinf : P ⊓ H = ⊥) (hsup : P ⊔ H = ⊤)
    (hcop : Nat.Coprime (Fintype.card P) (Fintype.card H))
    (N₁ E : Subgroup G) [hN₁_norm : N₁.Normal] [hE_norm : E.Normal]
    (hN₁_le_E : N₁ ≤ E) (hE_le_P : E ≤ P)
    (hN₁_card : Nat.card N₁ = p) (hE_card : Nat.card E = p ^ 2)
    (hE_exp : ∀ e ∈ E, e ^ p = 1) :
    let C := Subgroup.centralizer (E : Set G)
    ∃ idx : ℕ, 1 ≤ idx ∧
      (∀ [Fintype C], Fintype.card G = Fintype.card C * idx) ∧
      idx ≤ (p - 1) ^ 2 ∧
      (IsCyclic H → idx ≤ p - 1) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let C := Subgroup.centralizer (E : Set G)
  let CH := C.subgroupOf H
  let N₁E := N₁.subgroupOf E
  let QE := E ⧸ N₁E
  have hN₁E_card : Nat.card N₁E = p := by
    let eN : N₁ ≃* N₁E :=
      { toFun := fun x => ⟨⟨x.1, hN₁_le_E x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    rw [← Nat.card_congr eN.toEquiv, hN₁_card]
  have hQE_card : Nat.card QE = p := by
    have hlag := Subgroup.card_mul_index N₁E
    rw [hN₁E_card, Subgroup.index_eq_card, hE_card, sq] at hlag
    exact Nat.eq_of_mul_eq_mul_left hp.pos hlag
  let α₁ : H →* MulAut N₁ :=
    { toFun := fun h =>
        { toFun := fun x => ⟨h.1 * x.1 * h.1⁻¹, hN₁_norm.conj_mem x.1 x.2 h.1⟩
          invFun := fun x => ⟨h.1⁻¹ * x.1 * h.1, by
            have h1 := hN₁_norm.conj_mem x.1 x.2 h.1⁻¹
            rwa [inv_inv] at h1⟩
          left_inv := fun x => Subtype.ext (by change h.1⁻¹ * (h.1 * x.1 * h.1⁻¹) * h.1 = x.1; group)
          right_inv := fun x => Subtype.ext (by change h.1 * (h.1⁻¹ * x.1 * h.1) * h.1⁻¹ = x.1; group)
          map_mul' := fun x y => Subtype.ext (by
            change h.1 * (x.1 * y.1) * h.1⁻¹ = (h.1 * x.1 * h.1⁻¹) * (h.1 * y.1 * h.1⁻¹); group) }
      map_one' := by ext x; change (1 : G) * x.1 * (1 : G)⁻¹ = x.1; group
      map_mul' := fun h₁ h₂ => by
        ext x; change (h₁.1 * h₂.1) * x.1 * (h₁.1 * h₂.1)⁻¹ = h₁.1 * (h₂.1 * x.1 * h₂.1⁻¹) * h₁.1⁻¹
        group }
  let αE : H →* MulAut E :=
    { toFun := fun h =>
        { toFun := fun x => ⟨h.1 * x.1 * h.1⁻¹, hE_norm.conj_mem x.1 x.2 h.1⟩
          invFun := fun x => ⟨h.1⁻¹ * x.1 * h.1, by
            have h1 := hE_norm.conj_mem x.1 x.2 h.1⁻¹
            rwa [inv_inv] at h1⟩
          left_inv := fun x => Subtype.ext (by change h.1⁻¹ * (h.1 * x.1 * h.1⁻¹) * h.1 = x.1; group)
          right_inv := fun x => Subtype.ext (by change h.1 * (h.1⁻¹ * x.1 * h.1) * h.1⁻¹ = x.1; group)
          map_mul' := fun x y => Subtype.ext (by
            change h.1 * (x.1 * y.1) * h.1⁻¹ = (h.1 * x.1 * h.1⁻¹) * (h.1 * y.1 * h.1⁻¹); group) }
      map_one' := by ext x; change (1 : G) * x.1 * (1 : G)⁻¹ = x.1; group
      map_mul' := fun h₁ h₂ => by
        ext x; change (h₁.1 * h₂.1) * x.1 * (h₁.1 * h₂.1)⁻¹ = h₁.1 * (h₂.1 * x.1 * h₂.1⁻¹) * h₁.1⁻¹
        group }
  let descQE : ∀ h : H, QE →* QE := fun h =>
    QuotientGroup.map N₁E N₁E (αE h).toMonoidHom (fun x hx => hN₁_norm.conj_mem x.1 hx h.1)
  have hdesc_id : descQE 1 = MonoidHom.id QE := by
    apply DFunLike.ext
    intro q
    refine QuotientGroup.induction_on q fun x => ?_
    change QuotientGroup.mk' N₁E ((αE 1) x) = QuotientGroup.mk' N₁E x
    rw [map_one]
    rfl
  have hdesc_mul : ∀ h₁ h₂ : H, descQE (h₁ * h₂) = (descQE h₁).comp (descQE h₂) := by
    intro h₁ h₂
    apply DFunLike.ext
    intro q
    refine QuotientGroup.induction_on q fun x => ?_
    change QuotientGroup.mk' N₁E ((αE (h₁ * h₂)) x) =
      QuotientGroup.mk' N₁E ((αE h₁) ((αE h₂) x))
    rw [map_mul]
    rfl
  let α₂ : H →* MulAut QE :=
    { toFun := fun h =>
        { toFun := descQE h
          invFun := descQE h⁻¹
          left_inv := fun q => by
            change ((descQE h⁻¹).comp (descQE h)) q = q
            rw [← hdesc_mul, inv_mul_cancel, hdesc_id]; rfl
          right_inv := fun q => by
            change ((descQE h).comp (descQE h⁻¹)) q = q
            rw [← hdesc_mul, mul_inv_cancel, hdesc_id]; rfl
          map_mul' := (descQE h).map_mul }
      map_one' := by ext q; change (descQE 1) q = q; rw [hdesc_id]; rfl
      map_mul' := fun h₁ h₂ => by
        ext q; change (descQE (h₁ * h₂)) q = ((descQE h₁).comp (descQE h₂)) q
        rw [hdesc_mul] }
  obtain ⟨ψ₁, hψ₁_inj⟩ := exists_injective_hom_mulAut_to_units hp hN₁_card
  obtain ⟨ψ₂, hψ₂_inj⟩ := exists_injective_hom_mulAut_to_units hp hQE_card
  let Ψ' : H →* (ZMod p)ˣ × (ZMod p)ˣ := (ψ₁.comp α₁).prod (ψ₂.comp α₂)
  have hcop_pH : Nat.Coprime p (Fintype.card H) := by
    have hdvd_EP : p ∣ Fintype.card P := by
      have hd1 : Nat.card E ∣ Nat.card P := Subgroup.card_dvd_of_le hE_le_P
      rw [hE_card, Nat.card_eq_fintype_card, sq] at hd1
      exact dvd_trans (dvd_mul_right p p) hd1
    exact hcop.coprime_dvd_left hdvd_EP
  have hker_eq : Ψ'.ker = CH := by
    ext h
    rw [MonoidHom.mem_ker]
    constructor
    · intro h0
      have hα₁ : α₁ h = 1 := hψ₁_inj ((congrArg Prod.fst h0).trans (map_one ψ₁).symm)
      have hα₂ : α₂ h = 1 := hψ₂_inj ((congrArg Prod.snd h0).trans (map_one ψ₂).symm)
      set σ : MulAut E := αE h
      have hσ_N₁ : ∀ z : E, z ∈ N₁E → σ z = z := by
        intro z hz
        have h1 := congrArg (fun f : MulAut N₁ => (f ⟨z.1, hz⟩ : G)) hα₁
        exact Subtype.ext h1
      have hσ_pow_p : σ ^ p = 1 := by
        ext e
        set z : E := (σ e) * e⁻¹
        have hz_mem : z ∈ N₁E := by
          have hq_eq := congrArg (fun f : MulAut QE => f (QuotientGroup.mk' N₁E e)) hα₂
          change QuotientGroup.mk' N₁E (σ e) = QuotientGroup.mk' N₁E e at hq_eq
          have hinv : QuotientGroup.mk' N₁E ((σ e) * e⁻¹) = 1 := by
            rw [map_mul, map_inv, hq_eq, mul_inv_cancel]
          exact (QuotientGroup.eq_one_iff _).mp hinv
        have hσe : σ e = z * e := by
          dsimp only [z]; group
        have hσz : σ z = z := hσ_N₁ z hz_mem
        have hiter : ∀ k : ℕ, (σ ^ k) e = z ^ k * e := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            calc (σ ^ (k + 1)) e = σ ((σ ^ k) e) := by rw [pow_succ']; rfl
              _ = σ (z ^ k * e) := by rw [ih]
              _ = (σ z) ^ k * σ e := by rw [map_mul, map_pow]
              _ = z ^ k * (z * e) := by rw [hσz, hσe]
              _ = z ^ (k + 1) * e := by rw [pow_succ]; group
        have hzp : z ^ p = 1 := Subtype.ext (hE_exp z.1 z.2)
        have hpe := hiter p
        rw [hzp, one_mul] at hpe
        exact congrArg Subtype.val hpe
      have hσ_pow_H : σ ^ Fintype.card H = 1 := by
        change (αE h) ^ Fintype.card H = 1
        rw [← map_pow, pow_card_eq_one, map_one]
      have hσ1 : σ = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
        (hcop_pH.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hσ_pow_p)
          (orderOf_dvd_of_pow_eq_one hσ_pow_H)))
      change (h : G) ∈ C
      rw [Subgroup.mem_centralizer_iff]
      intro e he
      have he_eq := congrArg (fun f : MulAut E => (f ⟨e, he⟩ : G)) hσ1
      change h.1 * e * h.1⁻¹ = e at he_eq
      exact (calc h.1 * e = (h.1 * e * h.1⁻¹) * h.1 := by group
        _ = e * h.1 := by rw [he_eq]).symm
    · intro hCH
      have hhC : (h : G) ∈ C := hCH
      rw [Subgroup.mem_centralizer_iff] at hhC
      have hα₁ : α₁ h = 1 := by
        ext x
        change h.1 * x.1 * h.1⁻¹ = x.1
        have hcomm := hhC x.1 (hN₁_le_E x.2)
        calc h.1 * x.1 * h.1⁻¹ = x.1 * h.1 * h.1⁻¹ := by rw [← hcomm]
          _ = x.1 := by group
      have hαE : αE h = 1 := by
        ext x
        change h.1 * x.1 * h.1⁻¹ = x.1
        have hcomm := hhC x.1 x.2
        calc h.1 * x.1 * h.1⁻¹ = x.1 * h.1 * h.1⁻¹ := by rw [← hcomm]
          _ = x.1 := by group
      have hα₂ : α₂ h = 1 := by
        ext q
        refine QuotientGroup.induction_on q fun x => ?_
        change QuotientGroup.mk' N₁E ((αE h) x) = QuotientGroup.mk' N₁E x
        rw [hαE]; rfl
      change (ψ₁ (α₁ h), ψ₂ (α₂ h)) = (1, 1)
      rw [hα₁, hα₂, map_one, map_one]
  set idx := CH.index
  have hidx_pos : 1 ≤ idx := by
    have hlag := Subgroup.card_mul_index CH
    have hpos : 0 < Nat.card H := Nat.card_pos
    rw [← hlag] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hidx_eq_range : idx = Fintype.card Ψ'.range := by
    dsimp only [idx]
    rw [← hker_eq, Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange Ψ').toEquiv
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hidx_le_sq : idx ≤ (p - 1) ^ 2 := by
    rw [hidx_eq_range]
    have hle : Fintype.card Ψ'.range ≤ Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) :=
      Fintype.card_le_of_injective Ψ'.range.subtype Subtype.val_injective
    rwa [Fintype.card_prod, hcard_units, ← sq] at hle
  have hidx_cyc : IsCyclic H → idx ≤ p - 1 := by
    intro hH_cyc
    have : IsCyclic H := hH_cyc
    have hR_cyc : IsCyclic Ψ'.range :=
      isCyclic_of_surjective_hom Ψ'.rangeRestrict Ψ'.rangeRestrict_surjective
    obtain ⟨w₀, hw₀⟩ := hR_cyc.exists_generator
    have hw₀_pow : w₀ ^ (p - 1) = 1 := by
      apply Subtype.ext
      apply Prod.ext
      · change w₀.1.1 ^ (p - 1) = 1
        rw [← hcard_units]; exact pow_card_eq_one
      · change w₀.1.2 ^ (p - 1) = 1
        rw [← hcard_units]; exact pow_card_eq_one
    rw [hidx_eq_range, ← Nat.card_eq_fintype_card,
      ← orderOf_eq_card_of_forall_mem_zpowers hw₀]
    have hp_sub_pos : 0 < p - 1 := by have := hp.two_le; omega
    exact Nat.le_of_dvd hp_sub_pos (orderOf_dvd_of_pow_eq_one hw₀_pow)
  have hP_le_C : P ≤ C := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro e he
    exact congrArg Subtype.val (hP_comm.is_comm.comm ⟨e, hE_le_P he⟩ ⟨x, hx⟩)
  have hcard_G_eq : ∀ [Fintype C], Fintype.card G = Fintype.card C * idx := by
    intro instFC
    have hGH : Fintype.card G = Fintype.card P * Fintype.card H :=
      card_eq_card_mul_card_of_complement P H hinf hsup
    have hH_mul : Fintype.card H = Fintype.card CH * idx := by
      have h1 := Subgroup.card_mul_index CH
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact h1.symm
    let mulPH : P × H → G := fun xh => (xh.1 : G) * (xh.2 : G)
    have hmulPH_inj : Function.Injective mulPH := by
      rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ h
      change (x₁ : G) * (h₁ : G) = (x₂ : G) * (h₂ : G) at h
      have heq : (x₂ : G)⁻¹ * (x₁ : G) = (h₂ : G) * (h₁ : G)⁻¹ := by
        calc (x₂ : G)⁻¹ * (x₁ : G) = (x₂ : G)⁻¹ * ((x₁ : G) * (h₁ : G)) * (h₁ : G)⁻¹ := by group
          _ = (x₂ : G)⁻¹ * ((x₂ : G) * (h₂ : G)) * (h₁ : G)⁻¹ := by rw [h]
          _ = (h₂ : G) * (h₁ : G)⁻¹ := by group
      have hmem : (x₂ : G)⁻¹ * (x₁ : G) ∈ P ⊓ H :=
        ⟨P.mul_mem (P.inv_mem x₂.2) x₁.2,
         heq.symm ▸ H.mul_mem h₂.2 (H.inv_mem h₁.2)⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      have hx : x₁ = x₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm
      have hh : h₁ = h₂ := by
        rw [hmem] at heq
        exact Subtype.ext (mul_inv_eq_one.mp heq.symm).symm
      exact Prod.ext hx hh
    have hmulPH_bij : Function.Bijective mulPH :=
      (Fintype.bijective_iff_injective_and_card mulPH).mpr
        ⟨hmulPH_inj, by rw [Fintype.card_prod, hGH]⟩
    let mulPC : P × CH → C := fun xh =>
      ⟨(xh.1 : G) * (xh.2.1 : G), C.mul_mem (hP_le_C xh.1.2) xh.2.2⟩
    have hmulPC_bij : Function.Bijective mulPC := by
      constructor
      · rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ h
        have hval : mulPH (x₁, h₁.1) = mulPH (x₂, h₂.1) := congrArg Subtype.val h
        have heq := hmulPH_inj hval
        have hx : x₁ = x₂ := congrArg Prod.fst heq
        have hh : h₁ = h₂ := Subtype.ext (congrArg Prod.snd heq)
        exact Prod.ext hx hh
      · intro ⟨c, hc⟩
        obtain ⟨⟨x, h⟩, hxh⟩ := hmulPH_bij.2 c
        change (x : G) * (h : G) = c at hxh
        have hhC : (h : G) ∈ C := by
          have h1 : (h : G) = (x : G)⁻¹ * c := by rw [← hxh]; group
          rw [h1]
          exact C.mul_mem (C.inv_mem (hP_le_C x.2)) hc
        exact ⟨(x, ⟨h, hhC⟩), Subtype.ext hxh⟩
    have hC_mul : Fintype.card C = Fintype.card P * Fintype.card CH := by
      rw [← Fintype.card_of_bijective hmulPC_bij, Fintype.card_prod]
    rw [hGH, hH_mul, hC_mul, mul_assoc]
  exact ⟨idx, hidx_pos, fun [Fintype C] => hcard_G_eq, hidx_le_sq, hidx_cyc⟩

/-- **Complete classification of `gaussFun G < 3` (Rey Sanchez Problem 7.2) for finite
supersolvable groups with abelian odd Sylow subgroups:**
for any finite supersolvable group `G` whose odd-prime Sylow subgroups are commutative,
`gaussFun G < 3` holds if and only if `G` belongs to the four isomorphism families of
`IsBelowThreeGroup G`. -/
theorem supersolvable_abelianOddSylow_gaussFun_lt_three_iff.{u} {G : Type u}
    [Group G] [Fintype G] (hG : IsSupersolvable G)
    (hAb : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsMulCommutative Q) :
    gaussFun G < 3 ↔ IsBelowThreeGroup G := by
  classical
  constructor
  · suffices hmain : ∀ (n : ℕ) (G : Type u) [Group G] [Fintype G],
        Fintype.card G = n → IsSupersolvable G →
        (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsMulCommutative Q) →
        gaussFun G < 3 → IsBelowThreeGroup G from
      hmain (Fintype.card G) G rfl hG hAb
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G _ _ hcardG hGsup hAbG hlt
      by_cases hex_odd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Fintype.card G
      · obtain ⟨p₀, hp₀_prime, hp₀_odd, hp₀_dvd⟩ := hex_odd
        let Pf : Finset ℕ := (Fintype.card G).divisors.filter Nat.Prime
        have hPf_ne : Pf.Nonempty := ⟨p₀, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hp₀_dvd, Fintype.card_ne_zero⟩, hp₀_prime⟩⟩
        set p := Pf.max' hPf_ne
        have hp_mem : p ∈ Pf := Finset.max'_mem Pf hPf_ne
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
        have hp_dvd_G : p ∣ Fintype.card G :=
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hp_mem).1).1
        have hmax : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p := fun q hq hqd =>
          Finset.le_max' Pf q (Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hqd, Fintype.card_ne_zero⟩, hq⟩)
        have hp_ge3 : 3 ≤ p := by
          have hp₀_ge3 : 3 ≤ p₀ := by
            have h2 := hp₀_prime.two_le
            have hne2 : p₀ ≠ 2 := fun h => by subst h; exact absurd hp₀_odd (by decide)
            omega
          exact hp₀_ge3.trans (hmax p₀ hp₀_prime hp₀_dvd)
        have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
        have : Fact p.Prime := ⟨hp_prime⟩
        let P : Sylow p G := Classical.arbitrary (Sylow p G)
        have hP_norm : (P : Subgroup G).Normal :=
          normal_sylow_of_max_prime_of_isSupersolvable hGsup hmax P
        have hP_comm : IsMulCommutative (P : Subgroup G) := hAbG p hp_odd P
        obtain ⟨aP, haP⟩ := P.2.exists_card_eq
        have haP_pos : 1 ≤ aP := by
          by_contra h0
          have ha0 : aP = 0 := by omega
          have hlag := Subgroup.card_mul_index (P : Subgroup G)
          rw [haP, ha0, pow_zero, one_mul, Nat.card_eq_fintype_card] at hlag
          exact P.not_dvd_index (hlag.symm ▸ hp_dvd_G)
        have hP_gt1 : 1 < Fintype.card (P : Subgroup G) := by
          rw [← Nat.card_eq_fintype_card, haP]
          calc 1 < p ^ 1 := by rw [pow_one]; omega
            _ ≤ p ^ aP := Nat.pow_le_pow_right hp_prime.pos haP_pos
        have hcop_Pidx : Nat.Coprime (Nat.card (P : Subgroup G)) (P : Subgroup G).index := by
          rw [haP]
          exact (hp_prime.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left aP
        obtain ⟨H, hPH⟩ := Subgroup.exists_right_complement'_of_coprime hcop_Pidx
        have hinf : (P : Subgroup G) ⊓ H = ⊥ := hPH.disjoint.eq_bot
        have hsup : (P : Subgroup G) ⊔ H = ⊤ := hPH.sup_eq_top
        have hH_card_idx : Nat.card H = (P : Subgroup G).index := hPH.card_right
        have hcop_PH : Nat.Coprime (Fintype.card (P : Subgroup G)) (Fintype.card H) := by
          rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hH_card_idx]
        have hGH_card : Fintype.card G = Fintype.card (P : Subgroup G) * Fintype.card H :=
          card_eq_card_mul_card_of_complement (P : Subgroup G) H hinf hsup
        have hH_lt : Fintype.card H < n := by
          rw [← hcardG, hGH_card]
          have hH_pos : 0 < Fintype.card H := Fintype.card_pos
          nlinarith
        have hAbH : ∀ (q : ℕ) [Fact q.Prime], Odd q → ∀ Q : Sylow q H, IsMulCommutative Q := by
          intro q hq hq_odd Q
          let QG : Subgroup G := (Q : Subgroup H).map H.subtype
          have hQGp : IsPGroup q QG := Q.2.map H.subtype
          obtain ⟨S, hleS⟩ := hQGp.exists_le_sylow
          have hS_comm : IsMulCommutative (S : Subgroup G) := hAbG q hq_odd S
          refine ⟨⟨fun x y => ?_⟩⟩
          have hxS : (x.1 : G) ∈ (S : Subgroup G) := hleS ⟨x.1, x.2, rfl⟩
          have hyS : (y.1 : G) ∈ (S : Subgroup G) := hleS ⟨y.1, y.2, rfl⟩
          have hcomm := congrArg Subtype.val (hS_comm.is_comm.comm ⟨(x.1 : G), hxS⟩ ⟨(y.1 : G), hyS⟩)
          exact Subtype.ext (Subtype.ext hcomm)
        have hH_gf : gaussFun H < 3 :=
          (gaussFun_le_of_coprime_complement (P : Subgroup G) H hinf hsup hcop_PH).trans_lt hlt
        have hH_below : IsBelowThreeGroup H :=
          ih (Fintype.card H) hH_lt H rfl (hGsup.subgroup H) hAbH hH_gf
        have hlift_sylow : ∀ (q : ℕ) [hq : Fact q.Prime], q ≠ p →
            ∀ QH : Sylow q H, ∃ S : Sylow q G,
              Nonempty ((QH : Subgroup H) ≃* (S : Subgroup G)) := by
          intro q hq hqp QH
          let Q₀ : Subgroup G := (QH : Subgroup H).map H.subtype
          have hQ₀_p : IsPGroup q Q₀ := QH.2.map H.subtype
          obtain ⟨S, hleS⟩ := hQ₀_p.exists_le_sylow
          let eQ₀ : (QH : Subgroup H) ≃* Q₀ :=
            Subgroup.equivMapOfInjective (QH : Subgroup H) H.subtype Subtype.val_injective
          obtain ⟨cH, hcH⟩ := QH.2.exists_card_eq
          obtain ⟨cG, hcG⟩ := S.2.exists_card_eq
          have hQ₀_card : Nat.card Q₀ = q ^ cH := by
            rw [← Nat.card_congr eQ₀.toEquiv, hcH]
          have hdvd_cHG : q ^ cH ∣ q ^ cG := by
            rw [← hQ₀_card, ← hcG]
            exact Subgroup.card_dvd_of_le hleS
          have hH_lag := Subgroup.card_mul_index (QH : Subgroup H)
          have hG_mul : Fintype.card G =
              (Fintype.card (P : Subgroup G) * (QH : Subgroup H).index) * q ^ cH := by
            rw [hGH_card, ← Nat.card_eq_fintype_card (α := H), ← hH_lag, hcH]
            ring
          have hdvd_G : q ^ cG ∣ (Fintype.card (P : Subgroup G) * (QH : Subgroup H).index) * q ^ cH := by
            rw [← hG_mul, ← hcG, ← Nat.card_eq_fintype_card (α := G)]
            exact Subgroup.card_subgroup_dvd_card (S : Subgroup G)
          have hcop_qP : Nat.Coprime q (Fintype.card (P : Subgroup G)) := by
            rw [← Nat.card_eq_fintype_card, haP]
            have hqp' : Nat.Coprime q p := hq.out.coprime_iff_not_dvd.mpr fun hd =>
              hqp ((Nat.dvd_prime hp_prime).mp hd |>.resolve_left hq.out.ne_one)
            exact hqp'.pow_right aP
          have hcop_qIdx : Nat.Coprime q (QH : Subgroup H).index :=
            hq.out.coprime_iff_not_dvd.mpr QH.not_dvd_index
          have hcop_qMul : Nat.Coprime (q ^ cG)
              (Fintype.card (P : Subgroup G) * (QH : Subgroup H).index) :=
            (hcop_qP.mul_right hcop_qIdx).pow_left cG
          have hdvd_cGH : q ^ cG ∣ q ^ cH := hcop_qMul.dvd_of_dvd_mul_left hdvd_G
          have hcard_eq : Nat.card (S : Subgroup G) = Nat.card Q₀ := by
            rw [hcG, hQ₀_card, Nat.dvd_antisymm hdvd_cGH hdvd_cHG]
          have hQ₀_eq : Q₀ = (S : Subgroup G) :=
            Subgroup.eq_of_le_of_card_ge hleS hcard_eq.le
          exact ⟨S, ⟨eQ₀.trans (MulEquiv.subgroupCongr hQ₀_eq)⟩⟩
        by_cases hP_cyc : IsCyclic (P : Subgroup G)
        · have hOddG : ∀ (q : ℕ) [Fact q.Prime], Odd q → ∀ Q : Sylow q G, IsCyclic Q := by
            intro q hq hq_odd Q
            by_cases hqp : q = p
            · subst hqp
              obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
              have hg_sub : (P : Subgroup G).map (MulAut.conj g).toMonoidHom = (Q : Subgroup G) := by
                ext x; rw [← hg]; rfl
              let ePQ : (P : Subgroup G) ≃* (Q : Subgroup G) :=
                (Subgroup.equivMapOfInjective (P : Subgroup G) (MulAut.conj g).toMonoidHom
                  (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr hg_sub)
              exact (isCyclic_iff_of_mulEquiv ePQ).mp hP_cyc
            · let QH : Sylow q H := Classical.arbitrary (Sylow q H)
              have hQH_cyc : IsCyclic (QH : Subgroup H) :=
                belowThreeGroup_oddSylowCyclic hH_below q hq_odd QH
              obtain ⟨S, ⟨eQHS⟩⟩ := hlift_sylow q hqp QH
              have hS_cyc : IsCyclic (S : Subgroup G) :=
                (isCyclic_iff_of_mulEquiv eQHS).mp hQH_cyc
              obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S Q
              have hg_sub : (S : Subgroup G).map (MulAut.conj g).toMonoidHom = (Q : Subgroup G) := by
                ext x; rw [← hg]; rfl
              let eSQ : (S : Subgroup G) ≃* (Q : Subgroup G) :=
                (Subgroup.equivMapOfInjective (S : Subgroup G) (MulAut.conj g).toMonoidHom
                  (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr hg_sub)
              exact (isCyclic_iff_of_mulEquiv eSQ).mp hS_cyc
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          let S₂H : Sylow 2 H := Classical.arbitrary (Sylow 2 H)
          obtain ⟨P₂, ⟨eS₂P₂⟩⟩ := hlift_sylow 2 (by omega) S₂H
          have hP₂_cyc2 : ∃ A : Subgroup (P₂ : Subgroup G), IsCyclic A ∧ A.index ≤ 2 :=
            exists_cyclic_index_le_two_of_mulEquiv eS₂P₂
              (belowThreeGroup_sylowTwo_exists_cyclic_index_le_two hH_below S₂H)
          exact (oddSylowCyclic_cyclicIndexLeTwoSylowTwo_gaussFun_lt_three_iff
            hOddG P₂ hP₂_cyc2).mp hlt
        · exfalso
          obtain ⟨N₁, E, hN₁_norm, hE_norm, hN₁_le_E, hE_le_P, hN₁_card, hE_card,
            hE_exp, ⟨eE⟩⟩ :=
            exists_normal_flag_elemAb_two_of_isSupersolvable hGsup hp_prime
              (P : Subgroup G) P.2 hP_cyc
          obtain ⟨idx, hidx_pos, hG_eq_C_idx, hidx_le_sq, hidx_cyc⟩ :=
            centralizer_index_bounds_of_normal_flag_elemAb_two hp_prime
              (P : Subgroup G) H hinf hsup hcop_PH N₁ E hN₁_le_E hE_le_P
              hN₁_card hE_card hE_exp
          let C := Subgroup.centralizer (E : Set G)
          have hE_le_C : E ≤ C := by
            intro x hx
            rw [Subgroup.mem_centralizer_iff]
            intro y hy
            exact congrArg Subtype.val
              (hP_comm.is_comm.comm ⟨y, hE_le_P hy⟩ ⟨x, hE_le_P hx⟩)
          let EC := E.subgroupOf C
          have hEC_cent : EC ≤ Subgroup.center C := by
            intro x hx
            rw [Subgroup.mem_center_iff]
            intro g
            exact Subtype.ext (Subgroup.mem_centralizer_iff.mp g.2 x.1 hx).symm
          let eEC : E ≃* EC :=
            { toFun := fun x => ⟨⟨x.1, hE_le_C x.2⟩, x.2⟩
              invFun := fun x => ⟨x.1.1, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }
          have hEC_le_P : EC.map C.subtype ≤ (P : Subgroup G) := by
            rintro _ ⟨x, hx, rfl⟩
            exact hE_le_P hx
          let Scent := Finset.univ.filter (fun K : Subgroup G =>
            ¬ IsCyclic K ∧ IsCyclic (K.map (QuotientGroup.mk' (P : Subgroup G))))
          have hcent_bound : (p - 1) ^ 2 * (p + 1) * Fintype.card C ≤
              p * ∑ K ∈ Scent, Nat.card (MulAut K) :=
            noncyclic_central_elemAb_two_quot_cyclic_sum_ge hp_prime C (P : Subgroup G)
              EC hEC_cent ⟨eEC.symm.trans eE⟩ hEC_le_P
          have hG_card_C : Fintype.card G = Fintype.card C * idx := hG_eq_C_idx
          have hnc_lt : noncyclicGaussSum G < 2 * Fintype.card G :=
            (gaussFun_lt_three_iff G).mp hlt
          have hG_pos : 0 < Fintype.card G := Fintype.card_pos
          by_cases hH_cyc : IsCyclic H
          · have hidx_le : idx ≤ p - 1 := hidx_cyc hH_cyc
            have hScent_le : ∑ K ∈ Scent, Nat.card (MulAut K) ≤ noncyclicGaussSum G := by
              unfold noncyclicGaussSum
              refine Finset.sum_le_sum_of_subset ?_
              intro K hK
              rw [Finset.mem_filter] at hK ⊢
              exact ⟨Finset.mem_univ _, hK.2.1⟩
            have hG_le_C : Fintype.card G ≤ (p - 1) * Fintype.card C := by
              rw [hG_card_C, mul_comm]
              exact Nat.mul_le_mul_right _ hidx_le
            have h1 : (p - 1) * (p + 1) * Fintype.card G ≤ p * noncyclicGaussSum G := by
              calc (p - 1) * (p + 1) * Fintype.card G
                  ≤ (p - 1) * (p + 1) * ((p - 1) * Fintype.card C) :=
                      Nat.mul_le_mul_left _ hG_le_C
                _ = (p - 1) ^ 2 * (p + 1) * Fintype.card C := by ring
                _ ≤ p * ∑ K ∈ Scent, Nat.card (MulAut K) := hcent_bound
                _ ≤ p * noncyclicGaussSum G := Nat.mul_le_mul_left p hScent_le
            have hp_ineq : 2 * p + 2 ≤ (p - 1) * (p + 1) := by
              zify [show 1 ≤ p by omega]
              nlinarith
            have h2 : (2 * p + 2) * Fintype.card G ≤ p * noncyclicGaussSum G :=
              (Nat.mul_le_mul_right _ hp_ineq).trans h1
            nlinarith
          · have hH_ge2 : (2 : ℚ) ≤ gaussFun H := by
              rcases belowThreeGroup_gaussFun_values hH_below with h1 | h2 | ⟨k, hk, hk_eq⟩
              · exact absurd ((gaussFun_eq_one_iff_isCyclic H).mp h1) hH_cyc
              · linarith
              · rw [hk_eq]
                have hpow_ge : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ k :=
                  pow_le_pow_right₀ (by norm_num) hk
                have hdiv_le : 1 / (2 : ℚ) ^ k ≤ 1 / 2 :=
                  one_div_le_one_div_of_le (by norm_num) (by simpa using hpow_ge)
                linarith
            have hH_nc_ge : Fintype.card H ≤ noncyclicGaussSum H := by
              rw [gaussFun_eq_one_add] at hH_ge2
              have hHpos : (0 : ℚ) < (Fintype.card H : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
              have h1 : (1 : ℚ) ≤ (noncyclicGaussSum H : ℚ) / (Fintype.card H : ℚ) := by linarith
              have h2 : (Fintype.card H : ℚ) ≤ (noncyclicGaussSum H : ℚ) := by
                rwa [le_div_iff₀ hHpos, one_mul] at h1
              exact_mod_cast h2
            let Sdir := Finset.univ.filter (fun M : Subgroup G =>
              IsCoprimeDirectSubgroup (P : Subgroup G) H M)
            have hdir_bound : Fintype.card G ≤ ∑ M ∈ Sdir, Nat.card (MulAut M) := by
              calc Fintype.card G = Fintype.card (P : Subgroup G) * Fintype.card H := hGH_card
                _ ≤ Fintype.card (P : Subgroup G) * noncyclicGaussSum H :=
                    Nat.mul_le_mul_left _ hH_nc_ge
                _ ≤ ∑ M ∈ Sdir, Nat.card (MulAut M) :=
                    card_mul_noncyclicGaussSum_le_sum_coprimeDirect (P : Subgroup G) H hinf hcop_PH
            have hdisj : Disjoint Sdir Scent := by
              rw [Finset.disjoint_left]
              intro M hMd hMc
              have hnot := not_isCyclic_map_mk'_of_isCoprimeDirectSubgroup (P : Subgroup G) H M
                hinf (Finset.mem_filter.mp hMd).2
              exact hnot (Finset.mem_filter.mp hMc).2.2
            have hsub_nc : Sdir ∪ Scent ⊆
                Finset.univ.filter (fun K : Subgroup G => ¬ IsCyclic K) := by
              intro K hK
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases Finset.mem_union.mp hK with hKd | hKc
              · exact not_isCyclic_of_isCoprimeDirectSubgroup (P : Subgroup G) H K hinf
                  (Finset.mem_filter.mp hKd).2
              · exact (Finset.mem_filter.mp hKc).2.1
            have hsum_both : ∑ M ∈ Sdir, Nat.card (MulAut M) +
                ∑ K ∈ Scent, Nat.card (MulAut K) ≤ noncyclicGaussSum G := by
              rw [← Finset.sum_union hdisj]
              unfold noncyclicGaussSum
              exact Finset.sum_le_sum_of_subset hsub_nc
            have hG_le_C2 : Fintype.card G ≤ (p - 1) ^ 2 * Fintype.card C := by
              rw [hG_card_C, mul_comm]
              exact Nat.mul_le_mul_right _ hidx_le_sq
            have hcent_G : (p + 1) * Fintype.card G ≤ p * ∑ K ∈ Scent, Nat.card (MulAut K) := by
              calc (p + 1) * Fintype.card G
                  ≤ (p + 1) * ((p - 1) ^ 2 * Fintype.card C) :=
                      Nat.mul_le_mul_left _ hG_le_C2
                _ = (p - 1) ^ 2 * (p + 1) * Fintype.card C := by ring
                _ ≤ p * ∑ K ∈ Scent, Nat.card (MulAut K) := hcent_bound
            have htotal : (2 * p + 1) * Fintype.card G ≤ p * noncyclicGaussSum G := by
              calc (2 * p + 1) * Fintype.card G
                  = p * Fintype.card G + (p + 1) * Fintype.card G := by ring
                _ ≤ p * ∑ M ∈ Sdir, Nat.card (MulAut M) +
                      p * ∑ K ∈ Scent, Nat.card (MulAut K) :=
                    Nat.add_le_add (Nat.mul_le_mul_left p hdir_bound) hcent_G
                _ = p * (∑ M ∈ Sdir, Nat.card (MulAut M) +
                      ∑ K ∈ Scent, Nat.card (MulAut K)) := by ring
                _ ≤ p * noncyclicGaussSum G := Nat.mul_le_mul_left p hsum_both
            nlinarith
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        let P₂ : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
        have hidx1 : (P₂ : Subgroup G).index = 1 := by
          by_contra hne1
          set q := (P₂ : Subgroup G).index.minFac
          have hq_prime : q.Prime := Nat.minFac_prime hne1
          have hq_dvd_idx : q ∣ (P₂ : Subgroup G).index := Nat.minFac_dvd _
          have hq_ne2 : q ≠ 2 := fun h => by
            rw [h] at hq_dvd_idx; exact P₂.not_dvd_index hq_dvd_idx
          have hq_odd : Odd q := hq_prime.odd_of_ne_two hq_ne2
          have hq_dvd_G : q ∣ Fintype.card G := by
            have hlag := Subgroup.card_mul_index (P₂ : Subgroup G)
            rw [Nat.card_eq_fintype_card (α := G)] at hlag
            exact dvd_trans hq_dvd_idx ⟨Nat.card (P₂ : Subgroup G), by rw [← hlag, mul_comm]⟩
          exact hex_odd ⟨q, hq_prime, hq_odd, hq_dvd_G⟩
        have hP₂_top : (P₂ : Subgroup G) = ⊤ := Subgroup.index_eq_one.mp hidx1
        obtain ⟨a, ha⟩ := P₂.2.exists_card_eq
        have hG_card_pow : Nat.card G = 2 ^ a := by
          rw [← Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv, ← hP₂_top, ha]
        have hG_2 : IsPGroup 2 G := IsPGroup.of_card hG_card_pow
        have eUnitProd : ∀ (A : Type) [Group A], A ≃* A × Multiplicative (ZMod 1) :=
          fun A _ =>
            { toFun := fun x => (x, 1)
              invFun := fun x => x.1
              left_inv := fun _ => rfl
              right_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
              map_mul' := fun _ _ => Prod.ext rfl (mul_one 1).symm }
        rcases (pgroup_gaussFun_lt_three_iff Nat.prime_two hG_2).mp hlt with
          hcyc | ⟨-, k, hk, ⟨e2⟩⟩ | ⟨-, m_n, hm_n, ⟨eM⟩⟩
        · exact Or.inl hcyc
        · exact Or.inr (Or.inl ⟨k, hk, 1, le_refl 1, odd_one,
            ⟨e2.trans (eUnitProd _)⟩⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨m_n, hm_n, 1, le_refl 1, odd_one,
            ⟨eM.trans (eUnitProd _)⟩⟩))
  · exact belowThreeGroup_gaussFun_lt_three

/-- Value-set inclusion below `3` (Conjecture 7.1 below `3`) for finite supersolvable groups with
abelian odd Sylow subgroups; reverse attainment of every value in `{1, 2} ∪ {3 - 2 ^ (-k) | k ≥ 1}`
within this class follows from `belowThreeGroup_isSupersolvable`, `belowThreeGroup_oddSylowCyclic`,
and the witness families `Z_1`, `CoprimeMetacyclic 3 (2 ^ k) (-1)`, and `Z_{2 ^ k} × Z_2`. -/
theorem supersolvable_abelianOddSylow_gaussFun_values_lt_three {G : Type*}
    [Group G] [Fintype G] (hG : IsSupersolvable G)
    (hAb : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsMulCommutative Q)
    (hlt : gaussFun G < 3) :
    gaussFun G = 1 ∨ gaussFun G = 2 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k :=
  belowThreeGroup_gaussFun_values
    ((supersolvable_abelianOddSylow_gaussFun_lt_three_iff hG hAb).mp hlt)

/-- Unconditional characterization of `IsBelowThreeGroup G` across all finite groups via
supersolvability and abelian odd Sylow subgroups. -/
theorem supersolvable_and_abelianOddSylow_and_gaussFun_lt_three_iff {G : Type*}
    [Group G] [Fintype G] :
    (IsSupersolvable G ∧
      (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsMulCommutative Q) ∧
      gaussFun G < 3) ↔ IsBelowThreeGroup G := by
  constructor
  · rintro ⟨hSup, hAb, hlt⟩
    exact (supersolvable_abelianOddSylow_gaussFun_lt_three_iff hSup hAb).mp hlt
  · intro hG
    refine ⟨belowThreeGroup_isSupersolvable hG, ?_, belowThreeGroup_gaussFun_lt_three hG⟩
    intro p hp hodd Q
    have : IsCyclic Q := belowThreeGroup_oddSylowCyclic hG p hodd Q
    exact inferInstance

private theorem isMulCommutative_of_pgroup_card_le_sq {Q : Type*} [Group Q] [Fintype Q]
    {p : ℕ} (hp : p.Prime) (hQ : IsPGroup p Q) (hle : Nat.card Q ≤ p ^ 2) :
    IsMulCommutative Q := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := hQ.exists_card_eq
  have hc_le2 : c ≤ 2 := by
    by_contra hgt
    have hc3 : 3 ≤ c := by omega
    have hge : p ^ 3 ≤ p ^ c := Nat.pow_le_pow_right hp.pos hc3
    have hlt_sq : p ^ 2 < p ^ 3 := by
      rw [pow_succ p 2]
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      have := hp.two_le
      nlinarith
    omega
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · rw [pow_zero] at hc
    have hsub : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact ⟨⟨fun a b => hsub.elim _ _⟩⟩
  · rw [pow_one] at hc
    have : IsCyclic Q := isCyclic_of_prime_card hc
    exact inferInstance
  · let : MulAction Q (⊤ : Subgroup Q) :=
      { smul := fun g x => ⟨g * x.1 * g⁻¹, Subgroup.mem_top _⟩
        one_smul := fun x => Subtype.ext (by change (1 : Q) * x.1 * (1 : Q)⁻¹ = x.1; simp)
        mul_smul := fun g₁ g₂ x => Subtype.ext (by
          change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹; group) }
    have hmod : Nat.card (⊤ : Subgroup Q) ≡
        Nat.card (MulAction.fixedPoints Q (⊤ : Subgroup Q)) [MOD p] :=
      IsPGroup.card_modEq_card_fixedPoints hQ (⊤ : Subgroup Q)
    have htop_card : Nat.card (⊤ : Subgroup Q) = p ^ 2 := by
      rw [Nat.card_congr (Subgroup.topEquiv (G := Q)).toEquiv, hc]
    have hp_dvd_top : p ∣ Nat.card (⊤ : Subgroup Q) := by
      rw [htop_card, sq]; exact dvd_mul_right p p
    have hp_dvd_fix : p ∣ Nat.card (MulAction.fixedPoints Q (⊤ : Subgroup Q)) :=
      Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_dvd_top))
    have h1mem : (1 : (⊤ : Subgroup Q)) ∈ MulAction.fixedPoints Q (⊤ : Subgroup Q) :=
      fun g => Subtype.ext (by change g * (1 : Q) * g⁻¹ = 1; simp)
    have hfix_pos : 0 < Nat.card (MulAction.fixedPoints Q (⊤ : Subgroup Q)) := by
      have : Nonempty (MulAction.fixedPoints Q (⊤ : Subgroup Q)) := ⟨⟨1, h1mem⟩⟩
      exact Nat.card_pos
    let ιZ : MulAction.fixedPoints Q (⊤ : Subgroup Q) → Subgroup.center Q := fun x =>
      ⟨x.1.1, Subgroup.mem_center_iff.mpr fun g => by
        have hgx := congrArg (fun w : (⊤ : Subgroup Q) => w.1) (x.2 g)
        change g * x.1.1 * g⁻¹ = x.1.1 at hgx
        calc g * x.1.1 = (g * x.1.1 * g⁻¹) * g := by group
          _ = x.1.1 * g := by rw [hgx]⟩
    have hιZ_inj : Function.Injective ιZ := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Subgroup.center Q => (z : Q)) h))
    have hZ_ge_p : p ≤ Nat.card (Subgroup.center Q) :=
      (Nat.le_of_dvd hfix_pos hp_dvd_fix).trans (Nat.card_le_card_of_injective ιZ hιZ_inj)
    have hZ_lag := Subgroup.card_mul_index (Subgroup.center Q)
    rw [hc] at hZ_lag
    have hZ_dvd : Nat.card (Subgroup.center Q) ∣ p ^ 2 := ⟨_, hZ_lag.symm⟩
    have hZ_p : IsPGroup p (Subgroup.center Q) := hQ.to_subgroup (Subgroup.center Q)
    obtain ⟨dZ, hdZ⟩ := hZ_p.exists_card_eq
    have hdZ_ge1 : 1 ≤ dZ := by
      by_contra h0
      have hd0 : dZ = 0 := by omega
      rw [hdZ, hd0, pow_zero] at hZ_ge_p
      have := hp.two_le
      omega
    have hdZ_le2 : dZ ≤ 2 := by
      rw [hdZ] at hZ_dvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hZ_dvd
    have hQquot_cyc : IsCyclic (Q ⧸ Subgroup.center Q) := by
      rcases (by omega : dZ = 1 ∨ dZ = 2) with rfl | rfl
      · rw [hdZ, pow_one, sq] at hZ_lag
        have hidx_p : Nat.card (Q ⧸ Subgroup.center Q) = p := by
          rw [← Subgroup.index_eq_card]
          exact Nat.eq_of_mul_eq_mul_left hp.pos hZ_lag
        exact isCyclic_of_prime_card hidx_p
      · rw [hdZ] at hZ_lag
        have hidx_1 : Nat.card (Q ⧸ Subgroup.center Q) = 1 := by
          rw [← Subgroup.index_eq_card]
          have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
          have h1 : p ^ 2 * (Subgroup.center Q).index = p ^ 2 * 1 := by rw [mul_one, hZ_lag]
          exact Nat.eq_of_mul_eq_mul_left hp2_pos h1
        have hsub : Subsingleton (Q ⧸ Subgroup.center Q) :=
          Finite.card_le_one_iff_subsingleton.mp hidx_1.le
        exact ⟨⟨1, fun x => ⟨0, hsub.elim _ _⟩⟩⟩
    obtain ⟨q₀, hq₀⟩ := hQquot_cyc.exists_generator
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Q) q₀
    refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨ix, hix⟩ := hq₀ (QuotientGroup.mk' (Subgroup.center Q) x)
    obtain ⟨iy, hiy⟩ := hq₀ (QuotientGroup.mk' (Subgroup.center Q) y)
    have hzx_mem : (g₀ ^ ix)⁻¹ * x ∈ Subgroup.center Q := by
      have h1 : QuotientGroup.mk' (Subgroup.center Q) ((g₀ ^ ix)⁻¹ * x) = 1 := by
        dsimp only at hix
        rw [map_mul, map_inv, map_zpow, hix, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff _).mp h1
    have hzy_mem : (g₀ ^ iy)⁻¹ * y ∈ Subgroup.center Q := by
      have h1 : QuotientGroup.mk' (Subgroup.center Q) ((g₀ ^ iy)⁻¹ * y) = 1 := by
        dsimp only at hiy
        rw [map_mul, map_inv, map_zpow, hiy, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff _).mp h1
    set zx := (g₀ ^ ix)⁻¹ * x
    set zy := (g₀ ^ iy)⁻¹ * y
    have hx_eq : x = g₀ ^ ix * zx := by dsimp only [zx]; group
    have hy_eq : y = g₀ ^ iy * zy := by dsimp only [zy]; group
    have hzx_comm : ∀ u : Q, u * zx = zx * u := Subgroup.mem_center_iff.mp hzx_mem
    have hzy_comm : ∀ u : Q, u * zy = zy * u := Subgroup.mem_center_iff.mp hzy_mem
    have hg_comm : g₀ ^ ix * g₀ ^ iy = g₀ ^ iy * g₀ ^ ix := by
      rw [← zpow_add, ← zpow_add, add_comm]
    calc x * y = g₀ ^ ix * (zx * g₀ ^ iy) * zy := by rw [hx_eq, hy_eq]; simp only [mul_assoc]
      _ = g₀ ^ ix * (g₀ ^ iy * zx) * zy := by rw [← hzx_comm (g₀ ^ iy)]
      _ = (g₀ ^ ix * g₀ ^ iy) * (zx * zy) := by simp only [mul_assoc]
      _ = (g₀ ^ iy * g₀ ^ ix) * (zy * zx) := by rw [hg_comm, hzy_comm zx]
      _ = g₀ ^ iy * (g₀ ^ ix * zy) * zx := by simp only [mul_assoc]
      _ = g₀ ^ iy * (zy * g₀ ^ ix) * zx := by rw [hzy_comm (g₀ ^ ix)]
      _ = y * x := by rw [hx_eq, hy_eq]; simp only [mul_assoc]

/-- **Classification of `gaussFun G < 3` (Rey Sanchez Problem 7.2) for finite supersolvable
groups whose odd part of `|G|` is cube-free:**
if `G` is supersolvable and `p ^ 3 ∤ |G|` for every odd prime `p` (`2`-power factors of `|G|`
unrestricted), then `gaussFun G < 3 ↔ IsBelowThreeGroup G`. -/
theorem supersolvable_cubeFreeOdd_gaussFun_lt_three_iff {G : Type*} [Group G] [Fintype G]
    (hG : IsSupersolvable G)
    (hCubeFree : ∀ p : ℕ, p.Prime → Odd p → ¬ p ^ 3 ∣ Fintype.card G) :
    gaussFun G < 3 ↔ IsBelowThreeGroup G := by
  classical
  refine supersolvable_abelianOddSylow_gaussFun_lt_three_iff hG ?_
  intro p hp hodd Q
  obtain ⟨c, hc⟩ := Q.2.exists_card_eq
  have hdvd : p ^ c ∣ Fintype.card G := by
    rw [← hc, ← Nat.card_eq_fintype_card (α := G)]
    exact Subgroup.card_subgroup_dvd_card (Q : Subgroup G)
  have hc_le2 : c ≤ 2 := by
    by_contra hgt
    have hc3 : 3 ≤ c := by omega
    exact hCubeFree p hp.out hodd (dvd_trans (Nat.pow_dvd_pow p hc3) hdvd)
  have hle_sq : Nat.card (Q : Subgroup G) ≤ p ^ 2 := by
    rw [hc]
    exact Nat.pow_le_pow_right hp.out.pos hc_le2
  exact isMulCommutative_of_pgroup_card_le_sq hp.out Q.2 hle_sq

end GaussGroupFunction
