import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import TruthMines.PropertyD.Defs

/-!
# Problem 7.3: Direct Products of Non-Abelian Simple Groups, Central Extensions, and Quasisimple Groups

This module addresses the concrete group classes highlighted in Problem 7.3 of Angsuman Das,
*Finite groups with no two normal subgroups of the same order*, arXiv:2611.36043v1 (2026):

1. **Direct products of finite non-abelian simple groups (`hasPropertyD_pi_nonabelian_simple_iff`)**:
   Every normal subgroup of `∏ i, S i` is a coordinate subproduct `coordSubgroup I` (following the
   classical commutator projection argument, cf. Miller 1975), so `∏ i, S i` has property `D` if
   and only if the subset-product map `I ↦ ∏ i ∈ I, Nat.card (S i)` is injective on `Finset ι`.
2. **Infinite family with pairwise distinct factor orders failing property `D`
   (`alternating_triple_not_hasPropertyD`)**:
   For every `m ≥ 5`, setting `N = m! / 2`, the alternating groups `A_m`, `A_{N-1}`, `A_N` are
   finite non-abelian simple groups with strictly increasing (hence pairwise distinct) orders,
   yet `|A_m| * |A_{N-1}| = |A_N|`, so `A_m × A_{N-1} × A_N` fails property `D` (smallest member
   in this family: `A_5 × A_59 × A_60`).
3. **Central extensions of direct products of finite non-abelian simple groups
   (`hasPropertyD_central_ext_pi_simple_iff`)**:
   For any finite group `G` with `G / Z(G) ≃* ∏ i, S i` (`S i` finite non-abelian simple, no
   assumption `G = G'` needed), every normal subgroup has the unique form `E_I ⊔ C` with
   `E_I ⊓ Z(G) ≤ C ≤ Z(G)` and order `|C| * ∏_{i ∈ I} |S_i|`, giving an exact arithmetic
   characterization of property `D`.
4. **Quasisimple perfect groups (`hasPropertyD_quasisimple_iff`)**:
   A finite perfect group `G` (`commutator G = ⊤`) with simple central quotient `G / Z(G)` has
   property `D` if and only if `Z(G)` is cyclic.

Honest scope: general non-semisimple perfect groups (for example the centerless order-960 perfect
group `𝔽₄² ⋊ SL₂(𝔽₄)`, which has property `D` and a nontrivial abelian minimal normal subgroup)
remain outside these classes and are left as an open frontier question.
-/

set_option autoImplicit false

namespace TruthMines.PropertyD

section DirectProductsOfSimple

variable {ι : Type*}
variable {S : ι → Type*} [∀ i, Group (S i)]

/-- Coordinate subproduct `{x : ∀ i, S i | ∀ i ∉ I, x i = 1}` supported on `I : Finset ι`. -/
def coordSubgroup (I : Finset ι) : Subgroup (∀ i, S i) where
  carrier := {x | ∀ i, i ∉ I → x i = 1}
  one_mem' _ _ := rfl
  mul_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  inv_mem' {x} hx i hi := by simp [hx i hi]

theorem coordSubgroup_normal (I : Finset ι) : (coordSubgroup (S := S) I).Normal :=
  ⟨fun x hx g i hi => by simp [hx i hi]⟩

theorem coordSubgroup_card [DecidableEq ι] [∀ i, Finite (S i)] (I : Finset ι) :
    Nat.card (coordSubgroup (S := S) I) = ∏ i ∈ I, Nat.card (S i) := by
  let e : coordSubgroup (S := S) I ≃ (∀ i : I, S i.1) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun f =>
        ⟨fun i => if h : i ∈ I then f ⟨i, h⟩ else 1,
         fun i hi => by simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i ∈ I
        · simp [h]
        · simp [h, hx i h]
      right_inv := fun f => by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_coe_sort I (fun i => Nat.card (S i))

theorem coordSubgroup_injective [DecidableEq ι] (hnt : ∀ i, Nontrivial (S i)) :
    Function.Injective (coordSubgroup (S := S)) := by
  intro I₁ I₂ heq
  ext i
  constructor
  · intro hi1
    by_contra hi2
    obtain ⟨s, hs⟩ := exists_ne (1 : S i)
    have hmem1 : Pi.mulSingle i s ∈ coordSubgroup (S := S) I₁ := by
      intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hi1)
      simp [Pi.mulSingle_eq_of_ne hji]
    have hmem2 : Pi.mulSingle i s ∈ coordSubgroup (S := S) I₂ := heq ▸ hmem1
    have h1 := hmem2 i hi2
    simp at h1
    exact hs h1
  · intro hi2
    by_contra hi1
    obtain ⟨s, hs⟩ := exists_ne (1 : S i)
    have hmem2 : Pi.mulSingle i s ∈ coordSubgroup (S := S) I₂ := by
      intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hi2)
      simp [Pi.mulSingle_eq_of_ne hji]
    have hmem1 : Pi.mulSingle i s ∈ coordSubgroup (S := S) I₁ := heq.symm ▸ hmem2
    have h1 := hmem1 i hi1
    simp at h1
    exact hs h1

/-- A non-abelian simple group has trivial center. -/
theorem center_eq_bot_of_nonabelian_simple {G : Type*} [Group G]
    (hsimple : IsSimpleGroup G) (hnonab : ¬ IsMulCommutative G) :
    Subgroup.center G = ⊥ := by
  rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with h | h
  · exact h
  · exfalso
    apply hnonab
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center G := h ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp ha b).symm

/-- Every normal subgroup of a finite direct product of non-abelian simple groups is a coordinate
subproduct `coordSubgroup I`. -/
theorem normal_eq_coordSubgroup_of_pi_nonabelian_simple [Fintype ι] [DecidableEq ι]
    (hsimple : ∀ i, IsSimpleGroup (S i))
    (hnonab : ∀ i, ¬ IsMulCommutative (S i))
    (N : Subgroup (∀ i, S i)) (hN : N.Normal) :
    ∃ I : Finset ι, N = coordSubgroup I := by
  classical
  let I : Finset ι := Finset.univ.filter (fun i => ∃ x ∈ N, x i ≠ 1)
  refine ⟨I, le_antisymm ?_ ?_⟩
  · intro x hx i hi
    by_contra hxi
    apply hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, x, hx, hxi⟩
  · have hsingle : ∀ i ∈ I, ∀ s : S i, Pi.mulSingle i s ∈ N := by
      intro i hi
      have hxi_ex : ∃ x ∈ N, x i ≠ 1 := (Finset.mem_filter.mp hi).2
      obtain ⟨x, hxN, hxi⟩ := hxi_ex
      have hZbot : Subgroup.center (S i) = ⊥ :=
        center_eq_bot_of_nonabelian_simple (hsimple i) (hnonab i)
      have hx_notZ : x i ∉ Subgroup.center (S i) := by
        rw [hZbot, Subgroup.mem_bot]
        exact hxi
      rw [Subgroup.mem_center_iff] at hx_notZ
      push Not at hx_notZ
      obtain ⟨y, hy⟩ := hx_notZ
      let emb : S i →* (∀ j, S j) := MonoidHom.mulSingle S i
      let K : Subgroup (S i) := N.comap emb
      have hKnorm : K.Normal := normal_comap emb hN
      have hKne : K ≠ ⊥ := by
        intro hbot
        let c : ∀ j, S j := (emb y * x * (emb y)⁻¹) * x⁻¹
        have hcN : c ∈ N := N.mul_mem (hN.conj_mem x hxN (emb y)) (N.inv_mem hxN)
        have hc_eq : c = emb (y * x i * y⁻¹ * (x i)⁻¹) := by
          funext j
          by_cases hji : j = i
          · subst hji
            simp [c, emb]
          · simp [c, emb, Pi.mulSingle_eq_of_ne hji]
        have hmemK : y * x i * y⁻¹ * (x i)⁻¹ ∈ K := by
          change emb (y * x i * y⁻¹ * (x i)⁻¹) ∈ N
          rw [← hc_eq]
          exact hcN
        rw [hbot, Subgroup.mem_bot] at hmemK
        apply hy
        have h1 := congrArg (· * (x i * y)) hmemK
        simpa [mul_assoc] using h1
      have hKtop : K = ⊤ :=
        ((hsimple i).eq_bot_or_eq_top_of_normal K hKnorm).resolve_left hKne
      intro s
      have hsK : s ∈ K := hKtop ▸ Subgroup.mem_top s
      exact hsK
    intro x hx
    have hprod : ∀ J : Finset ι, (∀ i ∈ J, Pi.mulSingle i (x i) ∈ N) →
        (fun j => if j ∈ J then x j else 1) ∈ N := by
      intro J
      induction J using Finset.induction_on with
      | empty =>
        intro _
        exact N.one_mem
      | @insert a t hat ih =>
        intro hJ
        have haN : Pi.mulSingle a (x a) ∈ N := hJ a (Finset.mem_insert_self a t)
        have htN : (fun j => if j ∈ t then x j else 1) ∈ N :=
          ih fun i hi => hJ i (Finset.mem_insert_of_mem hi)
        have hmul : (Pi.mulSingle a (x a)) * (fun j => if j ∈ t then x j else 1) =
            (fun j => if j ∈ insert a t then x j else 1) := by
          funext j
          by_cases hja : j = a
          · subst hja
            simp [hat]
          · simp [hja]
        rw [← hmul]
        exact N.mul_mem haN htN
    have hxeq : x = (fun j => if j ∈ I then x j else 1) := by
      funext j
      by_cases hj : j ∈ I
      · simp [hj]
      · simp [hj, hx j hj]
    rw [hxeq]
    exact hprod I fun i hi => hsingle i hi (x i)

/-- **Exact characterization for Problem 7.3 (direct products of non-abelian simple groups)**:
a finite direct product `∏ i, S i` of finite non-abelian simple groups has property `D` if and
only if the `2 ^ |ι|` subset products `I ↦ ∏ i ∈ I, |S i|` are pairwise distinct. -/
theorem hasPropertyD_pi_nonabelian_simple_iff [Fintype ι] [DecidableEq ι] [∀ i, Finite (S i)]
    (hsimple : ∀ i, IsSimpleGroup (S i))
    (hnonab : ∀ i, ¬ IsMulCommutative (S i)) :
    HasPropertyD (∀ i, S i) ↔
      Function.Injective (fun I : Finset ι => ∏ i ∈ I, Nat.card (S i)) := by
  have hnt : ∀ i, Nontrivial (S i) := fun i => (hsimple i).toNontrivial
  constructor
  · intro hD I₁ I₂ hprod
    dsimp only at hprod
    have hcard : Nat.card (coordSubgroup (S := S) I₁) = Nat.card (coordSubgroup (S := S) I₂) := by
      rw [coordSubgroup_card, coordSubgroup_card, hprod]
    have heq := hD _ _ (coordSubgroup_normal I₁) (coordSubgroup_normal I₂) hcard
    exact coordSubgroup_injective hnt heq
  · intro hinj N₁ N₂ hN₁ hN₂ hcard
    obtain ⟨I₁, rfl⟩ := normal_eq_coordSubgroup_of_pi_nonabelian_simple hsimple hnonab N₁ hN₁
    obtain ⟨I₂, rfl⟩ := normal_eq_coordSubgroup_of_pi_nonabelian_simple hsimple hnonab N₂ hN₂
    rw [coordSubgroup_card, coordSubgroup_card] at hcard
    rw [hinj hcard]

end DirectProductsOfSimple

section AlternatingTripleObstruction

private theorem factorial_ge_24_mul {m : ℕ} (hm : 5 ≤ m) : 24 * m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    nlinarith

private theorem two_dvd_factorial {n : ℕ} (hn : 2 ≤ n) : 2 ∣ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    exact dvd_mul_of_dvd_right ih (k + 1)

/-- The three alternating groups `A_m, A_{N-1}, A_N` where `N = m! / 2`. -/
def altTriple (m : ℕ) : Fin 3 → Type
  | 0 => alternatingGroup (Fin m)
  | 1 => alternatingGroup (Fin (m.factorial / 2 - 1))
  | 2 => alternatingGroup (Fin (m.factorial / 2))

instance altTripleGroup (m : ℕ) : ∀ i : Fin 3, Group (altTriple m i)
  | 0 => inferInstanceAs (Group (alternatingGroup (Fin m)))
  | 1 => inferInstanceAs (Group (alternatingGroup (Fin (m.factorial / 2 - 1))))
  | 2 => inferInstanceAs (Group (alternatingGroup (Fin (m.factorial / 2))))

instance altTripleFinite (m : ℕ) : ∀ i : Fin 3, Finite (altTriple m i)
  | 0 => inferInstanceAs (Finite (alternatingGroup (Fin m)))
  | 1 => inferInstanceAs (Finite (alternatingGroup (Fin (m.factorial / 2 - 1))))
  | 2 => inferInstanceAs (Finite (alternatingGroup (Fin (m.factorial / 2))))

/-- **Infinite family showing pairwise distinct factor orders do not suffice for Problem 7.3**:
for every `m ≥ 5`, setting `N = m! / 2`, the three alternating groups `A_m`, `A_{N-1}`, `A_N` are
finite non-abelian simple groups with pairwise distinct orders (`|A_m| < |A_{N-1}| < |A_N|`), yet
`|A_m| * |A_{N-1}| = |A_N|`, so `A_m × A_{N-1} × A_N` fails property `D`. -/
theorem alternating_triple_not_hasPropertyD {m : ℕ} (hm : 5 ≤ m) :
    (∀ i : Fin 3, IsSimpleGroup (altTriple m i) ∧ ¬ IsMulCommutative (altTriple m i)) ∧
    Function.Injective (fun i : Fin 3 => Nat.card (altTriple m i)) ∧
    ¬ HasPropertyD (∀ i : Fin 3, altTriple m i) := by
  let N := m.factorial / 2
  have h24 : 24 * m ≤ m.factorial := factorial_ge_24_mul hm
  have hN_ge : 12 * m ≤ N := by omega
  have h5_N1 : 5 ≤ N - 1 := by omega
  have h5_N : 5 ≤ N := by omega
  have hcard_alt : ∀ k : ℕ, 5 ≤ k → Nat.card (alternatingGroup (Fin k)) = k.factorial / 2 := by
    intro k hk
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have h2mul : 2 * Nat.card (alternatingGroup (Fin k)) = k.factorial := by
      have hidx : (alternatingGroup (Fin k)).index = 2 := alternatingGroup.index_eq_two
      have hlag : (alternatingGroup (Fin k)).index * Nat.card (alternatingGroup (Fin k)) =
          Nat.card (Equiv.Perm (Fin k)) := Subgroup.index_mul_card _
      rw [hidx, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin k)), Fintype.card_perm,
        Fintype.card_fin] at hlag
      exact hlag
    exact Nat.eq_div_of_mul_eq_left two_ne_zero (mul_comm 2 _ ▸ h2mul)
  have hprops : ∀ i : Fin 3,
      IsSimpleGroup (altTriple m i) ∧ ¬ IsMulCommutative (altTriple m i)
    | 0 => by
      refine ⟨alternatingGroup.isSimpleGroup (α := Fin m) (by rw [Nat.card_fin]; exact hm), ?_⟩
      change ¬ IsMulCommutative (alternatingGroup (Fin m))
      rw [alternatingGroup.isMulCommutative_iff_card_le_three, Nat.card_fin]
      omega
    | 1 => by
      refine ⟨alternatingGroup.isSimpleGroup (α := Fin (N - 1))
        (by rw [Nat.card_fin]; exact h5_N1), ?_⟩
      change ¬ IsMulCommutative (alternatingGroup (Fin (N - 1)))
      rw [alternatingGroup.isMulCommutative_iff_card_le_three, Nat.card_fin]
      omega
    | 2 => by
      refine ⟨alternatingGroup.isSimpleGroup (α := Fin N)
        (by rw [Nat.card_fin]; exact h5_N), ?_⟩
      change ¬ IsMulCommutative (alternatingGroup (Fin N))
      rw [alternatingGroup.isMulCommutative_iff_card_le_three, Nat.card_fin]
      omega
  have hc0 : Nat.card (altTriple m 0) = N := hcard_alt m hm
  have hc1 : Nat.card (altTriple m 1) = (N - 1).factorial / 2 := hcard_alt (N - 1) h5_N1
  have hc2 : Nat.card (altTriple m 2) = N.factorial / 2 := hcard_alt N h5_N
  have hprod_eq : Nat.card (altTriple m 0) * Nat.card (altTriple m 1) = Nat.card (altTriple m 2) := by
    rw [hc0, hc1, hc2]
    have hfac : N.factorial = N * (N - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
    have h2 : 2 ∣ (N - 1).factorial := two_dvd_factorial (by omega)
    rw [hfac, Nat.mul_div_assoc N h2]
  have hlt01 : Nat.card (altTriple m 0) < Nat.card (altTriple m 1) := by
    rw [hc0, hc1]
    have h1 := factorial_ge_24_mul h5_N1
    omega
  have hlt12 : Nat.card (altTriple m 1) < Nat.card (altTriple m 2) := by
    rw [← hprod_eq, hc0]
    have hc1_pos : 0 < Nat.card (altTriple m 1) := Nat.card_pos
    nlinarith
  have hlt02 : Nat.card (altTriple m 0) < Nat.card (altTriple m 2) := lt_trans hlt01 hlt12
  have hinj_ord : Function.Injective (fun i : Fin 3 => Nat.card (altTriple m i)) := by
    intro i j hij
    dsimp only at hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hlt01.ne
    · exact absurd hij hlt02.ne
    · exact absurd hij.symm hlt01.ne
    · rfl
    · exact absurd hij hlt12.ne
    · exact absurd hij.symm hlt02.ne
    · exact absurd hij.symm hlt12.ne
    · rfl
  have hnotD : ¬ HasPropertyD (∀ i : Fin 3, altTriple m i) := by
    rw [hasPropertyD_pi_nonabelian_simple_iff (fun i => (hprops i).1) (fun i => (hprops i).2)]
    intro hinj
    have hcol : ∏ i ∈ ({0, 1} : Finset (Fin 3)), Nat.card (altTriple m i) =
        ∏ i ∈ ({2} : Finset (Fin 3)), Nat.card (altTriple m i) := by
      simp [hprod_eq]
    have heq := hinj hcol
    have h0 : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := heq ▸ by simp
    simp at h0
  exact ⟨hprops, hinj_ord, hnotD⟩

/-- Concrete minimal instance of the alternating family: `A₅ × A₅₉ × A₆₀` fails property `D`
despite having pairwise distinct non-abelian simple factor orders. -/
theorem alternating_5_59_60_not_hasPropertyD :
    ¬ HasPropertyD (∀ i : Fin 3, altTriple 5 i) :=
  (alternating_triple_not_hasPropertyD (m := 5) le_rfl).2.2

end AlternatingTripleObstruction

section CentralExtensionsAndQuasisimple

/-- Helper: a direct product of non-abelian simple groups is perfect (`commutator = ⊤`). -/
theorem commutator_eq_top_of_pi_nonabelian_simple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Group (S i)]
    (hsimple : ∀ i, IsSimpleGroup (S i))
    (hnonab : ∀ i, ¬ IsMulCommutative (S i)) :
    commutator (∀ i, S i) = ⊤ := by
  have hnorm : (commutator (∀ i, S i)).Normal := inferInstance
  obtain ⟨I, hI⟩ := normal_eq_coordSubgroup_of_pi_nonabelian_simple hsimple hnonab _ hnorm
  rw [hI]
  ext x
  simp only [Subgroup.mem_top, iff_true]
  intro i hi
  exfalso
  have hne : ∃ a b : S i, a * b ≠ b * a := by
    by_contra hall
    push Not at hall
    exact hnonab i ⟨⟨hall⟩⟩
  obtain ⟨a, b, hab⟩ := hne
  let ea : ∀ j, S j := Pi.mulSingle i a
  let eb : ∀ j, S j := Pi.mulSingle i b
  have hcomm_mem : ea * eb * ea⁻¹ * eb⁻¹ ∈ commutator (∀ j, S j) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top ea) (Subgroup.mem_top eb)
  rw [hI] at hcomm_mem
  have h1 := hcomm_mem i hi
  simp only [Pi.mul_apply, Pi.inv_apply, ea, eb, Pi.mulSingle_eq_same] at h1
  apply hab
  have h2 := congrArg (· * (b * a)) h1
  simpa [mul_assoc] using h2

private theorem mem_sup_center {G : Type*} [Group G] {A C : Subgroup G}
    (hC : C ≤ Subgroup.center G) {x : G} :
    x ∈ A ⊔ C ↔ ∃ a ∈ A, ∃ c ∈ C, x = a * c := by
  have hCnorm : C.Normal := ⟨fun c hc g => by
    have hcomm := Subgroup.mem_center_iff.mp (hC hc) g
    rw [hcomm, mul_inv_cancel_right]
    exact hc⟩
  rw [← SetLike.mem_coe, Subgroup.mul_normal A C]
  constructor
  · rintro ⟨a, ha, c, hc, rfl⟩
    exact ⟨a, ha, c, hc, rfl⟩
  · rintro ⟨a, ha, c, hc, rfl⟩
    exact ⟨a, ha, c, hc, rfl⟩

/-- **Exact characterization for central extensions of direct products of non-abelian simple groups**
(generalizing both direct products and quasisimple groups, with no perfection assumption on `G`):
if `e : G ⧸ Subgroup.center G ≃* ∀ i, S i` with `S i` finite non-abelian simple, then defining
`G_I` as the preimage of `coordSubgroup I` and `E_I = ⁅G_I, G_I⁆`, the normal subgroups of `G`
are in bijection with pairs `(I, C)` where `I : Finset ι` and `E_I ⊓ Z(G) ≤ C ≤ Z(G)`, via
`(I, C) ↦ E_I ⊔ C` of order `Nat.card C * ∏ i ∈ I, Nat.card (S i)`. -/
theorem hasPropertyD_central_ext_pi_simple_iff {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Group (S i)] [∀ i, Finite (S i)]
    (hsimple : ∀ i, IsSimpleGroup (S i))
    (hnonab : ∀ i, ¬ IsMulCommutative (S i))
    (e : G ⧸ Subgroup.center G ≃* ∀ i, S i) :
    let π : G →* ∀ i, S i := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center G))
    let G_of : Finset ι → Subgroup G := fun I => (coordSubgroup I).comap π
    let E_of : Finset ι → Subgroup G := fun I => ⁅G_of I, G_of I⁆
    HasPropertyD G ↔
      ∀ (I₁ I₂ : Finset ι) (C₁ C₂ : Subgroup G),
        E_of I₁ ⊓ Subgroup.center G ≤ C₁ → C₁ ≤ Subgroup.center G →
        E_of I₂ ⊓ Subgroup.center G ≤ C₂ → C₂ ≤ Subgroup.center G →
        Nat.card C₁ * ∏ i ∈ I₁, Nat.card (S i) = Nat.card C₂ * ∏ i ∈ I₂, Nat.card (S i) →
        I₁ = I₂ ∧ C₁ = C₂ := by
  intro π G_of E_of
  have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hπ_ker : π.ker = Subgroup.center G := by
    ext x
    change e (QuotientGroup.mk' (Subgroup.center G) x) = 1 ↔ x ∈ Subgroup.center G
    rw [map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff x
  have hπ_eq_one : ∀ x : G, π x = 1 ↔ x ∈ Subgroup.center G := fun x => by
    rw [← MonoidHom.mem_ker, hπ_ker]
  have hnt : ∀ i, Nontrivial (S i) := fun i => (hsimple i).toNontrivial
  have hcard_split : ∀ N : Subgroup G,
      Nat.card N = Nat.card (N ⊓ Subgroup.center G : Subgroup G) * Nat.card (N.map π) := by
    intro N
    let f : N →* N.map π :=
      { toFun := fun x => ⟨π x.1, Subgroup.mem_map_of_mem π x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hker : Nat.card f.ker = Nat.card (N ⊓ Subgroup.center G : Subgroup G) :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.1.2, (hπ_eq_one x.1.1).mp (congrArg Subtype.val x.2)⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext ((hπ_eq_one y.1).mpr y.2.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hquot : Nat.card (N ⧸ f.ker) = Nat.card (N.map π) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [hquot, hker, mul_comm] at hlag
    exact hlag
  have hE_norm : ∀ I : Finset ι, (E_of I).Normal := by
    intro I
    have hGI_norm : (G_of I).Normal := normal_comap π (coordSubgroup_normal I)
    exact Subgroup.commutator_normal (G_of I) (G_of I)
  have hE_map : ∀ I : Finset ι, (E_of I).map π = coordSubgroup I := by
    intro I
    have hGI_map : (G_of I).map π = coordSubgroup I :=
      Subgroup.map_comap_eq_self_of_surjective hπ_surj _
    rw [show E_of I = ⁅G_of I, G_of I⁆ from rfl, Subgroup.map_commutator, hGI_map]
    let eI : (∀ i : I, S i.1) ≃* coordSubgroup (S := S) I :=
      { toFun := fun f =>
          ⟨fun i => if h : i ∈ I then f ⟨i, h⟩ else 1, fun i hi => by simp [hi]⟩
        invFun := fun x i => x.1 i.1
        left_inv := fun f => by funext ⟨i, hi⟩; simp [hi]
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; funext i
          by_cases h : i ∈ I
          · simp [h]
          · simp [h, (hx i h).symm]
        map_mul' := fun f g => by
          apply Subtype.ext; funext i
          by_cases h : i ∈ I <;> simp [h] }
    have hperf : commutator (∀ i : I, S i.1) = ⊤ :=
      commutator_eq_top_of_pi_nonabelian_simple (fun i => hsimple i.1) (fun i => hnonab i.1)
    refine le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb =>
      (coordSubgroup I).mul_mem ((coordSubgroup I).mul_mem ((coordSubgroup I).mul_mem ha hb)
        ((coordSubgroup I).inv_mem ha)) ((coordSubgroup I).inv_mem hb)) ?_
    intro x hx
    have hmem : eI.symm ⟨x, hx⟩ ∈ commutator (∀ i : I, S i.1) := hperf ▸ Subgroup.mem_top _
    have hmap_comm : (commutator (∀ i : I, S i.1)).map
        ((coordSubgroup I).subtype.comp eI.toMonoidHom) ≤
        ⁅coordSubgroup (S := S) I, coordSubgroup (S := S) I⁆ := by
      rw [show commutator (∀ i : I, S i.1) = ⁅⊤, ⊤⁆ from rfl, Subgroup.map_commutator]
      refine Subgroup.commutator_mono ?_ ?_ <;>
        · rintro _ ⟨f, _, rfl⟩
          exact (eI f).2
    have hmem' : x ∈ (commutator (∀ i : I, S i.1)).map
        ((coordSubgroup I).subtype.comp eI.toMonoidHom) :=
      ⟨eI.symm ⟨x, hx⟩, hmem, by
        change (eI (eI.symm ⟨x, hx⟩)).1 = x
        simp⟩
    exact hmap_comm hmem'
  have hpair_props : ∀ (I : Finset ι) (C : Subgroup G),
      E_of I ⊓ Subgroup.center G ≤ C → C ≤ Subgroup.center G →
      (E_of I ⊔ C).Normal ∧
      (E_of I ⊔ C).map π = coordSubgroup I ∧
      (E_of I ⊔ C) ⊓ Subgroup.center G = C ∧
      Nat.card (E_of I ⊔ C : Subgroup G) = Nat.card C * ∏ i ∈ I, Nat.card (S i) := by
    intro I C hEC hCZ
    have hCnorm : C.Normal := ⟨fun c hc g => by
      rw [Subgroup.mem_center_iff.mp (hCZ hc) g, mul_inv_cancel_right]
      exact hc⟩
    have hsup_norm : (E_of I ⊔ C).Normal := Subgroup.sup_normal (E_of I) C
    have hC_map : C.map π = ⊥ := by
      ext y
      simp only [Subgroup.mem_map, Subgroup.mem_bot]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact (hπ_eq_one c).mpr (hCZ hc)
      · rintro rfl
        exact ⟨1, C.one_mem, map_one π⟩
    have hsup_map : (E_of I ⊔ C).map π = coordSubgroup I := by
      rw [Subgroup.map_sup, hE_map I, hC_map, sup_bot_eq]
    have hsup_inf : (E_of I ⊔ C) ⊓ Subgroup.center G = C := by
      refine le_antisymm ?_ (le_inf le_sup_right hCZ)
      rintro x ⟨hx_sup, hxZ⟩
      obtain ⟨a, haE, c, hcC, rfl⟩ := (mem_sup_center hCZ).mp hx_sup
      have haZ : a ∈ Subgroup.center G := by
        have : a = (a * c) * c⁻¹ := by simp
        rw [this]
        exact (Subgroup.center G).mul_mem hxZ ((Subgroup.center G).inv_mem (hCZ hcC))
      have haC : a ∈ C := hEC ⟨haE, haZ⟩
      exact C.mul_mem haC hcC
    have hsup_card : Nat.card (E_of I ⊔ C : Subgroup G) = Nat.card C * ∏ i ∈ I, Nat.card (S i) := by
      rw [hcard_split (E_of I ⊔ C), hsup_inf, hsup_map, coordSubgroup_card]
    exact ⟨hsup_norm, hsup_map, hsup_inf, hsup_card⟩
  have hnorm_decomp : ∀ N : Subgroup G, N.Normal →
      ∃ (I : Finset ι) (C : Subgroup G),
        E_of I ⊓ Subgroup.center G ≤ C ∧ C ≤ Subgroup.center G ∧
        N = E_of I ⊔ C ∧
        Nat.card N = Nat.card C * ∏ i ∈ I, Nat.card (S i) := by
    intro N hN
    have hNmap_norm : (N.map π).Normal := normal_map_of_surjective hπ_surj hN
    obtain ⟨I, hI⟩ :=
      normal_eq_coordSubgroup_of_pi_nonabelian_simple hsimple hnonab (N.map π) hNmap_norm
    let C := N ⊓ Subgroup.center G
    have hE_le_N : E_of I ≤ N := by
      rw [show E_of I = ⁅G_of I, G_of I⁆ from rfl, Subgroup.commutator_le]
      intro x hx y hy
      have hx_im : π x ∈ N.map π := hI ▸ hx
      have hy_im : π y ∈ N.map π := hI ▸ hy
      obtain ⟨nx, hnxN, hπnx⟩ := hx_im
      obtain ⟨ny, hnyN, hπny⟩ := hy_im
      have hzx : nx⁻¹ * x ∈ Subgroup.center G := by
        rw [← hπ_eq_one, map_mul, map_inv, hπnx, inv_mul_cancel]
      let πN := QuotientGroup.mk' N
      have hπnx1 : πN nx = 1 := (QuotientGroup.eq_one_iff nx).mpr hnxN
      have hπny1 : πN ny = 1 := (QuotientGroup.eq_one_iff ny).mpr hnyN
      have hπNx : πN x = πN (nx⁻¹ * x) := by
        rw [map_mul, map_inv, hπnx1, inv_one, one_mul]
      have hπNy : πN y = πN (ny⁻¹ * y) := by
        rw [map_mul, map_inv, hπny1, inv_one, one_mul]
      have hcommZ : (nx⁻¹ * x) * (ny⁻¹ * y) = (ny⁻¹ * y) * (nx⁻¹ * x) :=
        (Subgroup.mem_center_iff.mp hzx (ny⁻¹ * y)).symm
      have hπNcomm : πN (x * y * x⁻¹ * y⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hπNx, hπNy,
          ← map_mul, hcommZ, map_mul]
        set a := πN (ny⁻¹ * y)
        set b := πN (nx⁻¹ * x)
        calc
          a * b * b⁻¹ * a⁻¹ = a * (b * b⁻¹) * a⁻¹ := by rw [mul_assoc a b b⁻¹]
          _ = a * 1 * a⁻¹ := by rw [mul_inv_cancel]
          _ = 1 := by rw [mul_one, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff _).mp hπNcomm
    have hEC : E_of I ⊓ Subgroup.center G ≤ C := inf_le_inf_right _ hE_le_N
    have hCZ : C ≤ Subgroup.center G := inf_le_right
    have hle : E_of I ⊔ C ≤ N := sup_le hE_le_N inf_le_left
    obtain ⟨_, _, _, hcard_sup⟩ := hpair_props I C hEC hCZ
    have hcard_N : Nat.card N = Nat.card C * ∏ i ∈ I, Nat.card (S i) := by
      rw [hcard_split N, hI, coordSubgroup_card]
    have hEq : E_of I ⊔ C = N :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_sup, hcard_N])
    exact ⟨I, C, hEC, hCZ, hEq.symm, hcard_N⟩
  constructor
  · intro hD I₁ I₂ C₁ C₂ hEC₁ hCZ₁ hEC₂ hCZ₂ hcard_eq
    obtain ⟨hN₁, hmap₁, hinf₁, hcard₁⟩ := hpair_props I₁ C₁ hEC₁ hCZ₁
    obtain ⟨hN₂, hmap₂, hinf₂, hcard₂⟩ := hpair_props I₂ C₂ hEC₂ hCZ₂
    have hsup_eq : E_of I₁ ⊔ C₁ = E_of I₂ ⊔ C₂ :=
      hD _ _ hN₁ hN₂ (by rw [hcard₁, hcard₂, hcard_eq])
    have hI_eq : I₁ = I₂ :=
      coordSubgroup_injective hnt (by rw [← hmap₁, ← hmap₂, hsup_eq])
    have hC_eq : C₁ = C₂ := by
      rw [← hinf₁, ← hinf₂, hsup_eq]
    exact ⟨hI_eq, hC_eq⟩
  · intro hinj N₁ N₂ hN₁ hN₂ hcard
    obtain ⟨I₁, C₁, hEC₁, hCZ₁, rfl, hcard₁⟩ := hnorm_decomp N₁ hN₁
    obtain ⟨I₂, C₂, hEC₂, hCZ₂, rfl, hcard₂⟩ := hnorm_decomp N₂ hN₂
    rw [hcard₁, hcard₂] at hcard
    obtain ⟨rfl, rfl⟩ := hinj I₁ I₂ C₁ C₂ hEC₁ hCZ₁ hEC₂ hCZ₂ hcard
    rfl

/-- **Exact characterization for finite quasisimple perfect groups (Problem 7.3)**:
a finite perfect group `G` (`commutator G = ⊤`) whose central quotient `G ⧸ Z(G)` is simple has
property `D` if and only if `Z(G)` is cyclic. -/
theorem hasPropertyD_quasisimple_iff {G : Type*} [Group G] [Finite G]
    (hperf : commutator G = ⊤) (hsimple : IsSimpleGroup (G ⧸ Subgroup.center G)) :
    HasPropertyD G ↔ IsCyclic (Subgroup.center G) := by
  constructor
  · exact isCyclic_center_of_hasPropertyD
  · intro hcyc N₁ N₂ hN₁ hN₂ hcard
    have hle_center : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ Subgroup.center G := by
      intro N hN hNtop
      let π := QuotientGroup.mk' (Subgroup.center G)
      have hmap_norm : (N.map π).Normal :=
        normal_map_of_surjective (QuotientGroup.mk'_surjective _) hN
      rcases hsimple.eq_bot_or_eq_top_of_normal (N.map π) hmap_norm with hbot | htop
      · intro x hx
        have hx1 : π x = 1 := by
          have : π x ∈ (⊥ : Subgroup (G ⧸ Subgroup.center G)) :=
            hbot ▸ Subgroup.mem_map_of_mem π hx
          exact Subgroup.mem_bot.mp this
        exact (QuotientGroup.eq_one_iff x).mp hx1
      · exfalso
        apply hNtop
        rw [eq_top_iff, ← hperf, show commutator G = ⁅⊤, ⊤⁆ from rfl, Subgroup.commutator_le]
        intro x _ y _
        have hx_im : π x ∈ N.map π := htop ▸ Subgroup.mem_top _
        have hy_im : π y ∈ N.map π := htop ▸ Subgroup.mem_top _
        obtain ⟨nx, hnxN, hπnx⟩ := hx_im
        obtain ⟨ny, hnyN, hπny⟩ := hy_im
        have hzx : nx⁻¹ * x ∈ Subgroup.center G := by
          rw [← QuotientGroup.eq_one_iff]
          change π (nx⁻¹ * x) = 1
          rw [map_mul, map_inv, hπnx, inv_mul_cancel]
        let πN := QuotientGroup.mk' N
        have hπnx1 : πN nx = 1 := (QuotientGroup.eq_one_iff nx).mpr hnxN
        have hπny1 : πN ny = 1 := (QuotientGroup.eq_one_iff ny).mpr hnyN
        have hπNx : πN x = πN (nx⁻¹ * x) := by
          rw [map_mul, map_inv, hπnx1, inv_one, one_mul]
        have hπNy : πN y = πN (ny⁻¹ * y) := by
          rw [map_mul, map_inv, hπny1, inv_one, one_mul]
        have hcommZ : (nx⁻¹ * x) * (ny⁻¹ * y) = (ny⁻¹ * y) * (nx⁻¹ * x) :=
          (Subgroup.mem_center_iff.mp hzx (ny⁻¹ * y)).symm
        have hπNcomm : πN (x * y * x⁻¹ * y⁻¹) = 1 := by
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, hπNx, hπNy,
            ← map_mul, hcommZ, map_mul]
          set a := πN (ny⁻¹ * y)
          set b := πN (nx⁻¹ * x)
          calc
            a * b * b⁻¹ * a⁻¹ = a * (b * b⁻¹) * a⁻¹ := by rw [mul_assoc a b b⁻¹]
            _ = a * 1 * a⁻¹ := by rw [mul_inv_cancel]
            _ = 1 := by rw [mul_one, mul_inv_cancel]
        exact (QuotientGroup.eq_one_iff _).mp hπNcomm
    by_cases h1top : N₁ = ⊤
    · subst h1top
      have hcard2 : Nat.card N₂ = Nat.card G := by
        rw [← hcard]
        exact Nat.card_congr (Equiv.Set.univ G)
      exact (Subgroup.eq_top_of_card_eq N₂ hcard2).symm
    · have h2top : N₂ ≠ ⊤ := by
        intro h2
        subst h2
        have hcard1 : Nat.card N₁ = Nat.card G := by
          rw [hcard]
          exact Nat.card_congr (Equiv.Set.univ G)
        exact h1top (Subgroup.eq_top_of_card_eq N₁ hcard1)
      have h1Z : N₁ ≤ Subgroup.center G := hle_center N₁ hN₁ h1top
      have h2Z : N₂ ≤ Subgroup.center G := hle_center N₂ hN₂ h2top
      have hsub_card : ∀ N : Subgroup G, N ≤ Subgroup.center G →
          Nat.card (N.subgroupOf (Subgroup.center G)) = Nat.card N := fun N hNZ =>
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hNZ y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have heq_sub : N₁.subgroupOf (Subgroup.center G) = N₂.subgroupOf (Subgroup.center G) :=
        subgroup_eq_of_card_eq_of_isCyclic (by rw [hsub_card N₁ h1Z, hsub_card N₂ h2Z, hcard])
      ext x
      constructor
      · intro hx1
        have : ⟨x, h1Z hx1⟩ ∈ N₂.subgroupOf (Subgroup.center G) := heq_sub ▸ hx1
        exact this
      · intro hx2
        have : ⟨x, h2Z hx2⟩ ∈ N₁.subgroupOf (Subgroup.center G) := heq_sub.symm ▸ hx2
        exact this

end CentralExtensionsAndQuasisimple

end TruthMines.PropertyD
