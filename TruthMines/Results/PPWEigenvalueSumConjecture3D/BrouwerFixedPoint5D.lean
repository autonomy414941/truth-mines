module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Sequences
public import TruthMines.Results.PPWEigenvalueSumConjecture3D.RayleighRitz3D

/-!
# Cubical Sperner Parity Lemma and Finite-Dimensional Brouwer Fixed-Point Theorem

Proves the finite-dimensional Brouwer fixed-point theorem on `[0, 1]^d` and `[-R, R]^d` for
arbitrary `d : ℕ` from first principles via Kuhn's cubical-simplicial triangulation
`(Fin d → Fin (M + 1)) × Equiv.Perm (Fin d)` and a fixed-point-free door involution:

1. **`kuhn_cubical_sperner_odd`**: Every labeling `ℓ : (Fin d → ℕ) → Fin (d + 1)` on
   `{0, …, M + 1}^d` satisfying Kuhn's boundary conditions (`ℓ v ≠ 0` on upper faces `v_i = M + 1`,
   `ℓ v ≠ i + 1` on lower faces `v_i = 0` for `i < d - 1`, and `ℓ v ≠ d` on `v_{d-1} = 0`) admits
   an odd number of panchromatic Kuhn `d`-simplices.
2. **`brouwer_fixed_point_unitCube`**: Every continuous self-map of `[0, 1]^d` has a fixed point.
3. **`brouwer_fixed_point_box`**: Every continuous map `f : (Fin d → ℝ) → (Fin d → ℝ)` mapping
   `[-R, R]^d` (`R > 0`) into `[-R, R]^d` has a fixed point in `[-R, R]^d`.
-/


@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter Set

namespace TruthMines.PPWEigenvalueSumConjecture3D

/-! ### 1. Fixed-Point-Free Involution Parity and Pigeonhole Door Counting -/

private lemma even_card_of_involution {α : Type*} [DecidableEq α] :
    ∀ (S : Finset α) (f : α → α),
      (∀ x ∈ S, f x ∈ S) →
      (∀ x ∈ S, f (f x) = x) →
      (∀ x ∈ S, f x ≠ x) →
      Even S.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro f hmem hinv hne
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hS
      let y := f x
      have hy : y ∈ S := hmem x hx
      have hxy : y ≠ x := hne x hx
      let S' : Finset α := (S.erase y).erase x
      have hx_er : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy.symm, hx⟩
      have hsub : S' ⊂ S :=
        (Finset.erase_ssubset hx_er).trans (Finset.erase_ssubset hy)
      have hcard : S.card = S'.card + 2 := by
        have h1 : (S.erase y).card + 1 = S.card := Finset.card_erase_add_one hy
        have h2 : S'.card + 1 = (S.erase y).card := Finset.card_erase_add_one hx_er
        omega
      have hmem' : ∀ z ∈ S', f z ∈ S' := by
        intro z hz
        have hz1 : z ≠ x := (Finset.mem_erase.mp hz).1
        have hz2 : z ∈ S.erase y := (Finset.mem_erase.mp hz).2
        have hz3 : z ≠ y := (Finset.mem_erase.mp hz2).1
        have hzS : z ∈ S := (Finset.mem_erase.mp hz2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hzS⟩⟩
        · intro hfz_x
          have : f (f z) = f x := congrArg f hfz_x
          rw [hinv z hzS] at this
          exact hz3 this
        · intro hfz_y
          have : f (f z) = f y := congrArg f hfz_y
          rw [hinv z hzS, hinv x hx] at this
          exact hz1 this
      have hev' := ih S' hsub f hmem'
        (fun z hz => hinv z ((Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2))
        (fun z hz => hne z ((Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2))
      rw [hcard]
      exact hev'.add ⟨1, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Even.zero

/-- For `g : Fin (d + 1) → Fin (d + 1)`, call `k : Fin (d + 1)` a *door* of `g` if every
`c : Fin d` (`c.castSucc`) appears among `{g j : j ≠ k}`. Then the number of doors of `g` is odd
if and only if `g` is surjective (panchromatic). -/
private lemma odd_doors_iff_surjective {d : ℕ} (g : Fin (d + 1) → Fin (d + 1)) :
    Odd ((Finset.univ.filter (fun k : Fin (d + 1) =>
      ∀ c : Fin d, ∃ j : Fin (d + 1), j ≠ k ∧ g j = c.castSucc)).card) ↔
      Function.Surjective g := by
  classical
  let isDoor : Fin (d + 1) → Prop := fun k =>
    ∀ c : Fin d, ∃ j : Fin (d + 1), j ≠ k ∧ g j = c.castSucc
  let D : Finset (Fin (d + 1)) := Finset.univ.filter isDoor
  by_cases hsurj : Function.Surjective g
  · have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, rfl⟩
    obtain ⟨k₀, hk₀⟩ := hsurj (Fin.last d)
    have hD_eq : D = {k₀} := by
      ext k
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, isDoor]
      constructor
      · intro hk
        by_contra hne
        have hgk_ne : g k ≠ Fin.last d := fun h => hne (hbij.1 (h.trans hk₀.symm))
        let c : Fin d := ⟨(g k).val, lt_of_le_of_ne (Nat.le_of_lt_succ (g k).isLt)
          (fun h => hgk_ne (Fin.ext h))⟩
        have hc_eq : c.castSucc = g k := Fin.ext rfl
        obtain ⟨j, hjk, hgj⟩ := hk c
        exact hjk (hbij.1 (hgj.trans hc_eq))
      · rintro rfl c
        obtain ⟨j, hgj⟩ := hsurj c.castSucc
        refine ⟨j, ?_, hgj⟩
        intro hjk
        rw [hjk, hk₀] at hgj
        exact (ne_of_lt c.isLt) (congrArg Fin.val hgj.symm)
    simp only [D] at hD_eq
    rw [hD_eq, Finset.card_singleton]
    exact ⟨fun _ => hsurj, fun _ => odd_one⟩
  · refine ⟨fun hodd => False.elim ?_, fun h => False.elim (hsurj h)⟩
    by_cases hex : D.Nonempty
    · obtain ⟨k₁, hk₁⟩ := hex
      have hk₁_door : isDoor k₁ := (Finset.mem_filter.mp hk₁).2
      -- Every `c.castSucc` is in `range g`, so `Fin.last d` cannot be in `range g`
      have hno_last : ∀ j : Fin (d + 1), g j ≠ Fin.last d := by
        intro j hlast
        refine hsurj (fun y => ?_)
        by_cases hy : y = Fin.last d
        · exact ⟨j, hy ▸ hlast⟩
        · let c : Fin d := ⟨y.val, lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt)
            (fun h => hy (Fin.ext h))⟩
          obtain ⟨j', _, hgj'⟩ := hk₁_door c
          exact ⟨j', hgj'.trans (Fin.ext rfl)⟩
      -- Hence `g k₁ = c₀.castSucc` for some `c₀ : Fin d`, and `hk₁_door c₀` gives `k₂ ≠ k₁`
      let c₀ : Fin d := ⟨(g k₁).val, lt_of_le_of_ne (Nat.le_of_lt_succ (g k₁).isLt)
        (fun h => hno_last k₁ (Fin.ext h))⟩
      have hc₀ : g k₁ = c₀.castSucc := Fin.ext rfl
      obtain ⟨k₂, hk₂_ne, hk₂_eq⟩ := hk₁_door c₀
      -- All other `d - 1` values of `Fin d` are hit uniquely outside `{k₁, k₂}`!
      let S_rem : Finset (Fin (d + 1)) := (Finset.univ.erase k₂).erase k₁
      let f_rem : {j : Fin (d + 1) // j ∈ S_rem} → {c : Fin d // c ≠ c₀} := fun j =>
        ⟨⟨(g j.1).val, lt_of_le_of_ne (Nat.le_of_lt_succ (g j.1).isLt)
          (fun h => hno_last j.1 (Fin.ext h))⟩,
         by
          intro heq
          have hj_ne1 : j.1 ≠ k₁ := (Finset.mem_erase.mp j.2).1
          have hj_ne2 : j.1 ≠ k₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp j.2).2).1
          -- If `g j = c₀.castSucc`, then `S_rem` (card `d - 1`) would miss `c₀` and still hit
          -- all `d - 1` elements of `{c // c ≠ c₀}` using only `d - 2` elements!
          have hsurj_other : ∀ c : {c : Fin d // c ≠ c₀},
              ∃ x : {x : Fin (d + 1) // x ∈ S_rem.erase j.1},
                (g x.1).val = c.1.val := by
            intro ⟨c, hc_ne⟩
            obtain ⟨x, hx_ne1, hgx⟩ := hk₁_door c
            have hx_ne2 : x ≠ k₂ := by
              intro h; rw [h, hk₂_eq] at hgx
              exact hc_ne (Fin.castSucc_inj.mp hgx.symm)
            have hx_S : x ∈ S_rem :=
              Finset.mem_erase.mpr ⟨hx_ne1, Finset.mem_erase.mpr ⟨hx_ne2, Finset.mem_univ x⟩⟩
            have hx_nej : x ≠ j.1 := by
              intro h; rw [h] at hgx
              have : c = c₀ := Fin.ext (by
                have h1 := congrArg Fin.val hgx
                have h2 := congrArg Fin.val heq
                dsimp at h1 h2; omega)
              exact hc_ne this
            exact ⟨⟨x, Finset.mem_erase.mpr ⟨hx_nej, hx_S⟩⟩, by rw [hgx]; rfl⟩
          exfalso
          -- Direct injection `{c : Fin d // c ≠ c₀} ↪ ↥(S_rem.erase j.1)`:
          let invFn : {c : Fin d // c ≠ c₀} → {x : Fin (d + 1) // x ∈ S_rem.erase j.1} :=
            fun c => Classical.choose (hsurj_other c)
          have hinv_inj : Function.Injective invFn := by
            intro c1 c2 h12
            have p1 := Classical.choose_spec (hsurj_other c1)
            have p2 := Classical.choose_spec (hsurj_other c2)
            change (g (invFn c1).1).val = c1.1.val at p1
            change (g (invFn c2).1).val = c2.1.val at p2
            rw [h12] at p1
            exact Subtype.ext (Fin.ext (p1.symm.trans p2))
          have hcard_le := Fintype.card_le_of_injective invFn hinv_inj
          have hc_lhs : Fintype.card {c : Fin d // c ≠ c₀} = d - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          have hc_Srem : S_rem.card = d - 1 := by
            have h1 : (Finset.univ.erase k₂).card + 1 = d + 1 := by
              simp
            have hk1_mem : k₁ ∈ Finset.univ.erase k₂ :=
              Finset.mem_erase.mpr ⟨hk₂_ne.symm, Finset.mem_univ k₁⟩
            have h2 : S_rem.card + 1 = (Finset.univ.erase k₂).card :=
              Finset.card_erase_add_one hk1_mem
            omega
          have hc_rhs : Fintype.card {x : Fin (d + 1) // x ∈ S_rem.erase j.1} = S_rem.card - 1 := by
            rw [Fintype.card_coe, Finset.card_erase_of_mem j.2]
          have hd_pos : 1 ≤ d := by
            have := c₀.isLt; omega
          omega⟩
      -- Show `D = {k₁, k₂}` (card 2, contradicting `Odd D.card`!):
      have hD_pair : D = {k₁, k₂} := by
        ext k
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hnot
          push Not at hnot
          have hk_S : k ∈ S_rem :=
            Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_univ k⟩⟩
          let ck : {c : Fin d // c ≠ c₀} := f_rem ⟨k, hk_S⟩
          obtain ⟨j, hjk, hgj⟩ := hk ck.1
          have hj_ne1 : j ≠ k₁ := by
            intro h; rw [h, hc₀] at hgj
            exact ck.2 (Fin.castSucc_inj.mp hgj).symm
          have hj_ne2 : j ≠ k₂ := by
            intro h; rw [h, hk₂_eq] at hgj
            exact ck.2 (Fin.castSucc_inj.mp hgj).symm
          have hj_S : j ∈ S_rem :=
            Finset.mem_erase.mpr ⟨hj_ne1, Finset.mem_erase.mpr ⟨hj_ne2, Finset.mem_univ j⟩⟩
          -- Now `f_rem` is injective because `card S_rem = card {c // c ≠ c₀} = d - 1` and `f_rem`
          -- is surjective, OR directly: `f_rem ⟨j, hj_S⟩ = ck = f_rem ⟨k, hk_S⟩`!
          have hf_surj : Function.Surjective f_rem := by
            intro ⟨c, hc_ne⟩
            obtain ⟨x, hx_ne1, hgx⟩ := hk₁_door c
            have hx_ne2 : x ≠ k₂ := by
              intro h; rw [h, hk₂_eq] at hgx
              exact hc_ne (Fin.castSucc_inj.mp hgx.symm)
            have hx_S : x ∈ S_rem :=
              Finset.mem_erase.mpr ⟨hx_ne1, Finset.mem_erase.mpr ⟨hx_ne2, Finset.mem_univ x⟩⟩
            refine ⟨⟨x, hx_S⟩, Subtype.ext (Fin.ext ?_)⟩
            change (g x).val = c.val
            rw [hgx]; rfl
          have hcard_eq : Fintype.card {x : Fin (d + 1) // x ∈ S_rem} =
              Fintype.card {c : Fin d // c ≠ c₀} := by
            rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            have h1 : (Finset.univ.erase k₂).card + 1 = d + 1 := by
              simp
            have hk1_mem : k₁ ∈ Finset.univ.erase k₂ :=
              Finset.mem_erase.mpr ⟨hk₂_ne.symm, Finset.mem_univ k₁⟩
            have h2 : S_rem.card + 1 = (Finset.univ.erase k₂).card :=
              Finset.card_erase_add_one hk1_mem
            omega
          have hf_bij : Function.Bijective f_rem :=
            (Fintype.bijective_iff_surjective_and_card f_rem).mpr ⟨hf_surj, hcard_eq⟩
          have hfeq : f_rem ⟨j, hj_S⟩ = f_rem ⟨k, hk_S⟩ := by
            apply Subtype.ext; apply Fin.ext
            change (g j).val = (g k).val
            have h1 : (g j).val = ck.1.val := by rw [hgj]; rfl
            exact h1
          exact hjk (congrArg Subtype.val (hf_bij.1 hfeq))
        · intro hmem_pair
          rcases hmem_pair with hk_eq | hk_eq
          · rw [hk_eq]; exact hk₁_door
          · rw [hk_eq]
            intro c
            by_cases hc : c = c₀
            · exact ⟨k₁, hk₂_ne.symm, hc ▸ hc₀⟩
            · obtain ⟨j, hj1, hgj⟩ := hk₁_door c
              have hj2 : j ≠ k₂ := by
                intro h; rw [h, hk₂_eq] at hgj
                exact hc (Fin.castSucc_inj.mp hgj.symm)
              exact ⟨j, hj2, hgj⟩
      have hcard2 : D.card = 2 := by
        rw [hD_pair, Finset.card_pair hk₂_ne.symm]
      change Odd D.card at hodd
      rw [hcard2] at hodd
      rcases hodd with ⟨m, hm⟩
      omega
    · change Odd D.card at hodd
      rw [Finset.not_nonempty_iff_eq_empty.mp hex, Finset.card_empty] at hodd
      rcases hodd with ⟨m, hm⟩
      omega

private lemma odd_sum_iff_odd_filter {β : Type*} [DecidableEq β] :
    ∀ (A : Finset β) (c : β → ℕ),
      Odd (∑ s ∈ A, c s) ↔ Odd ((A.filter (fun s => Odd (c s))).card) := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro c
    simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty]
  | @insert a A ha ih =>
    intro c
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hca : Odd (c a)
    · simp only [hca, ↓reduceIte,
        Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      rcases Nat.even_or_odd (∑ s ∈ A, c s) with hev | hodd
      · have hnotS : ¬ Odd (∑ s ∈ A, c s) := Nat.not_odd_iff_even.mpr hev
        have hnotF : ¬ Odd ((A.filter (fun s => Odd (c s))).card) := fun h => hnotS ((ih c).mpr h)
        have hevF : Even ((A.filter (fun s => Odd (c s))).card) := Nat.not_odd_iff_even.mp hnotF
        exact ⟨fun _ => hevF.add_one, fun _ => hca.add_even hev⟩
      · have hoddF : Odd ((A.filter (fun s => Odd (c s))).card) := (ih c).mp hodd
        have hnot1 : ¬ Odd (c a + ∑ s ∈ A, c s) := Nat.not_odd_iff_even.mpr (hca.add_odd hodd)
        have hnot2 : ¬ Odd ((A.filter (fun s => Odd (c s))).card + 1) :=
          Nat.not_odd_iff_even.mpr (hoddF.add_odd odd_one)
        exact ⟨fun h => False.elim (hnot1 h), fun h => False.elim (hnot2 h)⟩
    · simp only [hca, ↓reduceIte]
      have hev_a : Even (c a) := Nat.not_odd_iff_even.mp hca
      rcases Nat.even_or_odd (∑ s ∈ A, c s) with hev | hodd
      · have hnot1 : ¬ Odd (c a + ∑ s ∈ A, c s) := Nat.not_odd_iff_even.mpr (hev_a.add hev)
        have hnot2 : ¬ Odd (∑ s ∈ A, c s) := Nat.not_odd_iff_even.mpr hev
        exact ( ⟨fun h => False.elim (hnot1 h), fun h => False.elim (hnot2 ((ih c).mpr h))⟩ )
      · exact ⟨fun _ => (ih c).mp hodd, fun _ => hev_a.add_odd hodd⟩

/-! ### 2. Kuhn Cubical-Simplicial Triangulation and Door-Pairing Involution -/

/-- A Kuhn `d`-simplex in the grid `{0, …, M + 1}^d`: base corner `z : Fin d → Fin (M + 1)` and
coordinate step ordering `σ : Equiv.Perm (Fin d)`. -/
abbrev KuhnSimplex (d M : ℕ) : Type :=
  (Fin d → Fin (M + 1)) × Equiv.Perm (Fin d)

/-- `k`-th vertex (`k : Fin (d + 1)`) of the Kuhn `d`-simplex `(z, σ)`. -/
def kuhnVertex {d M : ℕ} (s : KuhnSimplex d M) (k : Fin (d + 1)) (i : Fin d) : ℕ :=
  (s.1 i).val + if (s.2.symm i).val < k.val then 1 else 0

lemma kuhnVertex_le {d M : ℕ} (s : KuhnSimplex d M) (k : Fin (d + 1)) (i : Fin d) :
    kuhnVertex s k i ≤ M + 1 := by
  unfold kuhnVertex
  have hz : (s.1 i).val ≤ M := Nat.le_of_lt_succ (s.1 i).isLt
  split_ifs <;> omega

private def cycPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun m := ⟨(m.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  invFun m := ⟨(m.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  left_inv m := by
    apply Fin.ext
    dsimp only
    have hm := m.isLt
    by_cases h : m.val + 1 = n + 1
    · have h0 : (m.val + 1) % (n + 1) = 0 := by rw [h, Nat.mod_self]
      have hn : n % (n + 1) = n := Nat.mod_eq_of_lt (Nat.lt_succ_self n)
      rw [h0, zero_add, hn]; omega
    · have hlt : m.val + 1 < n + 1 := by omega
      have h1 : (m.val + 1) % (n + 1) = m.val + 1 := Nat.mod_eq_of_lt hlt
      rw [h1]
      have h2 : m.val + 1 + n = (n + 1) + m.val := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hm]
  right_inv m := by
    apply Fin.ext
    dsimp only
    have hm := m.isLt
    by_cases h0 : m.val = 0
    · have hn : n % (n + 1) = n := Nat.mod_eq_of_lt (Nat.lt_succ_self n)
      rw [h0, zero_add, hn, Nat.mod_self]
    · have h1 : m.val + n = (n + 1) + (m.val - 1) := by omega
      have h2 : (m.val - 1) % (n + 1) = m.val - 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : m.val - 1 + 1 = m.val := by omega
      rw [h1, Nat.add_mod_left, h2, h3, Nat.mod_eq_of_lt hm]

private lemma cycPerm_zero (n : ℕ) : (cycPerm n 0).val = 1 % (n + 1) := rfl

private lemma cycPerm_last (n : ℕ) : cycPerm n (Fin.last n) = 0 := by
  apply Fin.ext; dsimp [cycPerm, Fin.last]; exact Nat.mod_self (n + 1)

private lemma cycPerm_symm_zero (n : ℕ) : (cycPerm n).symm 0 = Fin.last n := by
  apply (cycPerm n).injective
  rw [Equiv.apply_symm_apply, cycPerm_last]

private lemma cycPerm_symm_val_of_pos {n : ℕ} {a : Fin (n + 1)} (ha : 0 < a.val) :
    ((cycPerm n).symm a).val = a.val - 1 := by
  dsimp [cycPerm]
  have hlt := a.isLt
  have : a.val + n = (n + 1) + (a.val - 1) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private def isBndFacet {n M : ℕ} (p : KuhnSimplex (n + 1) M × Fin (n + 2)) : Prop :=
  (p.2 = 0 ∧ (p.1.1 (p.1.2 0)).val = M) ∨
    (p.2 = Fin.last (n + 1) ∧ (p.1.1 (p.1.2 (Fin.last n))).val = 0)

private def kuhnPartner {n M : ℕ}
    (p : KuhnSimplex (n + 1) M × Fin (n + 2)) :
    KuhnSimplex (n + 1) M × Fin (n + 2) :=
  let z := p.1.1
  let σ := p.1.2
  let k := p.2
  if hk0 : k = 0 then
    if hM : (z (σ 0)).val < M then
      ((fun i => if i = σ 0 then ⟨(z (σ 0)).val + 1, by omega⟩ else z i,
        σ * cycPerm n),
       Fin.last (n + 1))
    else p
  else if hkL : k = Fin.last (n + 1) then
    if h0 : 0 < (z (σ (Fin.last n))).val then
      ((fun i => if i = σ (Fin.last n) then ⟨(z (σ (Fin.last n))).val - 1, by omega⟩ else z i,
        σ * (cycPerm n).symm),
       0)
    else p
  else
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
    have hk_lt : k.val < n + 1 :=
      lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => hkL (Fin.ext h))
    let m1 : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    let m2 : Fin (n + 1) := ⟨k.val, hk_lt⟩
    ((z, σ * Equiv.swap m1 m2), k)

private lemma kuhnPartner_ShiftUp_vertex {n M : ℕ}
    (z : Fin (n + 1) → Fin (M + 1)) (σ : Equiv.Perm (Fin (n + 1)))
    (hM : (z (σ 0)).val < M) (j : Fin (n + 1)) :
    let z' : Fin (n + 1) → Fin (M + 1) :=
      fun i => if i = σ 0 then ⟨(z (σ 0)).val + 1, by omega⟩ else z i
    kuhnVertex (z', σ * cycPerm n) j.castSucc = kuhnVertex (z, σ) j.succ := by
  intro z'
  ext i
  dsimp only [kuhnVertex, z', Equiv.Perm.mul_def]
  rw [Equiv.symm_trans_apply]
  by_cases hi : i = σ 0
  · subst hi
    simp only [↓reduceIte, Equiv.symm_apply_apply, cycPerm_symm_zero, Fin.val_last,
      Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Nat.zero_lt_succ]
    have hnot : ¬ (n < j.val) := not_lt.mpr (Nat.le_of_lt_succ j.isLt)
    simp only [hnot, ↓reduceIte, add_zero]
  · simp only [hi, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
    have ha_ne : σ.symm i ≠ 0 := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
    have ha_pos : 0 < (σ.symm i).val := Nat.pos_of_ne_zero (fun h => ha_ne (Fin.ext h))
    rw [cycPerm_symm_val_of_pos ha_pos]
    by_cases hlt : (σ.symm i).val - 1 < j.val
    · have hlt2 : (σ.symm i).val < j.val + 1 := by omega
      simp [hlt, hlt2]
    · have hlt2 : ¬ ((σ.symm i).val < j.val + 1) := by omega
      simp [hlt, hlt2]

private lemma kuhnPartner_Swap_vertex {n M : ℕ}
    (z : Fin (n + 1) → Fin (M + 1)) (σ : Equiv.Perm (Fin (n + 1)))
    {k : Fin (n + 2)} (hk_pos : 0 < k.val) (hk_lt : k.val < n + 1)
    {j : Fin (n + 2)} (hjk : j ≠ k) :
    let m1 : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    let m2 : Fin (n + 1) := ⟨k.val, hk_lt⟩
    kuhnVertex (z, σ * Equiv.swap m1 m2) j = kuhnVertex (z, σ) j := by
  intro m1 m2
  ext i
  dsimp only [kuhnVertex, Equiv.Perm.mul_def]
  rw [Equiv.symm_trans_apply, Equiv.symm_swap]
  set a := σ.symm i
  have hj_ne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hiff : ((Equiv.swap m1 m2 a).val < j.val) ↔ (a.val < j.val) := by
    by_cases ha1 : a = m1
    · rw [ha1, Equiv.swap_apply_left]; dsimp [m1, m2]; omega
    · by_cases ha2 : a = m2
      · rw [ha2, Equiv.swap_apply_right]; dsimp [m1, m2]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
  by_cases h : a.val < j.val
  · simp [h, hiff.mpr h]
  · have h' : ¬ ((Equiv.swap m1 m2 a).val < j.val) := fun hc => h (hiff.mp hc)
    simp [h, h']

private lemma kuhnPartner_props {n M : ℕ}
    {p : KuhnSimplex (n + 1) M × Fin (n + 2)} (hnot : ¬ isBndFacet p) :
    ¬ isBndFacet (kuhnPartner p) ∧
    kuhnPartner (kuhnPartner p) = p ∧
    kuhnPartner p ≠ p ∧
    ∀ {ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2)},
      (∀ c : Fin (n + 1), ∃ j : Fin (n + 2), j ≠ p.2 ∧ ℓ (kuhnVertex p.1 j) = c.castSucc) →
      (∀ c : Fin (n + 1),
        ∃ j : Fin (n + 2), j ≠ (kuhnPartner p).2 ∧
          ℓ (kuhnVertex (kuhnPartner p).1 j) = c.castSucc) := by
  rcases p with ⟨⟨z, σ⟩, k⟩
  have hlast_ne0 : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
  by_cases hk0 : k = 0
  · subst hk0
    have hneM : (z (σ 0)).val ≠ M := fun h => hnot (Or.inl ⟨rfl, h⟩)
    have hltM : (z (σ 0)).val < M :=
      lt_of_le_of_ne (Nat.le_of_lt_succ (z (σ 0)).isLt) hneM
    let z' : Fin (n + 1) → Fin (M + 1) :=
      fun i => if i = σ 0 then ⟨(z (σ 0)).val + 1, by omega⟩ else z i
    have hkp : kuhnPartner ((z, σ), 0) = ((z', σ * cycPerm n), Fin.last (n + 1)) := by
      simp [kuhnPartner, hltM, z']
    rw [hkp]
    have hσL : (σ * cycPerm n) (Fin.last n) = σ 0 := by
      change σ (cycPerm n (Fin.last n)) = σ 0
      rw [cycPerm_last]
    have hz'0 : 0 < (z' ((σ * cycPerm n) (Fin.last n))).val := by
      rw [hσL]; dsimp [z']; simp
    have hz_back :
        (fun i => if i = (σ * cycPerm n) (Fin.last n) then
          (⟨(z' ((σ * cycPerm n) (Fin.last n))).val - 1, by omega⟩ : Fin (M + 1)) else z' i) = z := by
      funext i
      apply Fin.ext
      by_cases hi : i = (σ * cycPerm n) (Fin.last n)
      · simp only [hi, ↓reduceIte]
        rw [hσL]; dsimp [z']; simp
      · simp only [hi, ↓reduceIte]
        have hi0 : i ≠ σ 0 := fun h => hi (h.trans hσL.symm)
        dsimp [z']; simp only [hi0, ↓reduceIte]
    have hσ_back : (σ * cycPerm n) * (cycPerm n).symm = σ := by
      ext m; simp [Equiv.Perm.mul_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hlast_ne0 h1
      · change (z' ((σ * cycPerm n) (Fin.last n))).val = 0 at h2
        omega
    · simp only [kuhnPartner, hlast_ne0, ↓reduceDIte, hz'0]
      exact Prod.ext (Prod.ext hz_back hσ_back) rfl
    · intro h; exact hlast_ne0 (congrArg Prod.snd h)
    · intro ℓ hdoor c
      obtain ⟨j, hj0, hgj⟩ := hdoor c
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      refine ⟨j'.castSucc, Fin.castSucc_lt_last j' |>.ne, ?_⟩
      rwa [kuhnPartner_ShiftUp_vertex z σ hltM j']
  · by_cases hkL : k = Fin.last (n + 1)
    · subst hkL
      have hne0 : (z (σ (Fin.last n))).val ≠ 0 := fun h => hnot (Or.inr ⟨rfl, h⟩)
      have hpos0 : 0 < (z (σ (Fin.last n))).val := Nat.pos_of_ne_zero hne0
      let z'' : Fin (n + 1) → Fin (M + 1) :=
        fun i => if i = σ (Fin.last n) then ⟨(z (σ (Fin.last n))).val - 1, by omega⟩ else z i
      have hkp : kuhnPartner ((z, σ), Fin.last (n + 1)) = ((z'', σ * (cycPerm n).symm), 0) := by
        simp [kuhnPartner, hlast_ne0, hpos0, z'']
      rw [hkp]
      have hσ0 : (σ * (cycPerm n).symm) 0 = σ (Fin.last n) := by
        change σ ((cycPerm n).symm 0) = σ (Fin.last n)
        rw [cycPerm_symm_zero]
      have hz''M : (z'' ((σ * (cycPerm n).symm) 0)).val < M := by
        rw [hσ0]; dsimp [z'']; simp
        have hle : (z (σ (Fin.last n))).val ≤ M := Nat.le_of_lt_succ (z (σ (Fin.last n))).isLt
        omega
      have hz_rec :
          (fun i => if i = (σ * (cycPerm n).symm) 0 then
            (⟨(z'' ((σ * (cycPerm n).symm) 0)).val + 1, by omega⟩ : Fin (M + 1)) else z'' i) = z := by
        funext i
        apply Fin.ext
        by_cases hi : i = (σ * (cycPerm n).symm) 0
        · simp only [hi, ↓reduceIte]
          rw [hσ0]; dsimp [z'']; simp; omega
        · simp only [hi, ↓reduceIte]
          have hiL : i ≠ σ (Fin.last n) := fun h => hi (h.trans hσ0.symm)
          dsimp [z'']; simp only [hiL, ↓reduceIte]
      have hσ_rec : (σ * (cycPerm n).symm) * cycPerm n = σ := by
        ext m; simp [Equiv.Perm.mul_def]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (⟨_, h1⟩ | ⟨h2, _⟩)
        · change (z'' ((σ * (cycPerm n).symm) 0)).val = M at h1
          omega
        · exact hlast_ne0 h2.symm
      · simp only [kuhnPartner, ↓reduceDIte, hz''M]
        exact Prod.ext (Prod.ext hz_rec hσ_rec) rfl
      · intro h; exact hlast_ne0 (congrArg Prod.snd h).symm
      · intro ℓ hdoor c
        obtain ⟨j, hjL, hgj⟩ := hdoor c
        have hj_lt : j.val < n + 1 :=
          lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h => hjL (Fin.ext h))
        let j' : Fin (n + 1) := ⟨j.val, hj_lt⟩
        have hj_eq : j = j'.castSucc := Fin.ext rfl
        refine ⟨j'.succ, Fin.succ_ne_zero j', ?_⟩
        have hshift := kuhnPartner_ShiftUp_vertex z'' (σ * (cycPerm n).symm) hz''M j'
        dsimp only at hshift
        rw [hz_rec, hσ_rec] at hshift
        rw [← hshift, ← hj_eq]
        exact hgj
    · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
      have hk_lt : k.val < n + 1 :=
        lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => hkL (Fin.ext h))
      let m1 : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      let m2 : Fin (n + 1) := ⟨k.val, hk_lt⟩
      have hkp : kuhnPartner ((z, σ), k) = ((z, σ * Equiv.swap m1 m2), k) := by
        simp [kuhnPartner, hk0, hkL, m1, m2]
      rw [hkp]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hk0 h1
        · exact hkL h2
      · simp only [kuhnPartner, hk0, hkL, ↓reduceDIte]
        have hsw : (σ * Equiv.swap m1 m2) * Equiv.swap m1 m2 = σ := by
          rw [mul_assoc, Equiv.swap_mul_self, mul_one]
        exact Prod.ext (Prod.ext rfl hsw) rfl
      · intro h
        have hσ_eq : σ * Equiv.swap m1 m2 = σ := congrArg Prod.snd (congrArg Prod.fst h)
        have hsw1 : Equiv.swap m1 m2 = 1 := mul_left_cancel (hσ_eq.trans (mul_one σ).symm)
        have hm12 : Equiv.swap m1 m2 m1 = m1 := by rw [hsw1]; rfl
        rw [Equiv.swap_apply_left] at hm12
        have hval := congrArg Fin.val hm12
        dsimp [m1, m2] at hval; omega
      · intro ℓ hdoor c
        obtain ⟨j, hjk, hgj⟩ := hdoor c
        refine ⟨j, hjk, ?_⟩
        rwa [kuhnPartner_Swap_vertex z σ hk_pos hk_lt hjk]

private def extendPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if hi : i.val < n then (τ ⟨i.val, hi⟩).castSucc else Fin.last n
  invFun i := if hi : i.val < n then (τ.symm ⟨i.val, hi⟩).castSucc else Fin.last n
  left_inv i := by
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta,
        Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst hlast; simp [Fin.val_last]
  right_inv i := by
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta,
        Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst hlast; simp [Fin.val_last]

private def restrictPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hlast : σ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(σ i.castSucc).val, by
    have hne : σ i.castSucc ≠ Fin.last n := fun h =>
      (Fin.castSucc_lt_last i).ne (σ.injective (h.trans hlast.symm))
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ i.castSucc).isLt) (fun h => hne (Fin.ext h))⟩
  invFun i := ⟨(σ.symm i.castSucc).val, by
    have hlast' : σ.symm (Fin.last n) = Fin.last n :=
      σ.injective (by rw [Equiv.apply_symm_apply, hlast])
    have hne : σ.symm i.castSucc ≠ Fin.last n := fun h =>
      (Fin.castSucc_lt_last i).ne (σ.symm.injective (h.trans hlast'.symm))
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ.symm i.castSucc).isLt) (fun h => hne (Fin.ext h))⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hc : (⟨(σ i.castSucc).val, (σ i.castSucc).isLt⟩ : Fin (n + 1)) = σ i.castSucc :=
      Fin.ext rfl
    change (σ.symm ⟨(σ i.castSucc).val, _⟩).val = i.val
    rw [hc, Equiv.symm_apply_apply]; rfl
  right_inv i := by
    apply Fin.ext; dsimp only
    have hc : (⟨(σ.symm i.castSucc).val, (σ.symm i.castSucc).isLt⟩ : Fin (n + 1)) =
        σ.symm i.castSucc := Fin.ext rfl
    change (σ ⟨(σ.symm i.castSucc).val, _⟩).val = i.val
    rw [hc, Equiv.apply_symm_apply]; rfl

private def extendBase {n M : ℕ} (z' : Fin n → Fin (M + 1)) : Fin (n + 1) → Fin (M + 1) :=
  fun i => if hi : i.val < n then z' ⟨i.val, hi⟩ else 0

private def extendGrid {n : ℕ} (v' : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  fun i => if hi : i.val < n then v' ⟨i.val, hi⟩ else 0

private lemma kuhnVertex_extend {n M : ℕ} (s' : KuhnSimplex n M) (j : Fin (n + 1)) :
    kuhnVertex (extendBase s'.1, extendPerm s'.2) j.castSucc =
      extendGrid (kuhnVertex s' j) := by
  ext i
  unfold kuhnVertex extendBase extendGrid extendPerm
  dsimp only
  by_cases hi : i.val < n
  · simp [hi]
  · have hnot : ¬ (n < j.val) := not_lt.mpr (Nat.le_of_lt_succ j.isLt)
    simp [hi, Fin.last, hnot]

/-- **Kuhn's Cubical Sperner Parity Theorem**:
On `{0, …, M + 1}^d`, any labeling `ℓ : (Fin d → ℕ) → Fin (d + 1)` with `ℓ v ≠ 0` when some
`v i = M + 1` and `ℓ v ≠ i.succ` when `v i = 0` has an odd number of panchromatic Kuhn
`d`-simplices. -/
theorem kuhn_cubical_sperner_odd :
    ∀ (d M : ℕ) (ℓ : (Fin d → ℕ) → Fin (d + 1)),
      (∀ v : Fin d → ℕ, (∀ i, v i ≤ M + 1) → (∃ i, v i = M + 1) → ℓ v ≠ 0) →
      (∀ v : Fin d → ℕ, (∀ j, v j ≤ M + 1) → ∀ i : Fin d, v i = 0 → ℓ v ≠ i.succ) →
      Odd ((Finset.univ.filter (fun s : KuhnSimplex d M =>
        Function.Surjective (fun k : Fin (d + 1) => ℓ (kuhnVertex s k)))).card) := by
  intro d
  induction d with
  | zero =>
    intro M ℓ _ _
    classical
    let s0 : KuhnSimplex 0 M := (fun i => Fin.elim0 i, Equiv.refl (Fin 0))
    have hsurj_s0 : Function.Surjective (fun k : Fin 1 => ℓ (kuhnVertex s0 k)) := by
      intro y
      refine ⟨0, Fin.ext ?_⟩
      have h1 := (ℓ (kuhnVertex s0 0)).isLt
      have h2 := y.isLt
      omega
    have hfilt : (Finset.univ.filter (fun s : KuhnSimplex 0 M =>
        Function.Surjective (fun k : Fin 1 => ℓ (kuhnVertex s k)))) = {s0} := by
      ext s
      have hs : s = s0 :=
        Prod.ext (funext (fun i => Fin.elim0 i)) (Equiv.ext (fun i => Fin.elim0 i))
      subst hs
      simp [hsurj_s0]
    rw [hfilt, Finset.card_singleton]
    exact odd_one
  | succ n ih =>
    intro M ℓ hUpper hLower
    classical
    let isDoorPair : KuhnSimplex (n + 1) M × Fin (n + 2) → Prop := fun p =>
      ∀ c : Fin (n + 1), ∃ j : Fin (n + 2), j ≠ p.2 ∧ ℓ (kuhnVertex p.1 j) = c.castSucc
    let Doors : Finset (KuhnSimplex (n + 1) M × Fin (n + 2)) := Finset.univ.filter isDoorPair
    let Panch : Finset (KuhnSimplex (n + 1) M) := Finset.univ.filter (fun s =>
      Function.Surjective (fun k : Fin (n + 2) => ℓ (kuhnVertex s k)))
    -- 1. `Odd Doors.card ↔ Odd Panch.card`
    have hDoors_card :
        Doors.card = ∑ s ∈ (Finset.univ : Finset (KuhnSimplex (n + 1) M)),
          (Finset.univ.filter (fun k : Fin (n + 2) => isDoorPair (s, k))).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hOdd_iff : Odd Doors.card ↔ Odd Panch.card := by
      rw [hDoors_card, odd_sum_iff_odd_filter]
      have hfeq : (Finset.univ.filter (fun s : KuhnSimplex (n + 1) M =>
          Odd ((Finset.univ.filter (fun k : Fin (n + 2) => isDoorPair (s, k))).card))) = Panch := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Panch, isDoorPair]
        exact odd_doors_iff_surjective (fun k => ℓ (kuhnVertex s k))
      rw [hfeq]
    -- 2. Split `Doors` into `IntDoors` and `BndDoors`
    let IntDoors := Doors.filter (fun p => ¬ isBndFacet p)
    let BndDoors := Doors.filter isBndFacet
    have hSplit : Doors.card = BndDoors.card + IntDoors.card :=
      (Finset.card_filter_add_card_filter_not isBndFacet).symm
    have hInt_even : Even IntDoors.card := by
      refine even_card_of_involution IntDoors kuhnPartner ?_ ?_ ?_
      · intro p hp
        have hpD : isDoorPair p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hnotB : ¬ isBndFacet p := (Finset.mem_filter.mp hp).2
        obtain ⟨hnotB', _, _, hdoor'⟩ := kuhnPartner_props hnotB
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdoor' hpD⟩, hnotB'⟩
      · intro p hp
        exact (kuhnPartner_props (Finset.mem_filter.mp hp).2).2.1
      · intro p hp
        exact (kuhnPartner_props (Finset.mem_filter.mp hp).2).2.2.1
    -- 3. Restrict `ℓ` to the bottom face `v_{Fin.last n} = 0` and match `BndDoors` 1-to-1
    have hℓ_lt : ∀ v' : Fin n → ℕ, (∀ i, v' i ≤ M + 1) →
        (ℓ (extendGrid v')).val < n + 1 := by
      intro v' hv'
      have hv_le : ∀ j : Fin (n + 1), extendGrid v' j ≤ M + 1 := by
        intro j; unfold extendGrid; split_ifs with hj
        · exact hv' ⟨j.val, hj⟩
        · exact Nat.zero_le _
      have hvL : extendGrid v' (Fin.last n) = 0 := by simp [extendGrid]
      have hne : ℓ (extendGrid v') ≠ Fin.last (n + 1) := by
        have h := hLower (extendGrid v') hv_le (Fin.last n) hvL
        simpa [Fin.succ_last] using h
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (ℓ (extendGrid v')).isLt)
        (fun h => hne (Fin.ext h))
    let ℓ' : (Fin n → ℕ) → Fin (n + 1) := fun v' =>
      if hv' : ∀ i, v' i ≤ M + 1 then ⟨(ℓ (extendGrid v')).val, hℓ_lt v' hv'⟩ else 0
    have hℓ'_eq : ∀ v' : Fin n → ℕ, (∀ i, v' i ≤ M + 1) →
        (ℓ' v').castSucc = ℓ (extendGrid v') := by
      intro v' hv'
      apply Fin.ext
      dsimp only [ℓ']
      split_ifs
      rfl
    have hUpper' : ∀ v' : Fin n → ℕ, (∀ i, v' i ≤ M + 1) → (∃ i, v' i = M + 1) → ℓ' v' ≠ 0 := by
      intro v' hv' ⟨i, hi⟩ h0
      have hcast : (ℓ' v').castSucc = 0 := by rw [h0]; rfl
      rw [hℓ'_eq v' hv'] at hcast
      refine hUpper (extendGrid v') (fun j => by
        unfold extendGrid; split_ifs with hj
        · exact hv' ⟨j.val, hj⟩
        · exact Nat.zero_le _) ⟨i.castSucc, by simp [extendGrid, i.isLt, hi]⟩ hcast
    have hLower' : ∀ v' : Fin n → ℕ, (∀ j, v' j ≤ M + 1) → ∀ i : Fin n, v' i = 0 →
        ℓ' v' ≠ i.succ := by
      intro v' hv' i hi0 hsucc
      have hcast : (ℓ' v').castSucc = (i.succ).castSucc := by rw [hsucc]
      rw [hℓ'_eq v' hv'] at hcast
      refine hLower (extendGrid v') (fun j => by
        unfold extendGrid; split_ifs with hj
        · exact hv' ⟨j.val, hj⟩
        · exact Nat.zero_le _) i.castSucc (by simp [extendGrid, i.isLt, hi0]) ?_
      exact hcast
    let Panch' : Finset (KuhnSimplex n M) := Finset.univ.filter (fun s' =>
      Function.Surjective (fun k : Fin (n + 1) => ℓ' (kuhnVertex s' k)))
    have hOdd' : Odd Panch'.card := ih M ℓ' hUpper' hLower'
    let emb : KuhnSimplex n M ↪ KuhnSimplex (n + 1) M × Fin (n + 2) :=
      { toFun := fun s' => ((extendBase s'.1, extendPerm s'.2), Fin.last (n + 1))
        inj' := by
          intro s1 s2 h
          have h1 : extendBase s1.1 = extendBase s2.1 := congrArg Prod.fst (congrArg Prod.fst h)
          have h2 : extendPerm s1.2 = extendPerm s2.2 := congrArg Prod.snd (congrArg Prod.fst h)
          apply Prod.ext
          · funext i
            have hi := congrFun h1 i.castSucc
            simpa only [extendBase, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta] using hi
          · apply Equiv.ext
            intro i
            have hi := congrArg (fun π => π i.castSucc) h2
            simpa only [extendPerm, Equiv.coe_fn_mk, Fin.val_castSucc, i.isLt, ↓reduceDIte,
              Fin.eta, Fin.castSucc_inj] using hi }
    have hBnd_eq : BndDoors = Panch'.map emb := by
      ext p
      simp only [BndDoors, Doors, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Panch', emb]
      constructor
      · rintro ⟨hdoor, hsc⟩
        rcases p with ⟨⟨z, σ⟩, k⟩
        rcases hsc with ⟨rfl, hzM⟩ | ⟨rfl, hz0⟩
        · -- Upper face `k = 0, z (σ 0) = M` cannot be a door (label 0 missing)!
          exfalso
          dsimp at hzM
          obtain ⟨j, hj0, hgj⟩ := hdoor 0
          have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
          have hvM : kuhnVertex (z, σ) j (σ 0) = M + 1 := by
            unfold kuhnVertex
            simp [hzM, hj_pos]
          exact hUpper (kuhnVertex (z, σ) j) (kuhnVertex_le (z, σ) j) ⟨σ 0, hvM⟩ hgj
        · -- Lower face `k = Fin.last (n + 1), z (σ (Fin.last n)) = 0` must have `σ (Fin.last n) = Fin.last n`
          dsimp at hz0
          have hσL : σ (Fin.last n) = Fin.last n := by
            by_contra hne
            let i : Fin n := ⟨(σ (Fin.last n)).val,
              lt_of_le_of_ne (Nat.le_of_lt_succ (σ (Fin.last n)).isLt)
                (fun h => hne (Fin.ext h))⟩
            have hi_eq : σ (Fin.last n) = i.castSucc := Fin.ext rfl
            obtain ⟨j, hjL, hgj⟩ := hdoor i.succ
            have hj_lt : j.val < n + 1 :=
              lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h => hjL (Fin.ext h))
            have hv0 : kuhnVertex (z, σ) j i.castSucc = 0 := by
              rw [← hi_eq]
              unfold kuhnVertex
              have hnot : ¬ (n < j.val) := not_lt.mpr (Nat.le_of_lt_succ hj_lt)
              simp [hz0, Fin.val_last, hnot]
            exact hLower (kuhnVertex (z, σ) j) (kuhnVertex_le (z, σ) j) i.castSucc hv0 hgj
          let z' : Fin n → Fin (M + 1) := fun i => z i.castSucc
          let τ : Equiv.Perm (Fin n) := restrictPerm σ hσL
          have hz_ext : extendBase z' = z := by
            funext i
            by_cases hi : i.val < n
            · simp only [extendBase, hi, ↓reduceDIte, z']
              exact congrArg z (Fin.ext rfl)
            · have hlast : i = Fin.last n :=
                Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
              subst hlast
              apply Fin.ext
              simp only [extendBase, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_zero]
              rw [hσL] at hz0
              exact hz0.symm
          have hσ_ext : extendPerm τ = σ := by
            apply Equiv.ext
            intro i
            by_cases hi : i.val < n
            · apply Fin.ext
              simp only [extendPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte, τ, restrictPerm,
                Fin.val_castSucc]
              have hc : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
              rw [hc]
            · have hlast : i = Fin.last n :=
                Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
              subst hlast
              simp [extendPerm, Fin.val_last, hσL]
          refine ⟨(z', τ), ?_, Prod.ext (Prod.ext hz_ext hσ_ext) rfl⟩
          intro c
          obtain ⟨j, hjL, hgj⟩ := hdoor c
          have hj_lt : j.val < n + 1 :=
            lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h => hjL (Fin.ext h))
          let j' : Fin (n + 1) := ⟨j.val, hj_lt⟩
          have hj_eq : j = j'.castSucc := Fin.ext rfl
          refine ⟨j', ?_⟩
          apply Fin.castSucc_inj.mp
          rw [hℓ'_eq _ (kuhnVertex_le (z', τ) j'), ← kuhnVertex_extend (z', τ) j']
          rw [hz_ext, hσ_ext, ← hj_eq]
          exact hgj
      · rintro ⟨s', hs', rfl⟩
        have hbnd : isBndFacet ((extendBase s'.1, extendPerm s'.2), Fin.last (n + 1)) := by
          right
          refine ⟨rfl, ?_⟩
          simp [extendPerm, extendBase]
        refine ⟨?_, hbnd⟩
        intro c
        obtain ⟨j', hj'⟩ := hs' c
        dsimp only at hj'
        refine ⟨j'.castSucc, (Fin.castSucc_lt_last j').ne, ?_⟩
        change ℓ (kuhnVertex (extendBase s'.1, extendPerm s'.2) j'.castSucc) = c.castSucc
        rw [kuhnVertex_extend s' j', ← hℓ'_eq _ (kuhnVertex_le s' j'), hj']
    have hBnd_odd : Odd BndDoors.card := by
      rw [hBnd_eq, Finset.card_map]
      exact hOdd'
    exact hOdd_iff.mp (hSplit ▸ hBnd_odd.add_even hInt_even)

/-! ### 3. Brouwer Fixed-Point Theorem on `[0, 1]^d` and `[-R, R]^d` -/

private noncomputable def xGrid (d M : ℕ) (v : Fin d → ℕ) : Fin d → ℝ :=
  fun i => (v i : ℝ) / ((M + 1 : ℕ) : ℝ)

private lemma xGrid_mem_unitCube {d M : ℕ} {v : Fin d → ℕ} (hv : ∀ i, v i ≤ M + 1) :
    ∀ i : Fin d, xGrid d M v i ∈ Icc (0 : ℝ) 1 := by
  intro i
  unfold xGrid
  have hden : 0 < ((M + 1 : ℕ) : ℝ) := by positivity
  have hnum : (v i : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hv i
  exact ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr hnum⟩

private lemma tendsto_inv_nat_succ :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : 1 / ε < ((n + 1 : ℕ) : ℝ) := by
    have hle : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + 1)
    exact hN.trans hle
  have hmul := mul_lt_mul_of_pos_left h1 hε
  rw [mul_one_div_cancel hε.ne'] at hmul
  linarith

private lemma brouwer_fixed_point_interior {d : ℕ} {δ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2)
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf_cont : ContinuousOn f {x | ∀ i, x i ∈ Icc (0 : ℝ) 1})
    (hf_maps : ∀ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) → ∀ i, f x i ∈ Icc δ (1 - δ)) :
    ∃ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ f x = x := by
  classical
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK_eq : K = {x | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
    ext x; simp only [K, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  have hK_comp : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let S_neg (M : ℕ) (v : Fin d → ℕ) : Finset (Fin d) :=
    Finset.univ.filter (fun i => f (xGrid d M v) i < xGrid d M v i)
  let ℓ (M : ℕ) (v : Fin d → ℕ) : Fin (d + 1) :=
    if h : (S_neg M v).Nonempty then ((S_neg M v).min' h).succ else 0
  have hex_panch : ∀ M : ℕ, ∃ s : KuhnSimplex d M,
      Function.Surjective (fun k : Fin (d + 1) => ℓ M (kuhnVertex s k)) := by
    intro M
    have hUp : ∀ v : Fin d → ℕ, (∀ i, v i ≤ M + 1) → (∃ i, v i = M + 1) → ℓ M v ≠ 0 := by
      intro v hv ⟨i, hi⟩
      have hx := xGrid_mem_unitCube hv
      have hfi := (hf_maps _ hx i).2
      have hxi : xGrid d M v i = 1 := by
        unfold xGrid; rw [hi]; exact div_self (by positivity)
      have hmem : i ∈ S_neg M v := by
        simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and]
        linarith
      have hne : (S_neg M v).Nonempty := ⟨i, hmem⟩
      simp [ℓ, hne]
    have hLo : ∀ v : Fin d → ℕ, (∀ j, v j ≤ M + 1) → ∀ i : Fin d, v i = 0 → ℓ M v ≠ i.succ := by
      intro v hv i hi0 h_eq
      have hx := xGrid_mem_unitCube hv
      have hfi := (hf_maps _ hx i).1
      have hxi : xGrid d M v i = 0 := by unfold xGrid; simp [hi0]
      have hnot : i ∉ S_neg M v := by
        simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and]
        linarith
      by_cases hne : (S_neg M v).Nonempty
      · simp only [ℓ, hne, ↓reduceDIte, Fin.succ_inj] at h_eq
        have hm := Finset.min'_mem (S_neg M v) hne
        rw [h_eq] at hm
        exact hnot hm
      · simp only [ℓ, hne, ↓reduceDIte] at h_eq
        exact Fin.succ_ne_zero i h_eq.symm
    have hodd := kuhn_cubical_sperner_odd d M (ℓ M) hUp hLo
    have hne : (Finset.univ.filter (fun s : KuhnSimplex d M =>
        Function.Surjective (fun k : Fin (d + 1) => ℓ M (kuhnVertex s k)))).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty] at hodd
      rcases hodd with ⟨m, hm⟩; omega
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, (Finset.mem_filter.mp hs).2⟩
  let s : ∀ M : ℕ, KuhnSimplex d M := fun M => Classical.choose (hex_panch M)
  have hs_surj : ∀ M : ℕ,
      Function.Surjective (fun k : Fin (d + 1) => ℓ M (kuhnVertex (s M) k)) :=
    fun M => Classical.choose_spec (hex_panch M)
  let baseSeq : ℕ → (Fin d → ℝ) := fun M => xGrid d M (kuhnVertex (s M) 0)
  have hbase_mem : ∀ M : ℕ, baseSeq M ∈ K := by
    intro M
    rw [hK_eq]
    exact xGrid_mem_unitCube (kuhnVertex_le (s M) 0)
  obtain ⟨xStar, hxStar_K, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hbase_mem
  have hxStar : ∀ i, xStar i ∈ Icc (0 : ℝ) 1 := by rwa [hK_eq] at hxStar_K
  -- Any vertex choice `kSeq : ℕ → Fin (d + 1)` along `φ` also converges to `xStar`
  have hvert_lim : ∀ kSeq : ℕ → Fin (d + 1),
      Tendsto (fun n => xGrid d (φ n) (kuhnVertex (s (φ n)) (kSeq n))) atTop (𝓝 xStar) ∧
      Tendsto (fun n => f (xGrid d (φ n) (kuhnVertex (s (φ n)) (kSeq n)))) atTop (𝓝 (f xStar)) := by
    intro kSeq
    let ySeq : ℕ → (Fin d → ℝ) := fun n => xGrid d (φ n) (kuhnVertex (s (φ n)) (kSeq n))
    have hy_lim : Tendsto ySeq atTop (𝓝 xStar) := by
      rw [tendsto_pi_nhds]
      intro i
      have hbase_i : Tendsto (fun n => baseSeq (φ n) i) atTop (𝓝 (xStar i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hφ_lim
      have hdiff_lim : Tendsto (fun n => ySeq n i - baseSeq (φ n) i) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ?_
          tendsto_inv_nat_succ
        filter_upwards with n
        rw [Real.norm_eq_abs]
        dsimp only [ySeq, baseSeq, xGrid, kuhnVertex]
        simp only [Fin.val_zero, not_lt_zero, ↓reduceIte, add_zero]
        have hden : 0 < ((φ n + 1 : ℕ) : ℝ) := by positivity
        have hsub :
            ((((s (φ n)).1 i).val + if ((s (φ n)).2.symm i).val < (kSeq n).val then 1 else 0 : ℕ) : ℝ) /
              ((φ n + 1 : ℕ) : ℝ) -
            (((s (φ n)).1 i).val : ℝ) / ((φ n + 1 : ℕ) : ℝ) =
            ((if ((s (φ n)).2.symm i).val < (kSeq n).val then (1 : ℝ) else 0)) /
              ((φ n + 1 : ℕ) : ℝ) := by
          split_ifs <;> push_cast <;> ring
        rw [hsub]
        have hphi_ge : n ≤ φ n := hφ_mono.id_le n
        have hden_le : ((n + 1 : ℕ) : ℝ) ≤ ((φ n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        split_ifs
        · rw [abs_of_pos (div_pos one_pos hden)]
          exact one_div_le_one_div_of_le (by positivity) hden_le
        · rw [zero_div, abs_zero]
          positivity
      simpa using hbase_i.add hdiff_lim
    have hy_mem : ∀ n : ℕ, ySeq n ∈ K := by
      intro n; rw [hK_eq]; exact xGrid_mem_unitCube (kuhnVertex_le (s (φ n)) (kSeq n))
    have hy_nhdsWithin : Tendsto ySeq atTop (𝓝[K] xStar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Eventually.of_forall hy_mem⟩
    have hf_K : ContinuousOn f K := by rwa [hK_eq]
    exact ⟨hy_lim, (hf_K xStar hxStar_K).tendsto.comp hy_nhdsWithin⟩
  refine ⟨xStar, hxStar, ?_⟩
  -- Label 0 gives `xStar i ≤ f xStar i` for all `i`
  let k0 : ℕ → Fin (d + 1) := fun n => Classical.choose (hs_surj (φ n) 0)
  have hk0_spec : ∀ n : ℕ, ℓ (φ n) (kuhnVertex (s (φ n)) (k0 n)) = 0 :=
    fun n => Classical.choose_spec (hs_surj (φ n) 0)
  obtain ⟨hy0_lim, hfy0_lim⟩ := hvert_lim k0
  ext i
  apply le_antisymm
  · -- Label `i.succ` gives `f xStar i ≤ xStar i`
    let ki : ℕ → Fin (d + 1) := fun n => Classical.choose (hs_surj (φ n) i.succ)
    have hki_spec : ∀ n : ℕ, ℓ (φ n) (kuhnVertex (s (φ n)) (ki n)) = i.succ :=
      fun n => Classical.choose_spec (hs_surj (φ n) i.succ)
    obtain ⟨hyi_lim, hfyi_lim⟩ := hvert_lim ki
    have hle_seq : ∀ n : ℕ,
        f (xGrid d (φ n) (kuhnVertex (s (φ n)) (ki n))) i ≤
          xGrid d (φ n) (kuhnVertex (s (φ n)) (ki n)) i := by
      intro n
      have hsp := hki_spec n
      by_cases hne : (S_neg (φ n) (kuhnVertex (s (φ n)) (ki n))).Nonempty
      · simp only [ℓ, hne, ↓reduceDIte, Fin.succ_inj] at hsp
        have hm := Finset.min'_mem (S_neg (φ n) (kuhnVertex (s (φ n)) (ki n))) hne
        rw [hsp] at hm
        simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm.le
      · simp only [ℓ, hne, ↓reduceDIte] at hsp
        exact (Fin.succ_ne_zero i hsp.symm).elim
    exact le_of_tendsto_of_tendsto
      ((continuous_apply i).continuousAt.tendsto.comp hfyi_lim)
      ((continuous_apply i).continuousAt.tendsto.comp hyi_lim)
      (Eventually.of_forall hle_seq)
  · have hge_seq : ∀ n : ℕ,
        xGrid d (φ n) (kuhnVertex (s (φ n)) (k0 n)) i ≤
          f (xGrid d (φ n) (kuhnVertex (s (φ n)) (k0 n))) i := by
      intro n
      have hsp := hk0_spec n
      have hnot_ne : ¬ (S_neg (φ n) (kuhnVertex (s (φ n)) (k0 n))).Nonempty := by
        intro hne
        simp [ℓ, hne] at hsp
      have hnot_mem : i ∉ S_neg (φ n) (kuhnVertex (s (φ n)) (k0 n)) :=
        fun hm => hnot_ne ⟨i, hm⟩
      simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_mem
      exact hnot_mem
    exact le_of_tendsto_of_tendsto
      ((continuous_apply i).continuousAt.tendsto.comp hy0_lim)
      ((continuous_apply i).continuousAt.tendsto.comp hfy0_lim)
      (Eventually.of_forall hge_seq)

/-- **Brouwer Fixed-Point Theorem on `[0, 1]^d`**:
Every continuous map `f : [0, 1]^d → [0, 1]^d` has a fixed point in `[0, 1]^d`. -/
theorem brouwer_fixed_point_unitCube {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf_cont : ContinuousOn f {x | ∀ i, x i ∈ Icc (0 : ℝ) 1})
    (hf_maps : ∀ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) → ∀ i, f x i ∈ Icc (0 : ℝ) 1) :
    ∃ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ f x = x := by
  let δ : ℕ → ℝ := fun m => (1 : ℝ) / ((m + 4 : ℕ) : ℝ)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m => by dsimp [δ]; positivity
  have hδ_lt : ∀ m : ℕ, δ m < 1 / 2 := by
    intro m; dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have : (2 : ℝ) < ((m + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < m + 4)
    linarith
  let fm : ℕ → (Fin d → ℝ) → (Fin d → ℝ) :=
    fun m x i => (1 - 2 * δ m) * f x i + δ m
  have hex_m : ∀ m : ℕ, ∃ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ fm m x = x := by
    intro m
    refine brouwer_fixed_point_interior (hδ_pos m) (hδ_lt m) ?_ ?_
    · rw [continuousOn_pi]
      intro i
      have hfi : ContinuousOn (fun x => f x i) {x | ∀ j, x j ∈ Icc (0 : ℝ) 1} :=
        (continuous_apply i).comp_continuousOn hf_cont
      exact (continuousOn_const.mul hfi).add continuousOn_const
    · intro x hx i
      obtain ⟨h0, h1⟩ := hf_maps x hx i
      have h12 : 0 < 1 - 2 * δ m := by linarith [hδ_lt m]
      exact ⟨by dsimp [fm]; nlinarith, by dsimp [fm]; nlinarith⟩
  let xm : ℕ → (Fin d → ℝ) := fun m => Classical.choose (hex_m m)
  have hxm_mem : ∀ m : ℕ, ∀ i, xm m i ∈ Icc (0 : ℝ) 1 :=
    fun m => (Classical.choose_spec (hex_m m)).1
  have hxm_fix : ∀ m : ℕ, fm m (xm m) = xm m :=
    fun m => (Classical.choose_spec (hex_m m)).2
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK_eq : K = {x | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
    ext x; simp only [K, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  have hK_comp : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨xStar, hxStar_K, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.tendsto_subseq (fun m => by rw [hK_eq]; exact hxm_mem m)
  have hxStar : ∀ i, xStar i ∈ Icc (0 : ℝ) 1 := by rwa [hK_eq] at hxStar_K
  have hδ_lim : Tendsto (fun n : ℕ => δ (φ n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hδ_pos (φ n)).le) (fun n => ?_) tendsto_inv_nat_succ
    dsimp [δ]
    have hphi : n ≤ φ n := hφ_mono.id_le n
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((φ n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact one_div_le_one_div_of_le (by positivity) hle
  have hy_nhdsWithin : Tendsto (xm ∘ φ) atTop (𝓝[K] xStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall (fun n => by rw [hK_eq]; exact hxm_mem (φ n))⟩
  have hf_K : ContinuousOn f K := by rwa [hK_eq]
  have hfx_lim : Tendsto (fun n => f (xm (φ n))) atTop (𝓝 (f xStar)) :=
    (hf_K xStar hxStar_K).tendsto.comp hy_nhdsWithin
  refine ⟨xStar, hxStar, ?_⟩
  ext i
  have hlhs : Tendsto (fun n => fm (φ n) (xm (φ n)) i) atTop (𝓝 (f xStar i)) := by
    have hfi : Tendsto (fun n => f (xm (φ n)) i) atTop (𝓝 (f xStar i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hfx_lim
    have hc : Tendsto (fun n => 1 - 2 * δ (φ n)) atTop (𝓝 (1 - 2 * (0 : ℝ))) :=
      tendsto_const_nhds.sub (hδ_lim.const_mul 2)
    simpa [fm] using (hc.mul hfi).add hδ_lim
  have hrhs : Tendsto (fun n => fm (φ n) (xm (φ n)) i) atTop (𝓝 (xStar i)) := by
    have heq : (fun n => fm (φ n) (xm (φ n)) i) = fun n => xm (φ n) i := by
      ext n; rw [hxm_fix (φ n)]
    rw [heq]
    exact (continuous_apply i).continuousAt.tendsto.comp hφ_lim
  exact tendsto_nhds_unique hlhs hrhs

/-- **Brouwer Fixed-Point Theorem on `[-R, R]^d`**:
Every continuous map `f : (Fin d → ℝ) → (Fin d → ℝ)` mapping `[-R, R]^d` (`R > 0`) into
`[-R, R]^d` has a fixed point in `[-R, R]^d`. -/
theorem brouwer_fixed_point_box {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf_cont : Continuous f)
    (hf_maps : ∀ x, (∀ i, |x i| ≤ R) → ∀ i, |f x i| ≤ R) :
    ∃ x, (∀ i, |x i| ≤ R) ∧ f x = x := by
  let toBox : (Fin d → ℝ) → (Fin d → ℝ) := fun u i => (2 * u i - 1) * R
  let toCube : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => (x i / R + 1) / 2
  have hc_toBox : Continuous toBox :=
    continuous_pi (fun i => by
      dsimp only [toBox]
      exact (((continuous_const.mul (continuous_apply i)).sub continuous_const).mul
        continuous_const))
  have hc_toCube : Continuous toCube :=
    continuous_pi (fun i => by
      have heq : (fun x : Fin d → ℝ => toCube x i) =
          fun x => ((1 / R) * x i + 1) * (1 / 2) := by
        ext x; dsimp [toCube]; ring
      rw [heq]
      exact (((continuous_const.mul (continuous_apply i)).add continuous_const).mul
        continuous_const))
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun u => toCube (f (toBox u))
  have hg_cont : ContinuousOn g {u | ∀ i, u i ∈ Icc (0 : ℝ) 1} :=
    (hc_toCube.comp (hf_cont.comp hc_toBox)).continuousOn
  have hg_maps : ∀ u, (∀ i, u i ∈ Icc (0 : ℝ) 1) → ∀ i, g u i ∈ Icc (0 : ℝ) 1 := by
    intro u hu i
    have hbox : ∀ j, |toBox u j| ≤ R := by
      intro j
      obtain ⟨h0, h1⟩ := hu j
      dsimp [toBox]
      rw [abs_mul, abs_of_pos hR]
      have : |2 * u j - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have hf_le := abs_le.mp (hf_maps (toBox u) hbox i)
    dsimp [g, toCube]
    have hdiv_lo : -1 ≤ f (toBox u) i / R := (le_div_iff₀ hR).mpr (by linarith [hf_le.1])
    have hdiv_hi : f (toBox u) i / R ≤ 1 := (div_le_iff₀ hR).mpr (by linarith [hf_le.2])
    exact ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, hgu⟩ := brouwer_fixed_point_unitCube hg_cont hg_maps
  refine ⟨toBox u, ?_, ?_⟩
  · intro i
    obtain ⟨h0, h1⟩ := hu i
    dsimp [toBox]
    rw [abs_mul, abs_of_pos hR]
    have : |2 * u i - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  · ext i
    have hi := congrFun hgu i
    set x := toBox u
    change toCube (f x) i = u i at hi
    change f x i = x i
    dsimp [toCube] at hi
    have hxi : x i = (2 * u i - 1) * R := rfl
    have hR_ne : R ≠ 0 := hR.ne'
    have hi2 : f x i / R + 1 = 2 * u i := by linarith
    have hi3 : (f x i / R + 1) * R = (2 * u i) * R := by rw [hi2]
    rw [add_mul, div_mul_cancel₀ _ hR_ne, one_mul] at hi3
    linarith [hxi, hi3]

end TruthMines.PPWEigenvalueSumConjecture3D
