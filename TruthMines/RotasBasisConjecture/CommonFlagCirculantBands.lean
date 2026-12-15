import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import TruthMines.RotasBasisConjecture.Defs
import TruthMines.RotasBasisConjecture.Rank3Splice

/-!
# Offline Common-Flag Rota Basis Theorem for Rank Increments `≤ 3` in Abstract Matroids

Eren Ercan (*"Rota's basis conjecture in dimension and characteristic p"*, `arXiv:2612.11136`,
December 2026, §5.2, Theorem 28) proved an **online, irrevocable, unrestricted-last-basis**
common-flag theorem for matroids with flag quotient rank increments `r_s ∈ {1, 2}`, and showed that
rank increment `3` fails in that online unrestricted-last-basis regime even for linear matroids over
`ℂ`.

This module proves the **offline all-bases-adapted common-flag theorem for quotient rank increments
`r_s ∈ {1, 2, 3}`** (`common_flag_rank_increment_le3_rotas_basis`) for **arbitrary abstract
matroids** `M : Matroid α` (requiring neither field representability nor ground-set finiteness):
combining `circulant_rank3_rectangular_rota` (`Rank3Splice.lean`) with
`circulant_rank1_rectangular_rota`, `circulant_rank2_rectangular_rota`, and multi-step flag quotient
basis gluing (`minor_quotient_isBase_iff`, `isBase_iUnion_of_quotient_bases`), whenever **all**
`n + 1` bases of `M` are adapted to a common flag `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k` whose minor quotients
`(M ↾ F_{s+1}) ／ F_s` have ranks `r_s ∈ {1, 2, 3}`, they admit a full `(n + 1) × (n + 1)` Rota
transversal basis decomposition partitioned into `k` offset-shifted circulant diagonal bands (with
explicit odd-rank corollaries at `5 = 3 + 2`, `7 = 3 + 2 + 2`, `7 = 3 + 3 + 1`, and
`9 = 3 + 3 + 3`).
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

open Matroid

/-! ## Section 1: Cyclic Modular Arithmetic on `Fin (n + 1)` -/

lemma fin_eq_of_add_mod_eq {n : ℕ} {y z : Fin (n + 1)} {m : ℕ}
    (h : (y.1 + m) % (n + 1) = (z.1 + m) % (n + 1)) : y = z := by
  ext
  let c := (n + 1) - m % (n + 1)
  have hr : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
  have key : ∀ u : Fin (n + 1), ((u.1 + m) % (n + 1) + c) % (n + 1) = u.1 := by
    intro u
    have hmod : ((u.1 + m) % (n + 1) + c) % (n + 1) = (u.1 + m + c) % (n + 1) :=
      (Nat.mod_modEq (u.1 + m) (n + 1)).add_right c
    rw [hmod]
    have hsplit : (n + 1) * (m / (n + 1)) + m % (n + 1) = m := Nat.div_add_mod m (n + 1)
    have hmc : m % (n + 1) + c = n + 1 := by dsimp [c]; omega
    calc (u.1 + m + c) % (n + 1)
        = (u.1 + ((n + 1) * (m / (n + 1)) + (m % (n + 1) + c))) % (n + 1) := by
            congr 1; omega
      _ = (u.1 + (n + 1) * (m / (n + 1) + 1)) % (n + 1) := by
            rw [hmc]; ring_nf
      _ = u.1 % (n + 1) := Nat.add_mul_mod_self_left u.1 (n + 1) (m / (n + 1) + 1)
      _ = u.1 := Nat.mod_eq_of_lt u.2
  rw [← key y, h, key z]

lemma cycSub_zero_eq {n : ℕ} (j : Fin (n + 1)) : cycSub j 0 = j := by
  apply fin_eq_of_add_mod_eq (m := 0)
  have h0 := cycSub_add_mod j 0
  simp only [Nat.add_zero] at h0 ⊢
  rw [h0, Nat.mod_eq_of_lt j.2]

lemma cycSub_cycSub {n : ℕ} (j : Fin (n + 1)) (a b : ℕ) :
    cycSub (cycSub j a) b = cycSub j (a + b) := by
  apply fin_eq_of_add_mod_eq (m := a + b)
  rw [cycSub_add_mod j (a + b)]
  have h1 : (cycSub (cycSub j a) b).1 + (a + b) = ((cycSub (cycSub j a) b).1 + b) + a := by omega
  rw [h1]
  have h2 : (((cycSub (cycSub j a) b).1 + b) + a) % (n + 1) =
      (((cycSub (cycSub j a) b).1 + b) % (n + 1) + a) % (n + 1) :=
    ((Nat.mod_modEq _ (n + 1)).add_right a).symm
  rw [h2, cycSub_add_mod (cycSub j a) b, cycSub_add_mod j a]

/-- For fixed `i : Fin (n + 1)`, cyclic difference `j ↦ (j - i) mod (n + 1)` is a permutation
of `Fin (n + 1)`. -/
def cycDiffEquiv {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun j := cycSub j i.1
  invFun d := ⟨(d.1 + i.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  left_inv j := by
    ext
    exact cycSub_add_mod j i.1
  right_inv d := by
    apply fin_eq_of_add_mod_eq (m := i.1)
    rw [cycSub_add_mod]

lemma cycSub_of_cycDiffEquiv {n : ℕ} (i j : Fin (n + 1)) :
    cycSub j (cycDiffEquiv i j).1 = i := by
  let d := cycDiffEquiv i j
  apply fin_eq_of_add_mod_eq (m := d.1)
  rw [cycSub_add_mod j d.1]
  have hd : (d.1 + i.1) % (n + 1) = j.1 := cycSub_add_mod j i.1
  rw [Nat.add_comm i.1 d.1]
  exact hd.symm

lemma cycDiffEquiv_cycSub {n : ℕ} (j d : Fin (n + 1)) :
    cycDiffEquiv (cycSub j d.1) j = d := by
  change cycSub j (cycSub j d.1).1 = d
  apply fin_eq_of_add_mod_eq (m := (cycSub j d.1).1)
  rw [cycSub_add_mod j (cycSub j d.1).1, Nat.add_comm d.1, cycSub_add_mod j d.1]

/-! ## Section 2: Rank-1 and Rank-2 All-Length Circulant Rectangular Rota Decompositions -/

/-- **All-Length Circulant Rank-1 Rectangular Rota Decomposition**. -/
theorem circulant_rank1_rectangular_rota {α : Type*} (M : Matroid α) :
    ∀ n : ℕ, HasCirculantBandDecomposition M 1 n := by
  intro n A hA
  refine ⟨fun _ => Equiv.refl (Fin 1), fun j => ?_⟩
  have hfun : (fun s : Fin 1 => A (cycSub j s.1) ((Equiv.refl (Fin 1)) s)) = A j := by
    funext s
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    change A (cycSub j 0) 0 = A j 0
    rw [cycSub_zero_eq]
  rw [hfun]
  exact hA j

/-- Two distinct elements forming a `2`-element base of `M`. -/
def IsBasePair {α : Type*} (M : Matroid α) (x y : α) : Prop :=
  x ≠ y ∧ M.IsBase ({x, y} : Set α)

lemma isBasePair_symm {α : Type*} {M : Matroid α} {x y : α} (h : IsBasePair M x y) :
    IsBasePair M y x := by
  have hset : ({y, x} : Set α) = {x, y} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨h.1.symm, hset ▸ h.2⟩

lemma isBasePair_of_indep {α : Type*} {M : Matroid α} {a b x y : α}
    (h0 : IsBasePair M a b) (hxy : x ≠ y) (hI : M.Indep ({x, y} : Set α)) :
    IsBasePair M x y := by
  obtain ⟨B, hB, hsub⟩ := hI.exists_isBase_superset
  have hfin0 : ({a, b} : Set α).Finite := by simp
  have hfinB : B.Finite := h0.2.finite_of_finite hfin0 hB
  have hcardB : B.ncard = ({a, b} : Set α).ncard := hB.ncard_eq_ncard_of_isBase h0.2
  rw [ncard_pair_eq h0.1] at hcardB
  have heq : ({x, y} : Set α) = B :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcardB, ncard_pair_eq hxy]) hfinB
  exact ⟨hxy, heq ▸ hB⟩

lemma not_isBase_singleton_of_pair {α : Type*} {M : Matroid α} {a b x : α}
    (h0 : IsBasePair M a b) : ¬M.IsBase ({x} : Set α) := by
  intro hB
  have hcard : ({x} : Set α).ncard = ({a, b} : Set α).ncard := hB.ncard_eq_ncard_of_isBase h0.2
  rw [Set.ncard_singleton, ncard_pair_eq h0.1] at hcard
  omega

lemma indep_singleton_of_isBasePair {α : Type*} {M : Matroid α} {x y : α}
    (h : IsBasePair M x y) : M.Indep ({x} : Set α) ∧ M.Indep ({y} : Set α) :=
  ⟨h.2.indep.subset (by intro t ht; simp at ht ⊢; left; exact ht),
   h.2.indep.subset (by intro t ht; simp at ht ⊢; right; exact ht)⟩

lemma exists_isBasePair_of_indep_singleton {α : Type*} {M : Matroid α} {d0 d1 x : α}
    (hD : IsBasePair M d0 d1) (hx : M.Indep ({x} : Set α)) :
    IsBasePair M x d0 ∨ IsBasePair M x d1 := by
  obtain ⟨e, hemem, heI⟩ :=
    hx.exists_insert_of_not_isBase (not_isBase_singleton_of_pair hD) hD.2
  rcases hemem with ⟨heB, henot⟩
  have hex : e ≠ x := by simpa using henot
  have hpair : IsBasePair M x e := isBasePair_symm (isBasePair_of_indep hD hex heI)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heB
  rcases heB with rfl | rfl
  · exact Or.inl hpair
  · exact Or.inr hpair

/-- **Rank-2 Radius-0 One-Step Splice Theorem**:
Given any two `2`-element bases `(u, v)` and `(d₀, d₁)` of `M`, either `(d₀, v)` and `(u, d₁)` are
both bases, or `(d₁, v)` and `(u, d₀)` are both bases. -/
theorem rank2_1step_splice {α : Type*} {M : Matroid α} {u v d0 d1 : α}
    (huv : IsBasePair M u v) (hD : IsBasePair M d0 d1) :
    (IsBasePair M d0 v ∧ IsBasePair M u d1) ∨
    (IsBasePair M d1 v ∧ IsBasePair M u d0) := by
  classical
  have ⟨hu, hv⟩ := indep_singleton_of_isBasePair huv
  have ⟨hd0, hd1⟩ := indep_singleton_of_isBasePair hD
  by_cases h1 : IsBasePair M d0 v
  · by_cases h2 : IsBasePair M u d1
    · exact Or.inl ⟨h1, h2⟩
    · have hud0 : IsBasePair M u d0 := by
        rcases exists_isBasePair_of_indep_singleton hD hu with h | h
        · exact h
        · exact (h2 h).elim
      have hd1v : IsBasePair M d1 v := by
        rcases exists_isBasePair_of_indep_singleton huv hd1 with h | h
        · exact (h2 (isBasePair_symm h)).elim
        · exact h
      exact Or.inr ⟨hd1v, hud0⟩
  · have hd1v : IsBasePair M d1 v := by
      rcases exists_isBasePair_of_indep_singleton hD hv with h | h
      · exact (h1 (isBasePair_symm h)).elim
      · exact isBasePair_symm h
    have hud0 : IsBasePair M u d0 := by
      rcases exists_isBasePair_of_indep_singleton huv hd0 with h | h
      · exact isBasePair_symm h
      · exact (h1 h).elim
    exact Or.inr ⟨hd1v, hud0⟩

lemma isBasePair_iff_fin2 {α : Type*} {M : Matroid α} (f : Fin 2 → α) :
    (Function.Injective f ∧ M.IsBase (Set.range f)) ↔ IsBasePair M (f 0) (f 1) := by
  have hrange : Set.range f = ({f 0, f 1} : Set α) := by
    ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> tauto
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange]
  constructor
  · rintro ⟨hinj, hB⟩
    exact ⟨fun h => absurd (hinj h) (by decide), hB⟩
  · rintro ⟨hne, hB⟩
    refine ⟨?_, hB⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl

/-- **All-Length Circulant Rank-2 Rectangular Rota Decomposition**:
Every rank-2 matroid `M : Matroid α` admits a circulant diagonal basis decomposition for any number
of `2`-element bases. -/
theorem circulant_rank2_rectangular_rota {α : Type*} (M : Matroid α) :
    ∀ n : ℕ, HasCirculantBandDecomposition M 2 n
  | 0 => by
    intro A hA
    refine ⟨fun _ => Equiv.refl (Fin 2), fun j => ?_⟩
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hcyc : ∀ s : Fin 2, cycSub (0 : Fin 1) s.1 = 0 := fun _ => Fin.ext (by omega)
    simpa [hcyc] using hA 0
  | N + 1 => by
    intro A hA
    obtain ⟨π', hπ'⟩ :=
      circulant_rank2_rectangular_rota M N (fun i => A i.castSucc) (fun i => hA i.castSucc)
    let a' : Fin (N + 1) → Fin 2 → α := fun i s => A i.castSucc (π' i s)
    have ha'_def : ∀ (k : ℕ) (hk : k < N + 1) (s : Fin 2),
        a' ⟨k, hk⟩ s = A ⟨k, by omega⟩ (π' ⟨k, hk⟩ s) := fun _ _ _ => rfl
    have hw : ∀ j : Fin (N + 1), IsBasePair M (a' (cycSub j 0) 0) (a' (cycSub j 1) 1) :=
      fun j => (isBasePair_iff_fin2 _).mp (hπ' j)
    have hc0_0 : cycSub (0 : Fin (N + 1)) 0 = 0 := cycSub_zero_eq 0
    have hc0_1 : cycSub (0 : Fin (N + 1)) 1 = ⟨N, by omega⟩ := by
      ext; dsimp [cycSub]
      by_cases hN : N = 0
      · subst hN; simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
        have h1 : 0 + (N + 1) - 1 = N := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    have huv : IsBasePair M (a' 0 0) (a' ⟨N, by omega⟩ 1) := by
      have h := hw 0; rwa [hc0_0, hc0_1] at h
    let D : Fin 2 → α := A (Fin.last (N + 1))
    have hD : IsBasePair M (D 0) (D 1) := (isBasePair_iff_fin2 D).mp (hA (Fin.last (N + 1)))
    have hsplice : ∃ σ : Equiv.Perm (Fin 2),
        IsBasePair M (D (σ 0)) (a' ⟨N, by omega⟩ 1) ∧ IsBasePair M (a' 0 0) (D (σ 1)) := by
      rcases rank2_1step_splice huv hD with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Equiv.refl (Fin 2), h1, h2⟩
      · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
        · simpa [show (Equiv.swap (0 : Fin 2) 1) 0 = 1 by decide] using h1
        · simpa [show (Equiv.swap (0 : Fin 2) 1) 1 = 0 by decide] using h2
    rcases hsplice with ⟨σ, h_last, h_zero⟩
    let π : Fin (N + 2) → Equiv.Perm (Fin 2) := fun i =>
      if hi : i.1 = N + 1 then σ else π' ⟨i.1, by omega⟩
    refine ⟨π, fun j => ?_⟩
    rw [isBasePair_iff_fin2]
    change IsBasePair M (A (cycSub j 0) (π (cycSub j 0) 0)) (A (cycSub j 1) (π (cycSub j 1) 1))
    rw [cycSub_zero_eq]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hc1 : cycSub (0 : Fin (N + 2)) 1 = ⟨N + 1, by omega⟩ := by
        ext; dsimp [cycSub]
        rw [Nat.mod_eq_of_lt (by omega : 1 < N + 2)]
        have h1 : 0 + (N + 2) - 1 = N + 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hc1]
      have hp0 : A 0 (π 0 0) = a' 0 0 := by
        have h0_ne : ¬((0 : Fin (N + 2)).1 = N + 1) := by
          change ¬(0 % (N + 2) = N + 1); rw [Nat.zero_mod]; omega
        dsimp only [π, a']
        rw [dif_neg h0_ne]
        rfl
      have hp1 : A ⟨N + 1, by omega⟩ (π ⟨N + 1, by omega⟩ 1) = D (σ 1) := by
        dsimp only [π, D, Fin.last]; rw [dif_pos rfl]
      rw [hp0, hp1]
      exact h_zero
    · by_cases hj_last : j.1 = N + 1
      · let jl : Fin (N + 2) := ⟨N + 1, by omega⟩
        have hj_eq : j = jl := Fin.ext hj_last
        rw [hj_eq]
        have hc1 : cycSub jl 1 = ⟨N, by omega⟩ := by
          ext; dsimp [cycSub, jl]
          rw [Nat.mod_eq_of_lt (by omega : 1 < N + 2)]
          have h1 : (N + 1) + (N + 2) - 1 = N + (N + 2) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hc1]
        have hp0 : A jl (π jl 0) = D (σ 0) := by
          dsimp only [π, D, Fin.last, jl]; rw [dif_pos rfl]
        have hp1 : A ⟨N, by omega⟩ (π ⟨N, by omega⟩ 1) = a' ⟨N, by omega⟩ 1 := by
          rw [ha'_def]; dsimp only [π]; rw [dif_neg (by omega)]
        rw [hp0, hp1]
        exact h_last
      · have hj_ge1 : 1 ≤ j.1 := by omega
        have hj_leN : j.1 ≤ N := by omega
        let j' : Fin (N + 1) := ⟨j.1, by omega⟩
        have hc1 : cycSub j 1 = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp [cycSub]
          rw [Nat.mod_eq_of_lt (by omega : 1 < N + 2)]
          have h1 : j.1 + (N + 2) - 1 = (j.1 - 1) + (N + 2) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hc1' : cycSub j' 1 = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp [cycSub, j']
          rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
          have h1 : j.1 + (N + 1) - 1 = (j.1 - 1) + (N + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hmid := hw j'
        rw [cycSub_zero_eq, hc1'] at hmid
        rw [hc1]
        have heq0 : A j (π j 0) = a' j' 0 := by
          dsimp [j']; rw [ha'_def]; dsimp [π]; rw [dif_neg hj_last]
        have heq1 : A ⟨j.1 - 1, by omega⟩ (π ⟨j.1 - 1, by omega⟩ 1) = a' ⟨j.1 - 1, by omega⟩ 1 := by
          rw [ha'_def]; dsimp [π]; rw [dif_neg (by omega)]
        rw [heq0, heq1]
        exact hmid

/-- **Unified Circulant Band Dispatcher for Rank Increments `r ∈ {1, 2, 3}`**:
Every matroid `Q : Matroid α` and rank increment `1 ≤ r ≤ 3` admits an all-length circulant band
decomposition `HasCirculantBandDecomposition Q r n`. -/
theorem circulant_rank_le3_rectangular_rota {α : Type*} (Q : Matroid α)
    {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (n : ℕ) :
    HasCirculantBandDecomposition Q r n := by
  have hr : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with rfl | rfl | rfl
  · exact circulant_rank1_rectangular_rota Q n
  · exact circulant_rank2_rectangular_rota Q n
  · exact circulant_rank3_rectangular_rota Q n

/-! ## Section 3: Exact Minor-Quotient Basis Splitting and Gluing Calculus -/

/-- **Exact Minor-Quotient Basis Gluing Equivalence**:
For any matroid `N : Matroid α`, any subset `X : Set α`, and any base `I` of `N ↾ X`, a set `J` is
a base of the contraction `N ／ X` if and only if `J ∪ I` is a base of `N` and `Disjoint X J`. -/
theorem minor_quotient_isBase_iff {α : Type*} {N : Matroid α} {X I J : Set α}
    (hI : (N ↾ X).IsBase I) :
    (N ／ X).IsBase J ↔ N.IsBase (J ∪ I) ∧ Disjoint X J := by
  have hIb : N.IsBasis' I X := Matroid.isBase_restrict_iff'.mp hI
  constructor
  · intro hJ
    obtain ⟨hJI_ind, hdj⟩ := hIb.contract_indep_iff.mp hJ.indep
    refine ⟨hJI_ind.isBase_of_maximal (fun K hK hJIK => ?_), hdj⟩
    have hKX : K ∩ X = I := hIb.inter_eq_of_subset_indep (Set.subset_union_right.trans hJIK) hK
    have hdj_K : Disjoint X (K \ I) := by
      rw [Set.disjoint_left]
      intro e heX heKI
      have heI : e ∈ I := hKX ▸ ⟨heKI.1, heX⟩
      exact heKI.2 heI
    have hKI_union : (K \ I) ∪ I = K :=
      Set.diff_union_of_subset (Set.subset_union_right.trans hJIK)
    have hKI_ind : (N ／ X).Indep (K \ I) :=
      hIb.contract_indep_iff.mpr ⟨hKI_union.symm ▸ hK, hdj_K⟩
    have hdj_JI : Disjoint J I := hdj.symm.mono_right hIb.subset
    have hJ_sub : J ⊆ K \ I :=
      Set.subset_diff.mpr ⟨Set.subset_union_left.trans hJIK, hdj_JI⟩
    have hJ_eq : J = K \ I := hJ.eq_of_subset_indep hKI_ind hJ_sub
    rw [hJ_eq, hKI_union]
  · rintro ⟨hB, hdj⟩
    have hJ_ind : (N ／ X).Indep J := hIb.contract_indep_iff.mpr ⟨hB.indep, hdj⟩
    refine hJ_ind.isBase_of_maximal (fun J' hJ' hJJ' => ?_)
    obtain ⟨hJ'I_ind, hdj'⟩ := hIb.contract_indep_iff.mp hJ'
    have h_union_eq : J ∪ I = J' ∪ I :=
      hB.eq_of_subset_indep hJ'I_ind (Set.union_subset_union_left I hJJ')
    ext e
    refine ⟨fun he => hJJ' he, fun he' => ?_⟩
    have he_u : e ∈ J ∪ I := h_union_eq.symm ▸ Or.inl he'
    rcases he_u with heJ | heI
    · exact heJ
    · exact (Set.disjoint_left.mp hdj' (hIb.subset heI) he').elim

/-- **Minor-Quotient Basis Splitting**:
If `X ⊆ Y`, `B` is a base of `M ↾ Y`, and `B ∩ X` is a base of `M ↾ X`, then `B \ X` is a base of
the flag quotient `(M ↾ Y) ／ X`. -/
theorem restrict_minor_splitting {α : Type*} {M : Matroid α} {X Y B : Set α}
    (hXY : X ⊆ Y) (hBY : (M ↾ Y).IsBase B) (hBX : (M ↾ X).IsBase (B ∩ X)) :
    ((M ↾ Y) ／ X).IsBase (B \ X) := by
  have hBX' : ((M ↾ Y) ↾ X).IsBase (B ∩ X) := by
    rwa [M.restrict_restrict_eq hXY]
  rw [minor_quotient_isBase_iff hBX']
  refine ⟨?_, Set.disjoint_sdiff_right⟩
  rwa [Set.diff_union_inter]

lemma isBase_of_restrict_isBase_of_isBase_subset {α : Type*} {M : Matroid α} {Y B0 C : Set α}
    (hB0 : M.IsBase B0) (hB0Y : B0 ⊆ Y) (hC : (M ↾ Y).IsBase C) : M.IsBase C := by
  have hCY : M.IsBasis' C Y := Matroid.isBase_restrict_iff'.mp hC
  by_contra hnot
  obtain ⟨e, ⟨heB0, henotC⟩, heI⟩ := hCY.indep.exists_insert_of_not_isBase hnot hB0
  have heY : insert e C ⊆ Y := Set.insert_subset (hB0Y heB0) hCY.subset
  have he_rest : (M ↾ Y).Indep (insert e C) := heI.indep_restrict_of_subset heY
  have heq : C = insert e C := hC.eq_of_subset_indep he_rest (Set.subset_insert e C)
  have heC : e ∈ C := heq.symm ▸ Set.mem_insert e C
  exact henotC heC

lemma restrict_isBase_of_eq_empty {α : Type*} (M : Matroid α) {X : Set α} (hX : X = ∅) :
    (M ↾ X).IsBase ∅ := by
  subst hX
  exact (Matroid.empty_indep (M ↾ (∅ : Set α))).isBase_of_maximal
    (fun K hK _ => Set.Subset.antisymm (Set.empty_subset K) hK.subset_ground)

lemma flag_mono_le {α : Type*} {k : ℕ} {F : Fin (k + 1) → Set α}
    (hmono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ) :
    ∀ {a b : Fin (k + 1)}, a.1 ≤ b.1 → F a ⊆ F b := by
  have hstep : ∀ (d a : ℕ) (had : a + d < k + 1),
      F ⟨a, by omega⟩ ⊆ F ⟨a + d, had⟩ := by
    intro d
    induction d with
    | zero => intro a had; exact Set.Subset.rfl
    | succ d ih =>
      intro a had
      have h1 : F ⟨a, by omega⟩ ⊆ F ⟨a + d, by omega⟩ := ih a (by omega)
      have h2 : F (⟨a + d, by omega⟩ : Fin k).castSucc ⊆ F (⟨a + d, by omega⟩ : Fin k).succ :=
        hmono ⟨a + d, by omega⟩
      exact h1.trans h2
  intro a b hab
  have heq : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq]
  exact hstep (b.1 - a.1) a.1 (by omega)

/-- **Multi-Step Flag Minor-Quotient Gluing Theorem**:
Given a monotone chain `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k` containing at least one base `B₀ ⊆ F_k` of `M`,
if `C_s` is a base of `(M ↾ F_{s+1}) ／ F_s` for every `s ∈ Fin k`, then the sets `C_s` are
pairwise disjoint and their union `⋃ s, C_s` is a base of `M`. -/
theorem isBase_iUnion_of_quotient_bases {α : Type*} {M : Matroid α} {k : ℕ}
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    {B0 : Set α} (hB0 : M.IsBase B0) (hB0F : B0 ⊆ F (Fin.last k))
    {C : Fin k → Set α}
    (hC : ∀ s : Fin k, ((M ↾ F s.succ) ／ F s.castSucc).IsBase (C s)) :
    (∀ s1 s2 : Fin k, s1 ≠ s2 → Disjoint (C s1) (C s2)) ∧
    M.IsBase (⋃ s : Fin k, C s) := by
  have hC_sub : ∀ s : Fin k, C s ⊆ F s.succ \ F s.castSucc := by
    intro s
    have hss := (hC s).subset_ground
    simpa [Matroid.contract_ground, Matroid.restrict_ground_eq] using hss
  refine ⟨?_, ?_⟩
  · intro s1 s2 hne
    rw [Set.disjoint_left]
    intro e he1 he2
    have hlt_or : s1.1 < s2.1 ∨ s2.1 < s1.1 := by
      have : s1.1 ≠ s2.1 := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with h12 | h21
    · have hsub : F s1.succ ⊆ F s2.castSucc := flag_mono_le hF_mono (by change s1.1 + 1 ≤ s2.1; omega)
      exact (hC_sub s2 he2).2 (hsub (hC_sub s1 he1).1)
    · have hsub : F s2.succ ⊆ F s1.castSucc := flag_mono_le hF_mono (by change s2.1 + 1 ≤ s1.1; omega)
      exact (hC_sub s1 he1).2 (hsub (hC_sub s2 he2).1)
  · have hpref : ∀ (m : ℕ) (hm : m ≤ k),
        (M ↾ F ⟨m, by omega⟩).IsBase (⋃ (s : Fin k) (_ : s.1 < m), C s) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hemp : (⋃ (s : Fin k) (_ : s.1 < 0), C s) = ∅ := by ext x; simp
        rw [hemp]
        have hFzero : F ⟨0, by omega⟩ = ∅ := hF0
        exact restrict_isBase_of_eq_empty M hFzero
      | succ m ih =>
        intro hm
        let s0 : Fin k := ⟨m, by omega⟩
        have hprev : (M ↾ F s0.castSucc).IsBase (⋃ (s : Fin k) (_ : s.1 < m), C s) :=
          ih (by omega)
        have hprev' : ((M ↾ F s0.succ) ↾ F s0.castSucc).IsBase
            (⋃ (s : Fin k) (_ : s.1 < m), C s) := by
          rwa [M.restrict_restrict_eq (hF_mono s0)]
        have hstep := ((minor_quotient_isBase_iff hprev').mp (hC s0)).1
        have hunion : C s0 ∪ (⋃ (s : Fin k) (_ : s.1 < m), C s) =
            (⋃ (s : Fin k) (_ : s.1 < m + 1), C s) := by
          ext x
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
          constructor
          · rintro (hx0 | ⟨s, hs, hxs⟩)
            · exact ⟨s0, by dsimp [s0]; omega, hx0⟩
            · exact ⟨s, by omega, hxs⟩
          · rintro ⟨s, hs, hxs⟩
            by_cases hsm : s.1 = m
            · left; have : s = s0 := Fin.ext hsm; rwa [← this]
            · right; exact ⟨s, by omega, hxs⟩
        rw [hunion] at hstep
        exact hstep
    have hfull := hpref k (le_refl k)
    have hall : (⋃ (s : Fin k) (_ : s.1 < k), C s) = ⋃ s : Fin k, C s := by
      ext x; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨s, _, hx⟩ => ⟨s, hx⟩, fun ⟨s, hx⟩ => ⟨s, s.2, hx⟩⟩
    rw [hall] at hfull
    exact isBase_of_restrict_isBase_of_isBase_subset hB0 hB0F hfull

/-! ## Section 4: Contiguous Block Partitions and the Common-Flag Rota Basis Theorem -/

/-- A contiguous additive decomposition of `Fin (n + 1)` into `k` blocks of widths `r : Fin k → ℕ`
with cumulative prefix offsets `offset : Fin k → ℕ`. -/
structure ContiguousBlockDecomp (k : ℕ) (r : Fin k → ℕ) (n : ℕ) where
  offset : Fin k → ℕ
  equiv : (Σ s : Fin k, Fin (r s)) ≃ Fin (n + 1)
  val_equiv : ∀ (s : Fin k) (u : Fin (r s)), (equiv ⟨s, u⟩).1 = offset s + u.1

/-- One-block decomposition for `k = 1` and width `r 0 = n + 1`. -/
def ContiguousBlockDecomp.single (n : ℕ) :
    ContiguousBlockDecomp 1 (![n + 1]) n where
  offset := ![0]
  equiv :=
    { toFun := fun p => Fin.cast (by
        have hp : p.1 = 0 := Subsingleton.elim p.1 0
        rw [hp]; rfl) p.2
      invFun := fun x => ⟨0, x⟩
      left_inv := fun ⟨s, u⟩ => by
        have hs : s = 0 := Subsingleton.elim s 0
        subst hs
        rfl
      right_inv := fun _ => rfl }
  val_equiv := fun s u => by
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    change u.1 = 0 + u.1
    omega

/-- Sigma splitting equivalence `(Σ s : Fin (k + 1), Fin (Fin.snoc r d s)) ≃ (Σ s : Fin k, Fin (r s)) ⊕ Fin d`. -/
def splitSnocSigma {k : ℕ} (r : Fin k → ℕ) (d : ℕ) :
    (Σ s : Fin (k + 1), Fin (Fin.snoc (α := fun _ => ℕ) r d s)) ≃
      (Σ s : Fin k, Fin (r s)) ⊕ Fin d where
  toFun p :=
    if h : p.1.1 < k then
      let s' : Fin k := ⟨p.1.1, h⟩
      Sum.inl ⟨s', Fin.cast (by
        have hs : p.1 = s'.castSucc := Fin.ext rfl
        rw [hs]; simp) p.2⟩
    else
      Sum.inr (Fin.cast (by
        have hs : p.1 = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
        rw [hs]; simp) p.2)
  invFun x :=
    match x with
    | Sum.inl p => ⟨p.1.castSucc, Fin.cast (by simp) p.2⟩
    | Sum.inr u => ⟨Fin.last k, Fin.cast (by simp) u⟩
  left_inv := fun ⟨s, u⟩ => by
    by_cases h : s.1 < k
    · let s' : Fin k := ⟨s.1, h⟩
      have hs : s = s'.castSucc := Fin.ext rfl
      revert u; rw [hs]; intro u
      dsimp only [Fin.coe_castSucc]
      rw [dif_pos s'.2]
      rfl
    · have hs : s = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
      revert u; rw [hs]; intro u
      dsimp only [Fin.val_last]
      rw [dif_neg (Nat.lt_irrefl k)]
      simp
  right_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨s, u⟩
      dsimp only [Fin.coe_castSucc]
      rw [dif_pos s.2]
      rfl
    | inr u =>
      dsimp only [Fin.val_last]
      rw [dif_neg (Nat.lt_irrefl k)]
      simp

/-- Append a block of width `d` to an existing `ContiguousBlockDecomp k r m`. -/
def ContiguousBlockDecomp.snoc {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r m) (d : ℕ) :
    ContiguousBlockDecomp (k + 1) (Fin.snoc (α := fun _ => ℕ) r d) (m + d) where
  offset := Fin.snoc (α := fun _ => ℕ) D.offset (m + 1)
  equiv :=
    (splitSnocSigma r d).trans ((Equiv.sumCongr D.equiv (Equiv.refl (Fin d))).trans
      (finSumFinEquiv.trans (finCongr (show (m + 1) + d = (m + d) + 1 by omega))))
  val_equiv := fun s => by
    by_cases h : s.1 < k
    · let s' : Fin k := ⟨s.1, h⟩
      have hs : s = s'.castSucc := Fin.ext rfl
      rw [hs]
      intro u
      simp [splitSnocSigma, s'.2, D.val_equiv]
    · have hs : s = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hs]
      intro u
      simp [splitSnocSigma]

/-- **Common-Flag Offset-Shifted Circulant Band Gluing**:
Given a `k`-step flag `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k`, a contiguous block decomposition
`D : ContiguousBlockDecomp k r n`, and `n + 1` rows `B : Fin (n + 1) → Fin (n + 1) → α` with
`M.IsBase (Set.range (B 0))` and `Set.range (B 0) ⊆ F (Fin.last k)`, if every minor quotient
`(M ↾ F s.succ) ／ F s.castSucc` admits a circulant `r s`-band basis decomposition across the
step-`s` row slices `u ↦ B i (D.equiv ⟨s, u⟩)`, then offset-shifted gluing assembles a full
`(n + 1) × (n + 1)` Rota transversal basis decomposition of `B` in `M`. -/
theorem common_flag_rotas_basis_of_step_circulant_bands {α : Type*} (M : Matroid α)
    {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n)
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    (B : Fin (n + 1) → Fin (n + 1) → α)
    (hB0 : M.IsBase (Set.range (B 0)))
    (hB0_sub : Set.range (B 0) ⊆ F (Fin.last k))
    (hBand : ∀ s : Fin k,
      ∃ πs : Fin (n + 1) → Equiv.Perm (Fin (r s)),
        ∀ j : Fin (n + 1),
          Function.Injective (fun u : Fin (r s) =>
            B (cycSub j u.1) (D.equiv ⟨s, πs (cycSub j u.1) u⟩)) ∧
          ((M ↾ F s.succ) ／ F s.castSucc).IsBase (Set.range (fun u : Fin (r s) =>
            B (cycSub j u.1) (D.equiv ⟨s, πs (cycSub j u.1) u⟩)))) :
    ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
      ∀ j : Fin (n + 1),
        Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j))) := by
  classical
  choose π hπ using hBand
  let σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun i =>
    (cycDiffEquiv i).trans (D.equiv.symm.trans
      ((Equiv.sigmaCongrRight (fun s => π s i)).trans D.equiv))
  refine ⟨σ, fun j => ?_⟩
  let win : ∀ s : Fin k, Fin (r s) → α := fun s u =>
    let js := cycSub j (D.offset s)
    B (cycSub js u.1) (D.equiv ⟨s, π s (cycSub js u.1) u⟩)
  have hwin_eq : ∀ (s : Fin k) (u : Fin (r s)),
      win s u = B (cycSub j (D.equiv ⟨s, u⟩).1) (σ (cycSub j (D.equiv ⟨s, u⟩).1) j) := by
    intro s u
    dsimp only [win, σ, Equiv.trans_apply]
    have hrow : cycSub (cycSub j (D.offset s)) u.1 = cycSub j (D.equiv ⟨s, u⟩).1 := by
      rw [cycSub_cycSub, D.val_equiv]
    rw [hrow, cycDiffEquiv_cycSub j (D.equiv ⟨s, u⟩), Equiv.symm_apply_apply]
    rfl
  have ⟨hdj_slices, hBase_union⟩ :=
    isBase_iUnion_of_quotient_bases hF0 hF_mono hB0 hB0_sub
      (C := fun s => Set.range (win s))
      (fun s => (hπ s (cycSub j (D.offset s))).2)
  have hrange_eq :
      Set.range (fun i : Fin (n + 1) => B i (σ i j)) = ⋃ s : Fin k, Set.range (win s) := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨i, rfl⟩
      let p := D.equiv.symm (cycDiffEquiv i j)
      have hp : D.equiv p = cycDiffEquiv i j := D.equiv.apply_symm_apply _
      have hi : cycSub j (D.equiv p).1 = i := by
        rw [hp]; exact cycSub_of_cycDiffEquiv i j
      refine ⟨p.1, p.2, ?_⟩
      rw [hwin_eq p.1 p.2, hi]
    · rintro ⟨s, u, rfl⟩
      rw [hwin_eq s u]
      exact ⟨cycSub j (D.equiv ⟨s, u⟩).1, rfl⟩
  refine ⟨?_, hrange_eq ▸ hBase_union⟩
  intro i1 i2 h_eq
  let p1 := D.equiv.symm (cycDiffEquiv i1 j)
  let p2 := D.equiv.symm (cycDiffEquiv i2 j)
  have hi1 : cycSub j (D.equiv p1).1 = i1 := by
    rw [D.equiv.apply_symm_apply]; exact cycSub_of_cycDiffEquiv i1 j
  have hi2 : cycSub j (D.equiv p2).1 = i2 := by
    rw [D.equiv.apply_symm_apply]; exact cycSub_of_cycDiffEquiv i2 j
  have hw1 : win p1.1 p1.2 = B i1 (σ i1 j) := by rw [hwin_eq p1.1 p1.2, hi1]
  have hw2 : win p2.1 p2.2 = B i2 (σ i2 j) := by rw [hwin_eq p2.1 p2.2, hi2]
  have hw_eq : win p1.1 p1.2 = win p2.1 p2.2 := hw1.trans (h_eq.trans hw2.symm)
  have hs_eq : p1.1 = p2.1 := by
    by_contra hs_ne
    exact Set.disjoint_left.mp (hdj_slices p1.1 p2.1 hs_ne)
      ⟨p1.2, rfl⟩ ⟨p2.2, hw_eq.symm⟩
  have hp_eq : p1 = p2 := by
    rcases p1 with ⟨s1, u1⟩
    rcases p2 with ⟨s2, u2⟩
    dsimp only at hs_eq
    subst hs_eq
    have hu_eq : u1 = u2 := (hπ s1 (cycSub j (D.offset s1))).1 hw_eq
    subst hu_eq
    rfl
  have hd_eq : cycDiffEquiv i1 j = cycDiffEquiv i2 j :=
    D.equiv.symm.injective hp_eq
  rw [← cycSub_of_cycDiffEquiv i1 j, hd_eq, cycSub_of_cycDiffEquiv i2 j]

/-- **Offline All-Bases-Adapted Common-Flag Rota's Basis Theorem for Rank Increments `≤ 3`**
(contrasting with Ercan `arXiv:2612.11136` §5.2 Theorem 28's online unrestricted-last-basis setting,
where rank increment `3` fails even over `ℂ`):
Let `M : Matroid α` be equipped with a `k`-step flag `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k`, a contiguous
block decomposition `D : ContiguousBlockDecomp k r n` of `Fin (n + 1)` into increments
`r : Fin k → ℕ` with `1 ≤ r s ≤ 3` for every `s`, and `n + 1` bases `B : Fin (n + 1) → Fin (n + 1) → α`
of `M` adapted to the flag (meaning for every row `i` and step `s`, the block
`u ↦ B i (D.equiv ⟨s, u⟩)` is an injective base of the flag minor quotient `(M ↾ F_{s+1}) ／ F_s`).
Then `B` admits a full `(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`, partitioned
into `k` offset-shifted circulant diagonal bands. -/
theorem common_flag_rank_increment_le3_rotas_basis {α : Type*} (M : Matroid α)
    {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n)
    (hr : ∀ s : Fin k, 1 ≤ r s ∧ r s ≤ 3)
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    (B : Fin (n + 1) → Fin (n + 1) → α)
    (hB0 : M.IsBase (Set.range (B 0)))
    (hB0_sub : Set.range (B 0) ⊆ F (Fin.last k))
    (hAdapt : ∀ (i : Fin (n + 1)) (s : Fin k),
      Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
      ∀ j : Fin (n + 1),
        Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j))) :=
  common_flag_rotas_basis_of_step_circulant_bands M D hF0 hF_mono B hB0 hB0_sub fun s =>
    circulant_rank_le3_rectangular_rota ((M ↾ F s.succ) ／ F s.castSucc) (hr s).1 (hr s).2 n
      (fun i u => B i (D.equiv ⟨s, u⟩)) (fun i => hAdapt i s)

/-! ## Section 5: Explicit Odd-Rank Offline Common-Flag Specializations (`5`, `7`, `9`) -/

/-- Canonical contiguous decomposition `5 = 3 + 2` (`Fin 5 ≃ Fin 3 ⊕ Fin 2`). -/
def blockDecomp5_3_2 : ContiguousBlockDecomp 2 (Fin.snoc (![3]) 2) 4 :=
  (ContiguousBlockDecomp.single 2).snoc 2

/-- **Rank-5 Common-Flag Rota Basis Theorem for `(3, 2)` Flags**:
Every rank-5 matroid `M : Matroid α` with a common rank-3 sub-flag `F₁` (`5 = 3 + 2`) satisfies
Rota's Basis Conjecture for any `5` flag-adapted bases. -/
theorem rank5_flag_3_2_rotas_basis {α : Type*} (M : Matroid α)
    {F : Fin 3 → Set α} (hF0 : F 0 = ∅) (hF_mono : ∀ s : Fin 2, F s.castSucc ⊆ F s.succ)
    (B : Fin 5 → Fin 5 → α)
    (hB0 : M.IsBase (Set.range (B 0))) (hB0_sub : Set.range (B 0) ⊆ F 2)
    (hAdapt : ∀ (i : Fin 5) (s : Fin 2),
      Function.Injective (fun u => B i (blockDecomp5_3_2.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u => B i (blockDecomp5_3_2.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 5),
      ∀ j : Fin 5,
        Function.Injective (fun i : Fin 5 => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin 5 => B i (σ i j))) := by
  apply common_flag_rank_increment_le3_rotas_basis M blockDecomp5_3_2 (by decide)
    hF0 hF_mono B hB0 hB0_sub hAdapt

/-- Canonical contiguous decomposition `7 = 3 + 2 + 2`. -/
def blockDecomp7_3_2_2 : ContiguousBlockDecomp 3 (Fin.snoc (Fin.snoc (![3]) 2) 2) 6 :=
  ((ContiguousBlockDecomp.single 2).snoc 2).snoc 2

/-- **Rank-7 Offline Common-Flag Rota Basis Theorem for `(3, 2, 2)` Flags**:
Every rank-7 matroid `M : Matroid α` with a `3`-step flag of rank increments `(3, 2, 2)` satisfies
Rota's Basis Conjecture for any `7` flag-adapted bases. -/
theorem rank7_flag_3_2_2_rotas_basis {α : Type*} (M : Matroid α)
    {F : Fin 4 → Set α} (hF0 : F 0 = ∅) (hF_mono : ∀ s : Fin 3, F s.castSucc ⊆ F s.succ)
    (B : Fin 7 → Fin 7 → α)
    (hB0 : M.IsBase (Set.range (B 0))) (hB0_sub : Set.range (B 0) ⊆ F 3)
    (hAdapt : ∀ (i : Fin 7) (s : Fin 3),
      Function.Injective (fun u => B i (blockDecomp7_3_2_2.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u => B i (blockDecomp7_3_2_2.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin 7 → Equiv.Perm (Fin 7),
      ∀ j : Fin 7,
        Function.Injective (fun i : Fin 7 => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin 7 => B i (σ i j))) := by
  apply common_flag_rank_increment_le3_rotas_basis M blockDecomp7_3_2_2 (by decide)
    hF0 hF_mono B hB0 hB0_sub hAdapt

/-- Canonical contiguous decomposition `7 = 3 + 3 + 1`. -/
def blockDecomp7_3_3_1 : ContiguousBlockDecomp 3 (Fin.snoc (Fin.snoc (![3]) 3) 1) 6 :=
  ((ContiguousBlockDecomp.single 2).snoc 3).snoc 1

/-- **Rank-7 Offline Common-Flag Rota Basis Theorem for `(3, 3, 1)` Flags**:
Every rank-7 matroid `M : Matroid α` with a `3`-step flag of rank increments `(3, 3, 1)` satisfies
Rota's Basis Conjecture for any `7` flag-adapted bases. -/
theorem rank7_flag_3_3_1_rotas_basis {α : Type*} (M : Matroid α)
    {F : Fin 4 → Set α} (hF0 : F 0 = ∅) (hF_mono : ∀ s : Fin 3, F s.castSucc ⊆ F s.succ)
    (B : Fin 7 → Fin 7 → α)
    (hB0 : M.IsBase (Set.range (B 0))) (hB0_sub : Set.range (B 0) ⊆ F 3)
    (hAdapt : ∀ (i : Fin 7) (s : Fin 3),
      Function.Injective (fun u => B i (blockDecomp7_3_3_1.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u => B i (blockDecomp7_3_3_1.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin 7 → Equiv.Perm (Fin 7),
      ∀ j : Fin 7,
        Function.Injective (fun i : Fin 7 => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin 7 => B i (σ i j))) := by
  apply common_flag_rank_increment_le3_rotas_basis M blockDecomp7_3_3_1 (by decide)
    hF0 hF_mono B hB0 hB0_sub hAdapt

/-- Canonical contiguous decomposition `9 = 3 + 3 + 3`. -/
def blockDecomp9_3_3_3 : ContiguousBlockDecomp 3 (Fin.snoc (Fin.snoc (![3]) 3) 3) 8 :=
  ((ContiguousBlockDecomp.single 2).snoc 3).snoc 3

/-- **Rank-9 Common-Flag Rota Basis Theorem for `(3, 3, 3)` Flags**:
Every rank-9 matroid `M : Matroid α` with a `3`-step flag of rank increments `(3, 3, 3)` satisfies
Rota's Basis Conjecture for any `9` flag-adapted bases. -/
theorem rank9_flag_3_3_3_rotas_basis {α : Type*} (M : Matroid α)
    {F : Fin 4 → Set α} (hF0 : F 0 = ∅) (hF_mono : ∀ s : Fin 3, F s.castSucc ⊆ F s.succ)
    (B : Fin 9 → Fin 9 → α)
    (hB0 : M.IsBase (Set.range (B 0))) (hB0_sub : Set.range (B 0) ⊆ F 3)
    (hAdapt : ∀ (i : Fin 9) (s : Fin 3),
      Function.Injective (fun u => B i (blockDecomp9_3_3_3.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u => B i (blockDecomp9_3_3_3.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin 9 → Equiv.Perm (Fin 9),
      ∀ j : Fin 9,
        Function.Injective (fun i : Fin 9 => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin 9 => B i (σ i j))) := by
  apply common_flag_rank_increment_le3_rotas_basis M blockDecomp9_3_3_3 (by decide)
    hF0 hF_mono B hB0 hB0_sub hAdapt

end TruthMines.RotasBasisConjecture
