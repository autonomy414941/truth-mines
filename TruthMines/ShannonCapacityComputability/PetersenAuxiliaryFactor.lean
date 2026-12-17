import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import TruthMines.ShannonCapacityComputability.MatchingSplitFactor

/-!
# Auxiliary-Factor Shannon Capacity of Triangle-Free Generalized Petersen Graphs and the Petersen Graph

Applying `MatchingSplitCert` from `MatchingSplitFactor.lean`, this file proves:
1. **Explicit `SlopeOrder` for all triangle-free step graphs** (`stepGraph_slopeOrder`):
   for every `n ≥ 4` and `0 < s < n` with `2s ≠ n`, `3s ≠ n`, `3s ≠ 2n`, the step graph
   `stepGraph n s` (adjacent iff `i - j ≡ ±s (mod n)`) admits a `SlopeOrder`.
2. **All triangle-free Generalized Petersen graphs `GP(n, s)`** (`generalizedPetersen_auxiliaryFactor_eq`,
   `generalizedPetersen_auxiliaryFactor_eq_fractionalIndependenceNumber`):
   `Λ(GP(n, s)) = n = α_f(GP(n, s))`. Note that pulling back Chen–Chen–Liang–Mao–Zuoning's
   dimension-`2` circular-graph certificates (`arXiv:2612.24294v1`, Theorem 26.1 & Lemma 26.2)
   along a homomorphism into `G_far` reaches graphs with `χ_c < 3` (such as bipartite prisms
   `GP(2j, 1)` with `χ_c = 2` and the dodecahedron `GP(10, 2)`), whereas the same uniform
   `MatchingSplitCert` construction also covers `χ_c = 3` instances such as the Petersen graph.
3. **Petersen graph `KG(5, 2) = GP(5, 2)` (`χ_c = 3`)**:
   - `petersen_auxiliaryFactor_eq_five`: `Λ(KG(5, 2)) = 5`,
   - `petersen_auxiliaryFactor_eq_fractionalIndependenceNumber`: `Λ(KG(5, 2)) = α_f(KG(5, 2))`.
-/

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph BigOperators
open TruthMines.ShannonCapacitySevenCycle

section StepGraphSlopeOrder

/-- Step-`s` Cayley graph on `Fin n`: `i ~ j` iff `(i + s) % n = j` or `(j + s) % n = i`. -/
def stepGraph (n s : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.1 + s) % n = j.1 ∨ (j.1 + s) % n = i.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Every triangle-free step-`s` 2-factor on `Fin n` (`n ≥ 4`, `0 < s < n`, `2s ≠ n`,
`3s ≠ n`, `3s ≠ 2n`) admits a `SlopeOrder`. -/
noncomputable def stepGraph_slopeOrder (n s : ℕ) (hn : 4 ≤ n) (hs0 : 0 < s) (hsn : s < n)
    (h2s : 2 * s ≠ n) (h3s1 : 3 * s ≠ n) (h3s2 : 3 * s ≠ 2 * n) :
    SlopeOrder (stepGraph n s) := by
  let g := Nat.gcd n s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s (by omega)
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n s
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_right n s
  let L := n / g
  let s' := s / g
  have hLg : L * g = n := Nat.div_mul_cancel hg_dvd_n
  have hs'g : s' * g = s := Nat.div_mul_cancel hg_dvd_s
  have hL_ge4 : 4 ≤ L := by
    by_contra hlt
    have hs'_pos : 0 < s' := Nat.div_pos (Nat.le_of_dvd hs0 hg_dvd_s) hg_pos
    have hs'_lt : s' < L := by
      by_contra hge
      have : L * g ≤ s' * g := Nat.mul_le_mul_right g (by omega)
      omega
    have hL0 : L ≠ 0 := by omega
    have hL1 : L ≠ 1 := by omega
    have hL2 : L ≠ 2 := by
      intro h2
      have hs1 : s' = 1 := by omega
      have : 2 * s = n := by
        calc 2 * s = 2 * (s' * g) := by rw [hs'g]
          _ = 2 * (1 * g) := by rw [hs1]
          _ = L * g := by rw [h2]; ring
          _ = n := hLg
      exact h2s this
    have hL3 : L ≠ 3 := by
      intro h3
      have : s' = 1 ∨ s' = 2 := by omega
      rcases this with hs1 | hs2
      · have : 3 * s = n := by
          calc 3 * s = 3 * (s' * g) := by rw [hs'g]
            _ = L * g := by rw [hs1, h3]; ring
            _ = n := hLg
        exact h3s1 this
      · have : 3 * s = 2 * n := by
          calc 3 * s = 3 * (s' * g) := by rw [hs'g]
            _ = 2 * (L * g) := by rw [hs2, h3]; ring
            _ = 2 * n := by rw [hLg]
        exact h3s2 this
    omega
  have hcop : Nat.Coprime s' L := by
    have h := Nat.coprime_div_gcd_div_gcd hg_pos
    exact h.symm
  haveI : NeZero L := ⟨by omega⟩
  -- Multiplicative inverse of s' in ZMod L
  let u : ZMod L := (s' : ZMod L)⁻¹
  have hu_mul : (s' : ZMod L) * u = 1 := ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime s' L |>.mpr hcop)
  -- Position along the cycle component: pos v ∈ ZMod L
  let posZ : Fin n → ZMod L := fun v => ((v.1 / g : ℕ) : ZMod L) * u
  -- Key step identity: posZ ((v + s) % n) = posZ v + 1
  have hstep : ∀ v w : Fin n, (v.1 + s) % n = w.1 → posZ w = posZ v + 1 := by
    intro v w hvw
    have hv_lt : v.1 < n := v.2
    have hq_lt : v.1 / g < L := by
      rw [Nat.div_lt_iff_lt_mul hg_pos, hLg]
      exact hv_lt
    have hs'_lt : s' < L := by
      by_contra hge
      have : L * g ≤ s' * g := Nat.mul_le_mul_right g (by omega)
      omega
    have hdiv_step : ((v.1 + s) % n) / g ≡ v.1 / g + s' [MOD L] := by
      by_cases hsum : v.1 + s < n
      · rw [Nat.mod_eq_of_lt hsum]
        have hadd : (v.1 + s) / g = v.1 / g + s' := by
          have h := Nat.add_mul_div_right v.1 s' hg_pos
          rwa [hs'g] at h
        rw [hadd]
      · have hmod : (v.1 + s) % n = v.1 + s - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hsub : (v.1 + s - n) / g + L = v.1 / g + s' := by
          have h1 := Nat.add_mul_div_right (v.1 + s - n) L hg_pos
          rw [hLg, Nat.sub_add_cancel (by omega)] at h1
          have h2 := Nat.add_mul_div_right v.1 s' hg_pos
          rw [hs'g] at h2
          omega
        rw [Nat.ModEq, ← hsub, Nat.add_mod_right]
    have hcast : ((w.1 / g : ℕ) : ZMod L) = ((v.1 / g : ℕ) : ZMod L) + (s' : ZMod L) := by
      rw [← hvw]
      have hZ := (ZMod.natCast_eq_natCast_iff _ _ L).mpr hdiv_step
      simpa [Nat.cast_add] using hZ
    simp only [posZ, hcast, add_mul, hu_mul]
  let pos : Fin n → Fin L := fun v => ⟨(posZ v).val, ZMod.val_lt _⟩
  have hpos_step : ∀ v w : Fin n, (v.1 + s) % n = w.1 →
      (pos w).1 = ((pos v).1 + 1) % L := by
    intro v w hvw
    have h := hstep v w hvw
    have : Fact (1 < L) := ⟨by omega⟩
    simp only [pos, h, ZMod.val_add, ZMod.val_one]
  exact
    { bound := L - 1
      ord := fun v => ⟨(pos v).1, by have := (pos v).2; omega⟩
      slope := fun v => if (pos v).1 = L - 2 then 0 else ((pos v).1 : ℚ)
      ord_ne := by
        intro v w ⟨_, h⟩ heq
        have hval : (pos v).1 = (pos w).1 := by simpa using congrArg Fin.val heq
        rcases h with h1 | h2
        · have hst := hpos_step v w h1
          have hv := (pos v).2
          rw [← hval] at hst
          by_cases hlast : (pos v).1 + 1 < L
          · rw [Nat.mod_eq_of_lt hlast] at hst; omega
          · have : (pos v).1 = L - 1 := by omega
            rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at hst
            omega
        · have hst := hpos_step w v h2
          have hw := (pos w).2
          rw [hval] at hst
          by_cases hlast : (pos w).1 + 1 < L
          · rw [Nat.mod_eq_of_lt hlast] at hst; omega
          · have : (pos w).1 = L - 1 := by omega
            rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at hst
            omega
      deg_le_two := by
        intro i
        refine ⟨⟨(i.1 + s) % n, Nat.mod_lt _ (by omega)⟩,
                ⟨(i.1 + (n - s)) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
        intro u ⟨_, h⟩
        rcases h with h1 | h2
        · left; exact Fin.ext h1.symm
        · right
          apply Fin.ext
          dsimp
          have hu_lt := u.2
          have hi_lt := i.2
          have hmod : (u.1 + s + (n - s)) % n = (i.1 + (n - s)) % n := by
            calc (u.1 + s + (n - s)) % n = ((u.1 + s) % n + (n - s)) % n :=
                  (Nat.mod_add_mod _ _ _).symm
              _ = (i.1 + (n - s)) % n := by rw [h2]
          have hsimp : (u.1 + s + (n - s)) % n = u.1 := by
            have : u.1 + s + (n - s) = u.1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
          omega
      proper := by
        intro v w ⟨_, h⟩ heq
        have hpair : (pos w).1 = ((pos v).1 + 1) % L ∨ (pos v).1 = ((pos w).1 + 1) % L := by
          rcases h with h1 | h2
          · exact Or.inl (hpos_step v w h1)
          · exact Or.inr (hpos_step w v h2)
        have hv := (pos v).2
        have hw := (pos w).2
        by_cases h1 : (pos v).1 = L - 2 <;> by_cases h2 : (pos w).1 = L - 2 <;>
          simp only [h1, h2, ↓reduceIte] at heq
        · rcases hpair with hp | hp <;> {
            rw [h1, h2] at hp
            have hlt : L - 2 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega }
        · have hw0 : (pos w).1 = 0 := by exact_mod_cast heq.symm
          rcases hpair with hp | hp
          · rw [h1, hw0] at hp
            have hlt : L - 2 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega
          · rw [h1, hw0] at hp
            have hlt : 0 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega
        · have hv0 : (pos v).1 = 0 := by exact_mod_cast heq
          rcases hpair with hp | hp
          · rw [h2, hv0] at hp
            have hlt : 0 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega
          · rw [h2, hv0] at hp
            have hlt : L - 2 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega
        · have hveq : (pos v).1 = (pos w).1 := by exact_mod_cast heq
          rcases hpair with hp | hp
          · rw [← hveq] at hp
            by_cases hlt : (pos v).1 + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at hp; omega
            · have : (pos v).1 = L - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at hp; omega
          · rw [hveq] at hp
            by_cases hlt : (pos w).1 + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at hp; omega
            · have : (pos w).1 = L - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at hp; omega
      merge := by
        intro i u w ⟨_, hu⟩ ⟨_, hw⟩ hord_u hord_w
        dsimp only at hord_u hord_w
        have hpu : (pos u).1 = ((pos i).1 + 1) % L ∨ (pos i).1 = ((pos u).1 + 1) % L := by
          rcases hu with h1 | h2
          · exact Or.inl (hpos_step i u h1)
          · exact Or.inr (hpos_step u i h2)
        have hpw : (pos w).1 = ((pos i).1 + 1) % L ∨ (pos i).1 = ((pos w).1 + 1) % L := by
          rcases hw with h1 | h2
          · exact Or.inl (hpos_step i w h1)
          · exact Or.inr (hpos_step w i h2)
        have hi := (pos i).2
        have hu' := (pos u).2
        have hw' := (pos w).2
        -- Any earlier neighbor `x` of `i` has either `pos x = pos i - 1` or (`pos i = L - 1` and `pos x = 0`).
        have hearlier : ∀ x : Fin n, (pos x).1 < (pos i).1 →
            ((pos x).1 = ((pos i).1 + 1) % L ∨ (pos i).1 = ((pos x).1 + 1) % L) →
            ((pos x).1 = 0 ∧ (pos i).1 = L - 1) ∨ (pos x).1 + 1 = (pos i).1 := by
          intro x hx hpx
          have hx_lt := (pos x).2
          rcases hpx with h1 | h2
          · by_cases hlt : (pos i).1 + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · have hi_last : (pos i).1 = L - 1 := by omega
              rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1
              exact Or.inl ⟨h1, hi_last⟩
          · have hlt : (pos x).1 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at h2
            exact Or.inr h2.symm
        rcases hearlier u hord_u hpu with ⟨hu0, hi_last⟩ | hu_prev
        · rcases hearlier w hord_w hpw with ⟨hw0, _⟩ | hw_prev
          · simp [hu0, hw0]
          · have hw_l2 : (pos w).1 = L - 2 := by omega
            have h0_ne : ¬ ((0 : ℕ) = L - 2) := by omega
            simp [hu0, hw_l2, h0_ne]
        · rcases hearlier w hord_w hpw with ⟨hw0, hi_last⟩ | hw_prev
          · have hu_l2 : (pos u).1 = L - 2 := by omega
            have h0_ne : ¬ ((0 : ℕ) = L - 2) := by omega
            simp [hw0, hu_l2, h0_ne]
          · have hsame : (pos u).1 = (pos w).1 := by omega
            simp [hsame] }

end StepGraphSlopeOrder

section GeneralizedPetersen

/-- The Generalized Petersen graph `GP(n, s)` on `Fin n ⊕ Fin n`:
- Outer cycle (`Sum.inl`): `stepGraph n 1`;
- Inner star/cycles (`Sum.inr`): `stepGraph n s`;
- Spokes: `Sum.inl i` adjacent to `Sum.inr i` for every `i : Fin n`. -/
def generalizedPetersen (n s : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j => (stepGraph n 1).Adj i j
    | Sum.inr i, Sum.inr j => (stepGraph n s).Adj i j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact (stepGraph n 1).adj_symm h
    · exact h.symm
    · exact h.symm
    · exact (stepGraph n s).adj_symm h⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact (stepGraph n 1).ne_of_adj h rfl
    · exact (stepGraph n s).ne_of_adj h rfl⟩

/-- Every triangle-free Generalized Petersen graph `GP(n, s)` carries a `MatchingSplitCert`. -/
noncomputable def generalizedPetersen_matchingSplitCert (n s : ℕ) (hn : 4 ≤ n)
    (hs0 : 0 < s) (hsn : s < n) (h2s : 2 * s ≠ n) (h3s1 : 3 * s ≠ n) (h3s2 : 3 * s ≠ 2 * n) :
    MatchingSplitCert (generalizedPetersen n s) where
  slopeA := stepGraph_slopeOrder n 1 hn (by omega) (by omega) (by omega) (by omega) (by omega)
  slopeB := stepGraph_slopeOrder n s hn hs0 hsn h2s h3s1 h3s2
  cross_right_unique := fun _ _ _ h1 h2 => h1.symm.trans h2
  cross_left_unique := fun _ _ _ h1 h2 => h1.trans h2.symm

/-- **Theorem (All Triangle-Free Generalized Petersen Graphs)**:
For every `n ≥ 4` and `0 < s < n` with `2s ≠ n`, `3s ≠ n`, `3s ≠ 2n`,
the optimal auxiliary-channel multiplicative factor of `GP(n, s)` equals `n` (`= α_f(GP(n, s))`). -/
theorem generalizedPetersen_auxiliaryFactor_eq (n s : ℕ) (hn : 4 ≤ n)
    (hs0 : 0 < s) (hsn : s < n) (h2s : 2 * s ≠ n) (h3s1 : 3 * s ≠ n) (h3s2 : 3 * s ≠ 2 * n) :
    auxiliaryFactor (generalizedPetersen n s) = (n : ℝ) := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have h := auxiliaryFactor_eq_half_of_hom_matchingSplit_perfectMatching
    (SimpleGraph.Hom.id (G := generalizedPetersen n s))
    (generalizedPetersen_matchingSplitCert n s hn hs0 hsn h2s h3s1 h3s2)
    Sum.swap
    (fun x => by cases x <;> rfl)
    (by rintro (i | i) <;> rfl)
  rw [h]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  ring


/-- For every triangle-free Generalized Petersen graph `GP(n, s)`, `Λ(GP(n, s)) = α_f(GP(n, s))`. -/
theorem generalizedPetersen_auxiliaryFactor_eq_fractionalIndependenceNumber (n s : ℕ)
    (hn : 4 ≤ n) (hs0 : 0 < s) (hsn : s < n)
    (h2s : 2 * s ≠ n) (h3s : 3 * s ≠ n) (h3s2 : 3 * s ≠ 2 * n) :
    auxiliaryFactor (generalizedPetersen n s) =
      fractionalIndependenceNumber (generalizedPetersen n s) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_matchingSplit_perfectMatching
    SimpleGraph.Hom.id
    (generalizedPetersen_matchingSplitCert n s hn hs0 hsn h2s h3s h3s2)
    Sum.swap
    (fun v => by cases v <;> rfl)
    (fun v => by cases v <;> simp [generalizedPetersen])

end GeneralizedPetersen

section PetersenGraph

/-- The Petersen graph `KG(5, 2) = GP(5, 2)` on `Fin 5 ⊕ Fin 5`. -/
abbrev petersenGraph : SimpleGraph (Fin 5 ⊕ Fin 5) := generalizedPetersen 5 2

/-- **Exact Auxiliary-Factor Multiplicativity on the Petersen Graph (`χ_c = 3`)**:
`Λ(KG(5, 2)) = 5`. -/
theorem petersen_auxiliaryFactor_eq_five :
    auxiliaryFactor petersenGraph = 5 := by
  simpa using generalizedPetersen_auxiliaryFactor_eq 5 2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **Auxiliary-Factor Equality with Fractional Independence on the Petersen Graph**:
`Λ(KG(5, 2)) = α_f(KG(5, 2))`. -/
theorem petersen_auxiliaryFactor_eq_fractionalIndependenceNumber :
    auxiliaryFactor petersenGraph = fractionalIndependenceNumber petersenGraph :=
  generalizedPetersen_auxiliaryFactor_eq_fractionalIndependenceNumber 5 2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end PetersenGraph

end TruthMines.ShannonCapacityComputability
