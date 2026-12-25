module

public import TruthMines.Results.PHPPseudoSolutions.Defs
public import TruthMines.Results.PHPPseudoSolutions.OctetDesign
public import TruthMines.Results.PHPPseudoSolutions.ProbeDuality
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Degree-2 Conflict Search Trees and Distribution Transfer to `OmegaRestrictedWithHoles`

Proves:
1. **Prime-Field Linearity & Non-Vacuity (`omegaWithHoles_nonempty_and_designs`,
   `omegaRestrictedWithHoles_nonempty_and_designs`)**:
   Every element of `OmegaWithHoles n p m d` and `OmegaRestrictedWithHoles n p m d₀ d hd` is a
   valid `negPHPSystem n p` design, and both sets are nonempty whenever `1 ≤ d`, `2 * d ≤ m + 1`,
   and `m ≤ n` (handling both even and odd remaining-hole counts `m`).
2. **Degree-2 Adaptive Conflict Tree of Height `≤ Nat.clog 2 n + t` and Distribution Transfer
   to the Distinct-Map Set `OmegaRestrictedWithHoles n p m d₀ d hd`
   (`exists_conflict_tree_omegaRestrictedWithHoles_le`)**:
   Combines hole-deficit binary search ($\lceil \log_2 n \rceil$ degree-1 queries) with $t$
   probabilistic linear probes on the discovered unassigned hole $j^* \in R^\rho$ to output a
   degree-2 conflict pair directly in $\lceil \log_2 n \rceil + t$ queries without a second
   pigeon binary search, and transfers the pair-distribution bound to the distinct-map set
   `OmegaRestrictedWithHoles n p m d₀ d hd` via column-identifiability ($\ge 1 - m(m+1)/p^{m+1}
   \ge 3/8$ for all $m \ge 4, p \ge 2$), yielding
   `conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T ≤ (8 / 3) * (1 / p^t + 1 / p^m)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PHPPseudoSolutions

open scoped BigOperators Classical

/-! ### Part 1: `PHPRestriction` Cardinalities, Prime-Field Linearity, and Design Lifting -/

lemma card_unassignedPigeons_of_nRho {n m : ℕ} (ρ : PHPRestriction n)
    (hm : ρ.nRho = m) (_hmn : m ≤ n) :
    ρ.unassignedPigeons.card = m + 1 := by
  let mappedP := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => ρ.assign i ≠ none)
  let mappedH := (Finset.univ : Finset (Fin n)).filter
    (fun j => ¬ ∀ i : Fin (n + 1), ρ.assign i ≠ some j)
  have hbij : mappedP.card = mappedH.card := by
    refine Finset.card_bij
      (fun i hi => (ρ.assign i).get
        (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hi).2))
      (fun i hi => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hall
        have hne : ρ.assign i ≠ none := (Finset.mem_filter.mp hi).2
        exact hall i (Option.some_get (Option.isSome_iff_ne_none.mpr hne)).symm)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 : some ((ρ.assign i₁).get
            (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hi₁).2)) = ρ.assign i₁ :=
          Option.some_get _
        have h2 : some ((ρ.assign i₂).get
            (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hi₂).2)) = ρ.assign i₂ :=
          Option.some_get _
        rw [heq] at h1
        exact ρ.inj i₁ i₂ _ h1.symm h2.symm)
      (fun j hj => by
        have hnot : ¬ ∀ i : Fin (n + 1), ρ.assign i ≠ some j := (Finset.mem_filter.mp hj).2
        push Not at hnot
        rcases hnot with ⟨i, hi⟩
        have hne : ρ.assign i ≠ none := by rw [hi]; simp
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩, ?_⟩
        exact Option.some.inj ((Option.some_get _).trans hi))
  have hP_part : ρ.unassignedPigeons.card + mappedP.card = n + 1 := by
    simpa [PHPRestriction.unassignedPigeons, mappedP, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1))))
        (p := fun i : Fin (n + 1) => ρ.assign i = none))
  have hH_part : ρ.unassignedHoles.card + mappedH.card = n := by
    simpa [PHPRestriction.unassignedHoles, mappedH, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun j : Fin n => ∀ i : Fin (n + 1), ρ.assign i ≠ some j))
  unfold PHPRestriction.nRho at hm
  omega

/-- Canonical restriction mapping pigeons `0, ..., n - m - 1` to holes `0, ..., n - m - 1`
and leaving `m` unassigned holes `n - m, ..., n - 1`. -/
def canonicalPHPRestriction {n m : ℕ} (hmn : m ≤ n) : PHPRestriction n where
  assign i := if h : i.1 < n - m then some ⟨i.1, by omega⟩ else none
  inj i₁ i₂ j h₁ h₂ := by
    by_cases c₁ : i₁.1 < n - m
    · by_cases c₂ : i₂.1 < n - m
      · simp only [c₁, c₂, ↓reduceDIte, Option.some.injEq] at h₁ h₂
        have hv : i₁.1 = i₂.1 := congrArg (fun x : Fin n => x.1) (h₁.trans h₂.symm)
        exact Fin.ext hv
      · simp [c₂] at h₂
    · simp [c₁] at h₁

lemma canonicalPHPRestriction_mem_resWithHoles {n m : ℕ} (hmn : m ≤ n) :
    canonicalPHPRestriction hmn ∈ ResWithHoles n m := by
  rw [ResWithHoles, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold PHPRestriction.nRho PHPRestriction.unassignedHoles canonicalPHPRestriction
  have heq : (Finset.univ : Finset (Fin n)).filter
      (fun j : Fin n => ∀ i : Fin (n + 1),
        (if h : i.1 < n - m then some (⟨i.1, by omega⟩ : Fin n) else none) ≠ some j) =
      (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => n - m ≤ j.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hall
      by_contra hlt
      have hlt' : j.1 < n - m := by omega
      have hspec := hall ⟨j.1, by omega⟩
      simp [hlt'] at hspec
    · intro hge i
      by_cases hi : i.1 < n - m
      · simp only [hi, ↓reduceDIte, ne_eq, Option.some.injEq]
        intro heq_j
        have hv : i.1 = j.1 := congrArg Fin.val heq_j
        omega
      · simp [hi]
  rw [heq]
  refine Finset.card_bij (fun (j : Fin n) _ => j.1 - (n - m))
    (fun j hj => by
      have hge : n - m ≤ j.1 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]; omega)
    (fun j₁ hj₁ j₂ hj₂ h => by
      have h1 : n - m ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : n - m ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega))
    (fun k hk => by
      rw [Finset.mem_range] at hk
      refine ⟨⟨(n - m) + k, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
  |>.trans (Finset.card_range m)

/-- Every additive functional `L : LowDegPoly V p d → ZMod p` (`[NeZero p]`) is automatically
`ZMod p`-linear (`L (a • g) = a * L g`). -/
lemma addLowDeg_map_zero {V : Type} {p d : ℕ}
    {L : LowDegPoly V p d → ZMod p}
    (hadd : ∀ g h : LowDegPoly V p d, L (g + h) = L g + L h) :
    L 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (L 0)).symm)

lemma addLowDeg_map_smul {V : Type} {p d : ℕ} [NeZero p]
    {L : LowDegPoly V p d → ZMod p}
    (hadd : ∀ g h : LowDegPoly V p d, L (g + h) = L g + L h)
    (a : ZMod p) (g : LowDegPoly V p d) :
    L (a • g) = a * L g := by
  have hnat : ∀ k : ℕ, L (k • g) = (k : ZMod p) * L g := by
    intro k
    induction k with
    | zero =>
      rw [zero_smul, Nat.cast_zero, zero_mul]
      exact addLowDeg_map_zero hadd
    | succ k ih =>
      rw [succ_nsmul, hadd, ih, Nat.cast_succ, add_mul, one_mul]
  have hcast_smul : ∀ k : ℕ, ((k : ZMod p) • g) = k • g := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, zero_smul, zero_smul]
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]
  have hsmul_eq : a • g = a.val • g := by
    rw [← hcast_smul a.val, ZMod.natCast_zmod_val]
  rw [hsmul_eq, hnat a.val, ZMod.natCast_zmod_val]

/-- Upgrade any additive map `LowDegPoly V p d → ZMod p` (`[NeZero p]`) to a `ZMod p`-linear map. -/
def linearMapOfAddLowDeg {V : Type} {p d : ℕ} [NeZero p]
    (L : LowDegPoly V p d → ZMod p)
    (hadd : ∀ g h : LowDegPoly V p d, L (g + h) = L g + L h) :
    LowDegPoly V p d →ₗ[ZMod p] ZMod p where
  toFun := L
  map_add' := hadd
  map_smul' a g := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact addLowDeg_map_smul hadd a g

lemma restrictDesignDegree_isDesign {V : Type} {p d₀ d : ℕ}
    {F : Set (MvPolynomial V (ZMod p))} (hd : d₀ ≤ d)
    {ω : LowDegPoly V p d → ZMod p} (hω : IsDesign F d ω) :
    IsDesign F d₀ (restrictDesignDegree hd ω) where
  map_const a := hω.map_const a
  map_add g h := hω.map_add ⟨g.1, g.2.trans hd⟩ ⟨h.1, h.2.trans hd⟩
  map_axiom_mul f hf g hfg := hω.map_axiom_mul f hf ⟨g.1, g.2.trans hd⟩ (hfg.trans hd)

private lemma liftDesign_mul_zero_of_restrict_zero {n p d : ℕ} (ρ : PHPRestriction n)
    {L : LowDegPoly ρ.RestrictedVar p d → ZMod p}
    (hL0 : L 0 = 0)
    (f : MvPolynomial (PHPVar n) (ZMod p)) (g : LowDegPoly (PHPVar n) p d)
    (hfg : (f * g.1).totalDegree ≤ d)
    (hf0 : ρ.restrictPoly p f = 0) :
    ρ.liftDesign L ⟨f * g.1, hfg⟩ = 0 := by
  unfold PHPRestriction.liftDesign
  have hsub : ρ.restrictLowDeg p d ⟨f * g.1, hfg⟩ = 0 := by
    apply Subtype.ext
    show ρ.restrictPoly p (f * g.1) = 0
    rw [map_mul, hf0, zero_mul]
  rw [hsub, hL0]

private lemma liftDesign_mul_zero_of_restrict_mem {n p d : ℕ} (ρ : PHPRestriction n)
    {L : LowDegPoly ρ.RestrictedVar p d → ZMod p}
    (hL : IsDesign (ρ.restrictedSystem p) d L)
    (f : MvPolynomial (PHPVar n) (ZMod p)) (g : LowDegPoly (PHPVar n) p d)
    (hfg : (f * g.1).totalDegree ≤ d)
    (f' : MvPolynomial ρ.RestrictedVar (ZMod p))
    (hmem : f' ∈ ρ.restrictedSystem p)
    (hf' : ρ.restrictPoly p f = f') :
    ρ.liftDesign L ⟨f * g.1, hfg⟩ = 0 := by
  unfold PHPRestriction.liftDesign
  let g' : LowDegPoly ρ.RestrictedVar p d :=
    ⟨ρ.restrictPoly p g.1, (ρ.totalDegree_restrictPoly_le p g.1).trans g.2⟩
  have hmul : f' * g'.1 = ρ.restrictPoly p (f * g.1) := by
    change f' * ρ.restrictPoly p g.1 = _
    rw [← hf', ← map_mul]
  have hdeg' : (f' * g'.1).totalDegree ≤ d := by
    rw [hmul]
    exact (ρ.totalDegree_restrictPoly_le p (f * g.1)).trans hfg
  have hsub : ρ.restrictLowDeg p d ⟨f * g.1, hfg⟩ = ⟨f' * g'.1, hdeg'⟩ :=
    Subtype.ext hmul.symm
  rw [hsub]
  exact hL.map_axiom_mul f' hmem g' hdeg'

lemma liftDesign_isDesign {n p d : ℕ} [NeZero p] (ρ : PHPRestriction n)
    {L : LowDegPoly ρ.RestrictedVar p d → ZMod p}
    (hL : IsDesign (ρ.restrictedSystem p) d L) :
    IsDesign (negPHPSystem n p) d (ρ.liftDesign L) := by
  have hL0 : L 0 = 0 := addLowDeg_map_zero hL.map_add
  have hX : ∀ v : PHPVar n, ρ.restrictPoly p (MvPolynomial.X v) = ρ.substVar p v := by
    intro v; unfold PHPRestriction.restrictPoly; exact MvPolynomial.aeval_X _ v
  refine ⟨?_, ?_, ?_⟩
  · intro a
    unfold PHPRestriction.liftDesign
    have hsub : ρ.restrictLowDeg p d (constLowDeg a) = constLowDeg a :=
      Subtype.ext (by simp [PHPRestriction.restrictLowDeg, PHPRestriction.restrictPoly, constLowDeg])
    rw [hsub]
    exact hL.map_const a
  · intro g h
    unfold PHPRestriction.liftDesign
    have hsub : ρ.restrictLowDeg p d (g + h) =
        ρ.restrictLowDeg p d g + ρ.restrictLowDeg p d h :=
      Subtype.ext (map_add (ρ.restrictPoly p) g.1 h.1)
    rw [hsub]
    exact hL.map_add _ _
  · intro f hf g hfg
    rcases hf with (((⟨i₁, i₂, j, hne, rfl⟩ | ⟨i, j₁, j₂, hne, rfl⟩) | ⟨i, rfl⟩) | ⟨v, rfl⟩)
    · by_cases hs1 : ρ.assign i₁ = some j
      · have hnj : j ∉ ρ.unassignedHoles := by
          simp [PHPRestriction.unassignedHoles]; exact ⟨i₁, hs1⟩
        have hs2 : ρ.assign i₂ ≠ some j := fun h => hne (ρ.inj i₁ i₂ j hs1 h)
        refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
        rw [map_mul, hX (i₁, j), hX (i₂, j)]; unfold PHPRestriction.substVar; simp [hs1, hs2, hnj]
      · by_cases hs2 : ρ.assign i₂ = some j
        · have hnj : j ∉ ρ.unassignedHoles := by
            simp [PHPRestriction.unassignedHoles]; exact ⟨i₂, hs2⟩
          refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
          rw [map_mul, hX (i₁, j), hX (i₂, j)]; unfold PHPRestriction.substVar; simp [hs1, hs2, hnj]
        · by_cases hi1 : i₁ ∈ ρ.unassignedPigeons
          · by_cases hi2 : i₂ ∈ ρ.unassignedPigeons
            · by_cases hj : j ∈ ρ.unassignedHoles
              · have hmem : MvPolynomial.X ((⟨i₁, hi1⟩ : { i // i ∈ ρ.unassignedPigeons }), ⟨j, hj⟩) *
                    MvPolynomial.X ((⟨i₂, hi2⟩ : { i // i ∈ ρ.unassignedPigeons }), ⟨j, hj⟩) ∈
                    ρ.restrictedSystem p := by
                  unfold PHPRestriction.restrictedSystem negPHPSystemOn
                  exact Or.inl (Or.inl (Or.inl ⟨⟨i₁, hi1⟩, ⟨i₂, hi2⟩, ⟨j, hj⟩,
                    fun h => hne (congrArg Subtype.val h), rfl⟩))
                refine liftDesign_mul_zero_of_restrict_mem ρ hL _ g hfg _ hmem ?_
                rw [map_mul, hX (i₁, j), hX (i₂, j)]
                unfold PHPRestriction.substVar; simp [hs1, hs2, hi1, hi2, hj]
              · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
                rw [map_mul, hX (i₁, j), hX (i₂, j)]
                unfold PHPRestriction.substVar; simp [hs1, hs2, hi1, hi2, hj]
            · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
              rw [map_mul, hX (i₁, j), hX (i₂, j)]
              unfold PHPRestriction.substVar; simp [hs2, hi2]
          · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
            rw [map_mul, hX (i₁, j), hX (i₂, j)]
            unfold PHPRestriction.substVar; simp [hs1, hi1]
    · by_cases hs1 : ρ.assign i = some j₁
      · have hni : i ∉ ρ.unassignedPigeons := by simp [PHPRestriction.unassignedPigeons, hs1]
        refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
        rw [map_mul, hX (i, j₁), hX (i, j₂)]; unfold PHPRestriction.substVar; simp [hs1, hne, hni]
      · by_cases hs2 : ρ.assign i = some j₂
        · have hni : i ∉ ρ.unassignedPigeons := by simp [PHPRestriction.unassignedPigeons, hs2]
          refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
          rw [map_mul, hX (i, j₁), hX (i, j₂)]; unfold PHPRestriction.substVar; simp [hs2, hne.symm, hni]
        · by_cases hi : i ∈ ρ.unassignedPigeons
          · by_cases hj1 : j₁ ∈ ρ.unassignedHoles
            · by_cases hj2 : j₂ ∈ ρ.unassignedHoles
              · have hmem : MvPolynomial.X ((⟨i, hi⟩ : { i // i ∈ ρ.unassignedPigeons }), ⟨j₁, hj1⟩) *
                    MvPolynomial.X ((⟨i, hi⟩ : { i // i ∈ ρ.unassignedPigeons }), ⟨j₂, hj2⟩) ∈
                    ρ.restrictedSystem p := by
                  unfold PHPRestriction.restrictedSystem negPHPSystemOn
                  exact Or.inl (Or.inl (Or.inr ⟨⟨i, hi⟩, ⟨j₁, hj1⟩, ⟨j₂, hj2⟩,
                    fun h => hne (congrArg Subtype.val h), rfl⟩))
                refine liftDesign_mul_zero_of_restrict_mem ρ hL _ g hfg _ hmem ?_
                rw [map_mul, hX (i, j₁), hX (i, j₂)]
                unfold PHPRestriction.substVar; simp [hs1, hs2, hi, hj1, hj2]
              · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
                rw [map_mul, hX (i, j₁), hX (i, j₂)]
                unfold PHPRestriction.substVar; simp [hs1, hs2, hi, hj1, hj2]
            · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
              rw [map_mul, hX (i, j₁), hX (i, j₂)]
              unfold PHPRestriction.substVar; simp [hs1, hi, hj1]
          · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
            rw [map_mul, hX (i, j₁), hX (i, j₂)]
            unfold PHPRestriction.substVar; simp [hs1, hi]
    · by_cases hi : i ∈ ρ.unassignedPigeons
      · have hnone : ρ.assign i = none := (Finset.mem_filter.mp hi).2
        have hmem : (1 - ∑ j' : { j // j ∈ ρ.unassignedHoles },
            MvPolynomial.X ((⟨i, hi⟩ : { i // i ∈ ρ.unassignedPigeons }), j')) ∈
            ρ.restrictedSystem p := by
          unfold PHPRestriction.restrictedSystem negPHPSystemOn
          exact Or.inl (Or.inr ⟨⟨i, hi⟩, rfl⟩)
        refine liftDesign_mul_zero_of_restrict_mem ρ hL _ g hfg _ hmem ?_
        rw [map_sub, map_one, map_sum]
        congr 1
        have hterm : ∀ j : Fin n,
            ρ.restrictPoly p (MvPolynomial.X (i, j)) =
              if hj : j ∈ ρ.unassignedHoles then
                MvPolynomial.X ((⟨i, hi⟩ : { i // i ∈ ρ.unassignedPigeons }), ⟨j, hj⟩)
              else 0 := by
          intro j; rw [hX (i, j)]; unfold PHPRestriction.substVar; simp [hnone, hi]
        simp_rw [hterm]
        exact sum_dite_mem_eq_sum_subtype ρ.unassignedHoles
          (fun j' => MvPolynomial.X ((⟨i, hi⟩ : { i // i ∈ ρ.unassignedPigeons }), j'))
      · have hsome : ∃ j₀ : Fin n, ρ.assign i = some j₀ := by
          simp only [PHPRestriction.unassignedPigeons, Finset.mem_filter, Finset.mem_univ,
            true_and] at hi
          cases hopt : ρ.assign i with
          | none => exact absurd hopt hi
          | some j₀ => exact ⟨j₀, rfl⟩
        rcases hsome with ⟨j₀, hj₀⟩
        refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
        rw [map_sub, map_one, map_sum]
        have hterm : ∀ j : Fin n,
            ρ.restrictPoly p (MvPolynomial.X (i, j)) = if j = j₀ then 1 else 0 := by
          intro j
          rw [hX (i, j)]; unfold PHPRestriction.substVar; rw [hj₀]
          by_cases hj : j₀ = j
          · subst hj; simp
          · have hne' : j ≠ j₀ := Ne.symm hj
            have hni : i ∉ ρ.unassignedPigeons := by
              simp [PHPRestriction.unassignedPigeons, hj₀]
            simp [hj, hne', hni]
        simp_rw [hterm]
        simp
    · by_cases hs : ρ.assign v.1 = some v.2
      · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
        rw [map_sub, map_pow, hX v]; unfold PHPRestriction.substVar; simp [hs]
      · by_cases hi : v.1 ∈ ρ.unassignedPigeons
        · by_cases hj : v.2 ∈ ρ.unassignedHoles
          · have hmem : (MvPolynomial.X ((⟨v.1, hi⟩ : { i // i ∈ ρ.unassignedPigeons }), ⟨v.2, hj⟩) ^ 2 -
                MvPolynomial.X ((⟨v.1, hi⟩ : { i // i ∈ ρ.unassignedPigeons }), ⟨v.2, hj⟩)) ∈
                ρ.restrictedSystem p := by
              unfold PHPRestriction.restrictedSystem negPHPSystemOn
              exact Or.inr ⟨(⟨v.1, hi⟩, ⟨v.2, hj⟩), rfl⟩
            refine liftDesign_mul_zero_of_restrict_mem ρ hL _ g hfg _ hmem ?_
            rw [map_sub, map_pow, hX v]; unfold PHPRestriction.substVar; simp [hs, hi, hj]
          · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
            rw [map_sub, map_pow, hX v]; unfold PHPRestriction.substVar; simp [hs, hi, hj]
        · refine liftDesign_mul_zero_of_restrict_zero ρ hL0 _ g hfg ?_
          rw [map_sub, map_pow, hX v]; unfold PHPRestriction.substVar; simp [hs, hi]

lemma desRhoSet_nonempty {n p m d : ℕ} [NeZero p]
    (hd : 1 ≤ d) (hdm : 2 * d ≤ m + 1)
    {ρ : PHPRestriction n} (hρ : ρ ∈ ResWithHoles n m) :
    (DesRhoSet p d ρ).Nonempty := by
  have hm : ρ.nRho = m := (Finset.mem_filter.mp hρ).2
  have hm_pos : 1 ≤ m := by omega
  have hH_card : Fintype.card { j : Fin n // j ∈ ρ.unassignedHoles } = m := by
    rw [Fintype.card_coe]; exact hm
  have hneH : ρ.unassignedHoles.Nonempty :=
    Finset.card_pos.mp (by unfold PHPRestriction.nRho at hm; omega)
  rcases hneH with ⟨j₀, hj₀⟩
  rcases exists_octet_design { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons }
      { j : Fin n // j ∈ ρ.unassignedHoles } p d hd (by rw [hH_card]; exact hdm) ⟨j₀, hj₀⟩ with
    ⟨L, hDes, _, _, _⟩
  refine ⟨L, ?_⟩
  unfold DesRhoSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hDes

/-- **Constructive Non-Vacuity and Design Validity of `OmegaWithHoles n p m d`**:
For `1 ≤ d`, `2 * d ≤ m + 1`, `m ≤ n`, `OmegaWithHoles n p m d` is nonempty and consists entirely
of degree-`d` `negPHPSystem n p` designs. -/
theorem omegaWithHoles_nonempty_and_designs (n p m d : ℕ) [NeZero p]
    (hd : 1 ≤ d) (hdm : 2 * d ≤ m + 1) (hmn : m ≤ n) :
    (OmegaWithHoles n p m d).Nonempty ∧
    ∀ ω ∈ OmegaWithHoles n p m d, IsDesign (negPHPSystem n p) d ω := by
  refine ⟨?_, ?_⟩
  · have hρ := canonicalPHPRestriction_mem_resWithHoles hmn
    rcases desRhoSet_nonempty (p := p) hd hdm hρ with ⟨L, hL⟩
    refine ⟨(canonicalPHPRestriction hmn).liftDesign L, ?_⟩
    unfold OmegaWithHoles OmegaPairWithHoles
    exact Finset.mem_image.mpr ⟨⟨canonicalPHPRestriction hmn, L⟩,
      Finset.mem_sigma.mpr ⟨hρ, hL⟩, rfl⟩
  · intro ω hω
    unfold OmegaWithHoles OmegaPairWithHoles at hω
    rcases Finset.mem_image.mp hω with ⟨⟨ρ, L⟩, hs, rfl⟩
    rcases Finset.mem_sigma.mp hs with ⟨_, hL⟩
    unfold DesRhoSet at hL
    have hDesL : IsDesign (ρ.restrictedSystem p) d L := (Finset.mem_filter.mp hL).2
    exact liftDesign_isDesign ρ hDesL

/-- **Constructive Non-Vacuity and Design Validity of `OmegaRestrictedWithHoles n p m d₀ d hd₀`**:
For `1 ≤ d`, `d₀ ≤ d`, `2 * d ≤ m + 1`, `m ≤ n`, `OmegaRestrictedWithHoles n p m d₀ d hd₀` is
nonempty and consists entirely of degree-`d₀` `negPHPSystem n p` designs. -/
theorem omegaRestrictedWithHoles_nonempty_and_designs (n p m d₀ d : ℕ) [NeZero p]
    (hd : 1 ≤ d) (hd₀ : d₀ ≤ d) (hdm : 2 * d ≤ m + 1) (hmn : m ≤ n) :
    (OmegaRestrictedWithHoles n p m d₀ d hd₀).Nonempty ∧
    ∀ ω ∈ OmegaRestrictedWithHoles n p m d₀ d hd₀, IsDesign (negPHPSystem n p) d₀ ω := by
  rcases omegaWithHoles_nonempty_and_designs n p m d hd hdm hmn with ⟨hne, hdesigns⟩
  refine ⟨hne.image (restrictDesignDegree hd₀), ?_⟩
  intro ω hω
  rcases Finset.mem_image.mp hω with ⟨ω', hω', rfl⟩
  exact restrictDesignDegree_isDesign hd₀ (hdesigns ω' hω')

/-! ### Part 2: Degree-2 Conflict Pairs and Height-`(Nat.clog 2 n + t)` Conflict Search Tree -/

/-- Degree-`≤ d₀` variable $x_{ij}$ (`1 ≤ d₀`). -/
noncomputable def lowDegX {n p d₀ : ℕ} (hd1 : 1 ≤ d₀) (i : Fin (n + 1)) (j : Fin n) :
    LowDegPoly (PHPVar n) p d₀ :=
  ⟨MvPolynomial.X (i, j), (totalDegree_X_le_one_ring (i, j)).trans hd1⟩

/-- Degree-`≤ d₀` column sum $S_j = \sum_{i \in [n + 1]} x_{ij}$. -/
noncomputable def holeColSumLowDeg {n p d₀ : ℕ} (hd1 : 1 ≤ d₀) (j : Fin n) :
    LowDegPoly (PHPVar n) p d₀ :=
  ∑ i : Fin (n + 1), lowDegX hd1 i j

/-- Degree-`≤ d₀` hole-deficit polynomial $\delta_j = (\sum_{i \in [n + 1]} x_{ij}) - 1$. -/
noncomputable def holeDeficitLowDeg {n p d₀ : ℕ} (hd1 : 1 ≤ d₀) (j : Fin n) :
    LowDegPoly (PHPVar n) p d₀ :=
  holeColSumLowDeg hd1 j - constLowDeg 1

/-- Degree-`≤ d₀` weighted column probe $\sum_{i \in [n + 1]} w_i x_{ij}$. -/
noncomputable def weightedColLowDeg {n p d₀ : ℕ} (hd1 : 1 ≤ d₀)
    (w : Fin (n + 1) → ZMod p) (j : Fin n) : LowDegPoly (PHPVar n) p d₀ :=
  ∑ i : Fin (n + 1), w i • lowDegX hd1 i j

lemma totalDegree_weightedColLowDeg_le_one {n p d₀ : ℕ} (hd1 : 1 ≤ d₀)
    (w : Fin (n + 1) → ZMod p) (j : Fin n) :
    (weightedColLowDeg hd1 w j).1.totalDegree ≤ 1 := by
  unfold weightedColLowDeg
  rw [AddSubmonoidClass.coe_finsetSum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le (fun i _ => ?_)
  change (w i • MvPolynomial.X (R := ZMod p) (i, j)).totalDegree ≤ 1
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_X_le_one_ring (i, j)

lemma totalDegree_holeDeficitLowDeg_le_one {n d₀ : ℕ} (p : ℕ) (hd1 : 1 ≤ d₀) (j : Fin n) :
    (holeDeficitLowDeg (p := p) hd1 j).1.totalDegree ≤ 1 := by
  have hcol : (holeColSumLowDeg (p := p) hd1 j).1.totalDegree ≤ 1 := by
    unfold holeColSumLowDeg
    rw [AddSubmonoidClass.coe_finsetSum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    exact Finset.sup_le (fun i _ => totalDegree_X_le_one_ring (i, j))
  have hval : (holeDeficitLowDeg (p := p) hd1 j).1 =
      (holeColSumLowDeg (p := p) hd1 j).1 + MvPolynomial.C (-1 : ZMod p) := by
    unfold holeDeficitLowDeg constLowDeg
    change (holeColSumLowDeg (p := p) hd1 j).1 - MvPolynomial.C (1 : ZMod p) = _
    simp; ring
  rw [hval]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hcol ?_)
  rw [MvPolynomial.totalDegree_C]
  exact Nat.zero_le 1

lemma design_eval_weighted_mul_holeDeficit_eq_zero {n p d₀ : ℕ} [NeZero p]
    (hd2 : 2 ≤ d₀) (w : Fin (n + 1) → ZMod p) (j : Fin n)
    {ω : LowDegPoly (PHPVar n) p d₀ → ZMod p}
    (hω : IsDesign (negPHPSystem n p) d₀ ω)
    (hdeg : ((weightedColLowDeg (by omega : 1 ≤ d₀) w j).1 *
      (holeDeficitLowDeg (by omega : 1 ≤ d₀) j).1).totalDegree ≤ d₀) :
    ω ⟨(weightedColLowDeg (by omega : 1 ≤ d₀) w j).1 *
      (holeDeficitLowDeg (by omega : 1 ≤ d₀) j).1, hdeg⟩ = 0 := by
  have hd1 : 1 ≤ d₀ := by omega
  let ωlin := linearMapOfAddLowDeg ω hω.map_add
  have hone_deg : (1 : MvPolynomial (PHPVar n) (ZMod p)).totalDegree ≤ d₀ := by simp
  let oneLD : LowDegPoly (PHPVar n) p d₀ := ⟨1, hone_deg⟩
  have hbool_deg : ∀ i : Fin (n + 1),
      ((MvPolynomial.X (R := ZMod p) (i, j) ^ 2 - MvPolynomial.X (i, j)) * 1).totalDegree ≤ d₀ := by
    intro i
    rw [mul_one]
    have hneg : MvPolynomial.X (R := ZMod p) (i, j) ^ 2 - MvPolynomial.X (i, j) =
        MvPolynomial.X (i, j) ^ 2 + MvPolynomial.C (-1 : ZMod p) * MvPolynomial.X (i, j) := by
      simp; ring
    rw [hneg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact ((MvPolynomial.totalDegree_pow _ _).trans
        (by simpa using Nat.mul_le_mul_left 2 (totalDegree_X_le_one_ring (i, j)))).trans hd2
    · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans hd1
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact totalDegree_X_le_one_ring (i, j)
  have hpcoll_deg : ∀ i₁ i₂ : Fin (n + 1),
      ((MvPolynomial.X (R := ZMod p) (i₁, j) * MvPolynomial.X (i₂, j)) * 1).totalDegree ≤ d₀ := by
    intro i₁ i₂
    rw [mul_one]
    refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans hd2
    have h1 := totalDegree_X_le_one_ring (R := ZMod p) (i₁, j)
    have h2 := totalDegree_X_le_one_ring (R := ZMod p) (i₂, j)
    omega
  let boolLD (i : Fin (n + 1)) : LowDegPoly (PHPVar n) p d₀ :=
    ⟨(MvPolynomial.X (i, j) ^ 2 - MvPolynomial.X (i, j)) * 1, hbool_deg i⟩
  let pcollLD (i₁ i₂ : Fin (n + 1)) : LowDegPoly (PHPVar n) p d₀ :=
    ⟨(MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)) * 1, hpcoll_deg i₁ i₂⟩
  have hbool0 : ∀ i : Fin (n + 1), ωlin (boolLD i) = 0 := fun i =>
    hω.map_axiom_mul _ (Or.inr ⟨(i, j), rfl⟩) oneLD (hbool_deg i)
  have hpcoll0 : ∀ (i : Fin (n + 1)) {i' : Fin (n + 1)},
      i' ∈ (Finset.univ : Finset (Fin (n + 1))).erase i → ωlin (pcollLD i i') = 0 := by
    intro i i' hi'
    have hne : i ≠ i' := (Finset.mem_erase.mp hi').1.symm
    exact hω.map_axiom_mul _ (Or.inl (Or.inl (Or.inl ⟨i, i', j, hne, rfl⟩)))
      oneLD (hpcoll_deg i i')
  have hdecomp :
      (⟨(weightedColLowDeg hd1 w j).1 * (holeDeficitLowDeg hd1 j).1, hdeg⟩ :
        LowDegPoly (PHPVar n) p d₀) =
      ∑ i : Fin (n + 1), w i • (boolLD i +
        ∑ i' ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, pcollLD i i') := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change (weightedColLowDeg hd1 w j).1 * (holeDeficitLowDeg hd1 j).1 = _
    have hwlhs : (weightedColLowDeg hd1 w j).1 =
        ∑ i : Fin (n + 1), w i • MvPolynomial.X (R := ZMod p) (i, j) := by
      unfold weightedColLowDeg lowDegX
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    have hdlhs : (holeDeficitLowDeg (p := p) hd1 j).1 =
        (∑ i' : Fin (n + 1), MvPolynomial.X (R := ZMod p) (i', j)) - MvPolynomial.C 1 := by
      unfold holeDeficitLowDeg holeColSumLowDeg constLowDeg lowDegX
      change (∑ i' : Fin (n + 1), lowDegX (p := p) hd1 i' j).1 - MvPolynomial.C 1 = _
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hwlhs, hdlhs, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hrhs :
        (w i • (boolLD i +
          ∑ i' ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, pcollLD i i')).1 =
        w i • ((MvPolynomial.X (R := ZMod p) (i, j) ^ 2 - MvPolynomial.X (i, j)) +
          ∑ i' ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
            MvPolynomial.X (i, j) * MvPolynomial.X (i', j)) := by
      change w i • ((boolLD i).1 +
        (∑ i' ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, pcollLD i i').1) = _
      rw [AddSubmonoidClass.coe_finsetSum]
      simp [boolLD, pcollLD]
    rw [hrhs, smul_mul_assoc]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun i' : Fin (n + 1) => MvPolynomial.X (R := ZMod p) (i', j)) (Finset.mem_univ i)]
    rw [map_one]
    have hmul_sum : MvPolynomial.X (R := ZMod p) (i, j) *
        (∑ x ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, MvPolynomial.X (x, j)) =
        ∑ x ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
          MvPolynomial.X (i, j) * MvPolynomial.X (x, j) := Finset.mul_sum _ _ _
    calc MvPolynomial.X (R := ZMod p) (i, j) *
          ((MvPolynomial.X (i, j) +
            ∑ x ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, MvPolynomial.X (x, j)) - 1)
      _ = (MvPolynomial.X (i, j) ^ 2 - MvPolynomial.X (i, j)) +
          MvPolynomial.X (i, j) *
            (∑ x ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, MvPolynomial.X (x, j)) := by ring
      _ = (MvPolynomial.X (i, j) ^ 2 - MvPolynomial.X (i, j)) +
          ∑ x ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
            MvPolynomial.X (i, j) * MvPolynomial.X (x, j) := by rw [hmul_sum]
  change ωlin ⟨(weightedColLowDeg hd1 w j).1 * (holeDeficitLowDeg hd1 j).1, hdeg⟩ = 0
  rw [hdecomp, map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [map_smul, map_add, hbool0 i, zero_add, map_sum,
    Finset.sum_eq_zero (fun i' hi' => hpcoll0 i hi'), smul_zero]

/-- Whenever `2 ≤ d₀` (`[Fact p.Prime]`), if `ω` is a degree-`d₀` `negPHPSystem n p` design with
`ω (weightedColLowDeg hd1 w j) ≠ 0` and `ω (holeDeficitLowDeg hd1 j) ≠ 0`, then
`(weightedColLowDeg hd1 w j, holeDeficitLowDeg hd1 j)` is a valid conflict pair for `ω`. -/
lemma isConflictPair_weighted_holeDeficit {n p d₀ : ℕ} [Fact p.Prime]
    (hd2 : 2 ≤ d₀) (w : Fin (n + 1) → ZMod p) (j : Fin n)
    {ω : LowDegPoly (PHPVar n) p d₀ → ZMod p}
    (hω : IsDesign (negPHPSystem n p) d₀ ω)
    (hw_ne : ω (weightedColLowDeg (by omega : 1 ≤ d₀) w j) ≠ 0)
    (hdef_ne : ω (holeDeficitLowDeg (by omega : 1 ≤ d₀) j) ≠ 0) :
    IsConflictPair ω
      (weightedColLowDeg (by omega : 1 ≤ d₀) w j, holeDeficitLowDeg (by omega : 1 ≤ d₀) j) := by
  have hd1 : 1 ≤ d₀ := by omega
  have hdeg : ((weightedColLowDeg hd1 w j).1 * (holeDeficitLowDeg hd1 j).1).totalDegree ≤ d₀ := by
    refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans hd2
    have h1 := totalDegree_weightedColLowDeg_le_one (p := p) hd1 w j
    have h2 := totalDegree_holeDeficitLowDeg_le_one p hd1 j
    omega
  refine ⟨hdeg, ?_⟩
  rw [design_eval_weighted_mul_holeDeficit_eq_zero hd2 w j hω hdeg]
  exact mul_ne_zero hw_ne hdef_ne

lemma design_eval_sum_holeDeficitLowDeg {n p d₀ : ℕ} [NeZero p]
    (hd1 : 1 ≤ d₀) {ω : LowDegPoly (PHPVar n) p d₀ → ZMod p}
    (hω : IsDesign (negPHPSystem n p) d₀ ω) :
    ω (∑ j : Fin n, holeDeficitLowDeg hd1 j) = 1 := by
  let ωlin := linearMapOfAddLowDeg ω hω.map_add
  have htot_deg : ∀ i : Fin (n + 1),
      ((1 - ∑ j : Fin n, MvPolynomial.X (R := ZMod p) (i, j)) * 1).totalDegree ≤ d₀ := by
    intro i
    rw [mul_one]
    have hneg : (1 : MvPolynomial (PHPVar n) (ZMod p)) - ∑ j : Fin n, MvPolynomial.X (i, j) =
        1 + MvPolynomial.C (-1 : ZMod p) * ∑ j : Fin n, MvPolynomial.X (i, j) := by
      simp; ring
    rw [hneg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    exact Finset.sup_le (fun j _ => (totalDegree_X_le_one_ring (i, j)).trans hd1)
  let oneLD : LowDegPoly (PHPVar n) p d₀ := constLowDeg 1
  let totLD (i : Fin (n + 1)) : LowDegPoly (PHPVar n) p d₀ :=
    ⟨(1 - ∑ j : Fin n, MvPolynomial.X (i, j)) * 1, htot_deg i⟩
  have htot0 : ∀ i : Fin (n + 1), ωlin (totLD i) = 0 := by
    intro i
    have h1eq : oneLD.1 = 1 := by simp [oneLD, constLowDeg]
    have hdeg' : ((1 - ∑ j : Fin n, MvPolynomial.X (R := ZMod p) (i, j)) * oneLD.1).totalDegree ≤ d₀ := by
      rw [h1eq]; exact htot_deg i
    have hsub : totLD i = ⟨(1 - ∑ j : Fin n, MvPolynomial.X (i, j)) * oneLD.1, hdeg'⟩ :=
      Subtype.ext (by dsimp [totLD]; rw [h1eq])
    change ω (totLD i) = 0
    rw [hsub]
    exact hω.map_axiom_mul _ (Or.inl (Or.inr ⟨i, rfl⟩)) oneLD hdeg'
  have hsum_id :
      (∑ j : Fin n, holeDeficitLowDeg (p := p) hd1 j) + (∑ i : Fin (n + 1), totLD i) =
        constLowDeg 1 := by
    apply Subtype.ext
    rw [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    have hlhs : (∑ x : Fin n, (holeDeficitLowDeg (p := p) hd1 x).1) =
        ∑ x : Fin n, ((∑ i : Fin (n + 1), MvPolynomial.X (R := ZMod p) (i, x)) - 1) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold holeDeficitLowDeg holeColSumLowDeg constLowDeg lowDegX
      change (∑ i : Fin (n + 1), lowDegX (p := p) hd1 i x).1 - MvPolynomial.C 1 = _
      rw [AddSubmonoidClass.coe_finsetSum, map_one]
      rfl
    have hrhs : (∑ x : Fin (n + 1), (totLD x).1) =
        ∑ x : Fin (n + 1), (1 - ∑ j : Fin n, MvPolynomial.X (R := ZMod p) (x, j)) := by
      refine Finset.sum_congr rfl (fun x _ => mul_one _)
    rw [hlhs, hrhs, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    unfold constLowDeg
    simp
  have htot_sum : ωlin (∑ i : Fin (n + 1), totLD i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => htot0 i)
  have hev : ωlin ((∑ j : Fin n, holeDeficitLowDeg hd1 j) + ∑ i : Fin (n + 1), totLD i) = 1 := by
    rw [hsum_id]
    exact hω.map_const 1
  rw [map_add, htot_sum, add_zero] at hev
  exact hev

/-- Phase 2 of the Suggestion-2 conflict tree: at most `rem` linear probes `A idx` on column
`jStar`, outputting the degree-2 conflict pair `(weightedColLowDeg (A idx) jStar,
holeDeficitLowDeg jStar)` immediately on the first nonzero answer. -/
noncomputable def conflictProbeTree {n p d₀ t : ℕ} (hd1 : 1 ≤ d₀)
    (A : Fin t → Fin (n + 1) → ZMod p) (jStar : Fin n) (idx : ℕ) :
    ℕ → SearchTree (PHPVar n) p d₀ (LowDegPoly (PHPVar n) p d₀ × LowDegPoly (PHPVar n) p d₀)
  | 0 => .leaf (weightedColLowDeg hd1 (fun _ => 1) jStar, holeDeficitLowDeg hd1 jStar)
  | rem + 1 =>
      if hidx : idx < t then
        .node (weightedColLowDeg hd1 (A ⟨idx, hidx⟩) jStar) (fun a =>
          if a ≠ 0 then
            .leaf (weightedColLowDeg hd1 (A ⟨idx, hidx⟩) jStar, holeDeficitLowDeg hd1 jStar)
          else
            conflictProbeTree hd1 A jStar (idx + 1) rem)
      else
        .leaf (weightedColLowDeg hd1 (fun _ => 1) jStar, holeDeficitLowDeg hd1 jStar)

lemma height_conflictProbeTree_le {n p d₀ t : ℕ} [NeZero p] (hd1 : 1 ≤ d₀)
    (A : Fin t → Fin (n + 1) → ZMod p) (jStar : Fin n) :
    ∀ (rem idx : ℕ), (conflictProbeTree hd1 A jStar idx rem).height ≤ rem
  | 0, _ => le_refl 0
  | rem + 1, idx => by
      unfold conflictProbeTree
      by_cases hidx : idx < t
      · simp only [hidx, ↓reduceDIte, SearchTree.height]
        have hsup : Finset.univ.sup (fun a : ZMod p =>
            (if a ≠ 0 then
              SearchTree.leaf
                (weightedColLowDeg hd1 (A ⟨idx, hidx⟩) jStar, holeDeficitLowDeg hd1 jStar)
            else conflictProbeTree hd1 A jStar (idx + 1) rem).height) ≤ rem := by
          refine Finset.sup_le (fun a _ => ?_)
          by_cases ha0 : a = 0
          · simp only [ne_eq, ha0, not_true_eq_false, ↓reduceIte]
            exact height_conflictProbeTree_le hd1 A jStar rem (idx + 1)
          · simp [ha0, SearchTree.height]
        omega
      · simp [hidx, SearchTree.height]

lemma conflictProbeTree_succeeds_of_exists_nonzero {n p d₀ t : ℕ} [Fact p.Prime]
    (hd2 : 2 ≤ d₀) (A : Fin t → Fin (n + 1) → ZMod p) (jStar : Fin n)
    {ω : LowDegPoly (PHPVar n) p d₀ → ZMod p}
    (hω : IsDesign (negPHPSystem n p) d₀ ω)
    (hdef_ne : ω (holeDeficitLowDeg (by omega : 1 ≤ d₀) jStar) ≠ 0) :
    ∀ (rem idx : ℕ),
      t - idx ≤ rem →
      (∃ r : Fin t, idx ≤ r.1 ∧ ω (weightedColLowDeg (by omega : 1 ≤ d₀) (A r) jStar) ≠ 0) →
      IsConflictPair ω ((conflictProbeTree (by omega : 1 ≤ d₀) A jStar idx rem).eval ω)
  | 0, idx, hrem, ⟨r, hle, _⟩ => by
      have : 1 ≤ t - idx := by omega
      omega
  | rem + 1, idx, hrem, ⟨r, hle, hr_ne⟩ => by
      have hd1 : 1 ≤ d₀ := by omega
      have hidx : idx < t := lt_of_le_of_lt hle r.2
      unfold conflictProbeTree
      simp only [hidx, ↓reduceDIte, SearchTree.eval]
      by_cases ha0 : ω (weightedColLowDeg hd1 (A ⟨idx, hidx⟩) jStar) = 0
      · simp only [ne_eq, ha0, not_true_eq_false, ↓reduceIte]
        have hr_gt : idx + 1 ≤ r.1 := by
          by_cases heq : r.1 = idx
          · exfalso
            have hr_eq : r = ⟨idx, hidx⟩ := Fin.ext heq
            rw [← hr_eq] at ha0
            exact hr_ne ha0
          · omega
        exact conflictProbeTree_succeeds_of_exists_nonzero hd2 A jStar hω hdef_ne
          rem (idx + 1) (by omega) ⟨r, hr_gt, hr_ne⟩
      · simp only [ne_eq, ha0, not_false_eq_true, ↓reduceIte, SearchTree.eval]
        exact isConflictPair_weighted_holeDeficit hd2 (A ⟨idx, hidx⟩) jStar hω ha0 hdef_ne

/-- Deterministic Phase 1 outcome `(jStar, sStar)` traced on `ω : LowDegPoly (PHPVar n) p d₀ → ZMod p`. -/
noncomputable def conflictBisectOutcome {n p d₀ : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d₀)
    (ω : LowDegPoly (PHPVar n) p d₀ → ZMod p) (lo hi : ℕ) (curVal : ZMod p) :
    ℕ → Fin n × ZMod p
  | 0 => (⟨if lo < n then lo else 0, by split_ifs <;> omega⟩, curVal)
  | fuel + 1 =>
      if hi ≤ lo + 1 then
        conflictBisectOutcome hn hd1 ω lo hi curVal fuel
      else
        let mid := (lo + hi) / 2
        let a := ω (intervalFinSum (holeDeficitLowDeg hd1) lo mid)
        if a ≠ 0 then conflictBisectOutcome hn hd1 ω lo mid a fuel
        else conflictBisectOutcome hn hd1 ω mid hi curVal fuel

/-- Full Suggestion-2 adaptive conflict search tree of height `≤ fuel + t`:
`fuel = Nat.clog 2 n` degree-1 hole-deficit bisection queries followed by either `0` queries
(if `1 + s* ≠ 0`) or at most `t` linear probes (`conflictProbeTree`). -/
noncomputable def conflictHoleBisectTree {n p d₀ t : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d₀)
    (A : Fin t → Fin (n + 1) → ZMod p) (lo hi : ℕ) (curVal : ZMod p) :
    ℕ → SearchTree (PHPVar n) p d₀ (LowDegPoly (PHPVar n) p d₀ × LowDegPoly (PHPVar n) p d₀)
  | 0 =>
      let jStar : Fin n := ⟨if lo < n then lo else 0, by split_ifs <;> omega⟩
      if 1 + curVal ≠ 0 then
        .leaf (weightedColLowDeg hd1 (fun _ => 1) jStar, holeDeficitLowDeg hd1 jStar)
      else
        conflictProbeTree hd1 A jStar 0 t
  | fuel + 1 =>
      if hi ≤ lo + 1 then
        conflictHoleBisectTree hn hd1 A lo hi curVal fuel
      else
        let mid := (lo + hi) / 2
        .node (intervalFinSum (holeDeficitLowDeg hd1) lo mid) (fun a =>
          if a ≠ 0 then conflictHoleBisectTree hn hd1 A lo mid a fuel
          else conflictHoleBisectTree hn hd1 A mid hi curVal fuel)

lemma height_conflictHoleBisectTree_le {n p d₀ t : ℕ} [NeZero p] (hn : 1 ≤ n) (hd1 : 1 ≤ d₀)
    (A : Fin t → Fin (n + 1) → ZMod p) :
    ∀ (fuel lo hi : ℕ) (curVal : ZMod p),
      (conflictHoleBisectTree hn hd1 A lo hi curVal fuel).height ≤ fuel + t
  | 0, lo, hi, curVal => by
      unfold conflictHoleBisectTree
      dsimp only
      by_cases hc : 1 + curVal = 0
      · simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte, zero_add]
        exact height_conflictProbeTree_le (p := p) hd1 A _ t 0
      · simp [hc, SearchTree.height]
  | fuel + 1, lo, hi, curVal => by
      unfold conflictHoleBisectTree
      by_cases hsingle : hi ≤ lo + 1
      · simp only [hsingle, ↓reduceIte]
        exact (height_conflictHoleBisectTree_le hn hd1 A fuel lo hi curVal).trans (by omega)
      · simp only [hsingle, ↓reduceIte, SearchTree.height]
        have hsup : Finset.univ.sup (fun a : ZMod p =>
            (if a ≠ 0 then conflictHoleBisectTree hn hd1 A lo ((lo + hi) / 2) a fuel
             else conflictHoleBisectTree hn hd1 A ((lo + hi) / 2) hi curVal fuel).height) ≤
            fuel + t := by
          refine Finset.sup_le (fun a _ => ?_)
          by_cases ha0 : a = 0
          · simp only [ne_eq, ha0, not_true_eq_false, ↓reduceIte]
            exact height_conflictHoleBisectTree_le hn hd1 A fuel ((lo + hi) / 2) hi curVal
          · simp only [ne_eq, ha0, not_false_eq_true, ↓reduceIte]
            exact height_conflictHoleBisectTree_le hn hd1 A fuel lo ((lo + hi) / 2) a
        omega

lemma eval_conflictHoleBisectTree_eq {n p d₀ t : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d₀)
    (A : Fin t → Fin (n + 1) → ZMod p) (ω : LowDegPoly (PHPVar n) p d₀ → ZMod p) :
    ∀ (fuel lo hi : ℕ) (curVal : ZMod p),
      let out := conflictBisectOutcome hn hd1 ω lo hi curVal fuel
      (conflictHoleBisectTree hn hd1 A lo hi curVal fuel).eval ω =
        (if 1 + out.2 ≠ 0 then
          SearchTree.leaf
            (weightedColLowDeg hd1 (fun _ => 1) out.1, holeDeficitLowDeg hd1 out.1)
        else
          conflictProbeTree hd1 A out.1 0 t).eval ω
  | 0, _, _, _ => rfl
  | fuel + 1, lo, hi, curVal => by
      unfold conflictHoleBisectTree conflictBisectOutcome
      by_cases hsingle : hi ≤ lo + 1
      · simp only [hsingle, ↓reduceIte]
        exact eval_conflictHoleBisectTree_eq hn hd1 A ω fuel lo hi curVal
      · simp only [hsingle, ↓reduceIte, SearchTree.eval]
        by_cases ha0 : ω (intervalFinSum (holeDeficitLowDeg hd1) lo ((lo + hi) / 2)) = 0
        · simp only [ne_eq, ha0, not_true_eq_false, ↓reduceIte]
          exact eval_conflictHoleBisectTree_eq hn hd1 A ω fuel ((lo + hi) / 2) hi curVal
        · simp only [ne_eq, ha0, not_false_eq_true, ↓reduceIte]
          exact eval_conflictHoleBisectTree_eq hn hd1 A ω fuel lo ((lo + hi) / 2) _

/-! ### Part 3: Projected Restricted Designs and Per-`ρ` Subgroup-Invariance Bounds -/

private lemma card_filter_closed_opaque
    {α_fn H : Type} [AddCommGroup α_fn] [Fintype α_fn]
    [AddCommGroup H] [Fintype H]
    (F : Finset α_fn) (K : AddSubgroup α_fn) (W : AddSubgroup H)
    (hclosed : ∀ x ∈ F, ∀ k : K, x + k.1 ∈ F)
    (π : α_fn →+ H)
    (hFW : ∀ x ∈ F, π x ∈ W)
    (hKW : ∀ k : K, π k.1 ∈ W)
    (hsurj : Function.Surjective (fun k : K => (⟨π k.1, hKW k⟩ : W)))
    (P : H → Prop) [DecidablePred P] :
    (F.filter (fun x => P (π x))).card * Fintype.card W =
      (Finset.univ.filter (fun w : W => P w.1)).card * F.card :=
  card_filter_closed_under_surjective_subgroup F K W hclosed π hFW hKW hsurj P

/-- Degree-`≤ d₀` variable $x_{q, j}$ inside `LowDegPoly ρ.RestrictedVar p d₀`. -/
noncomputable def lowDegRestrX {n p d₀ : ℕ} (hd1 : 1 ≤ d₀) (ρ : PHPRestriction n)
    (q : { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons })
    (j : { j : Fin n // j ∈ ρ.unassignedHoles }) :
    LowDegPoly ρ.RestrictedVar p d₀ :=
  ⟨MvPolynomial.X (q, j), (totalDegree_X_le_one_ring (q, j)).trans hd1⟩

lemma liftDesign_lowDegX_of_assign_some {n p d₀ : ℕ} [NeZero p] (hd1 : 1 ≤ d₀)
    (ρ : PHPRestriction n) {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hL0 : IsDesign (ρ.restrictedSystem p) d₀ L0)
    {iStar : Fin (n + 1)} {j : Fin n} (hs : ρ.assign iStar = some j) (i : Fin (n + 1)) :
    (ρ.liftDesign L0) (lowDegX hd1 i j) = if i = iStar then 1 else 0 := by
  have hL_zero : L0 0 = 0 := addLowDeg_map_zero hL0.map_add
  unfold PHPRestriction.liftDesign
  by_cases hi : i = iStar
  · subst hi
    have hsub : ρ.restrictLowDeg p d₀ (lowDegX hd1 i j) = constLowDeg 1 := by
      apply Subtype.ext
      show ρ.restrictPoly p (MvPolynomial.X (i, j)) = MvPolynomial.C 1
      unfold PHPRestriction.restrictPoly
      rw [MvPolynomial.aeval_X]
      unfold PHPRestriction.substVar
      simp [hs]
    rw [hsub, hL0.map_const 1]
    simp
  · have hns : ρ.assign i ≠ some j := fun h => hi (ρ.inj i iStar j h hs)
    have hnj : j ∉ ρ.unassignedHoles := by
      simp [PHPRestriction.unassignedHoles]; exact ⟨iStar, hs⟩
    have hsub : ρ.restrictLowDeg p d₀ (lowDegX hd1 i j) = 0 := by
      apply Subtype.ext
      show ρ.restrictPoly p (MvPolynomial.X (i, j)) = 0
      unfold PHPRestriction.restrictPoly
      rw [MvPolynomial.aeval_X]
      unfold PHPRestriction.substVar
      simp [hns, hnj]
    rw [hsub, hL_zero]
    simp [hi]

lemma liftDesign_lowDegX_of_unassignedHole {n p d₀ : ℕ} (hd1 : 1 ≤ d₀)
    (ρ : PHPRestriction n) {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hL0 : L0 0 = 0) {j : Fin n} (hj : j ∈ ρ.unassignedHoles) (i : Fin (n + 1)) :
    (ρ.liftDesign L0) (lowDegX hd1 i j) =
      if hi : i ∈ ρ.unassignedPigeons then L0 (lowDegRestrX hd1 ρ ⟨i, hi⟩ ⟨j, hj⟩) else 0 := by
  have hns : ρ.assign i ≠ some j := (Finset.mem_filter.mp hj).2 i
  unfold PHPRestriction.liftDesign
  by_cases hi : i ∈ ρ.unassignedPigeons
  · simp only [hi, ↓reduceDIte]
    have hsub : ρ.restrictLowDeg p d₀ (lowDegX hd1 i j) = lowDegRestrX hd1 ρ ⟨i, hi⟩ ⟨j, hj⟩ := by
      apply Subtype.ext
      show ρ.restrictPoly p (MvPolynomial.X (i, j)) = MvPolynomial.X (⟨i, hi⟩, ⟨j, hj⟩)
      unfold PHPRestriction.restrictPoly
      rw [MvPolynomial.aeval_X]
      unfold PHPRestriction.substVar
      simp [hns, hi, hj]
    rw [hsub]
  · simp only [hi, ↓reduceDIte]
    have hsub : ρ.restrictLowDeg p d₀ (lowDegX hd1 i j) = 0 := by
      apply Subtype.ext
      show ρ.restrictPoly p (MvPolynomial.X (i, j)) = 0
      unfold PHPRestriction.restrictPoly
      rw [MvPolynomial.aeval_X]
      unfold PHPRestriction.substVar
      simp [hns, hi]
    rw [hsub, hL0]

lemma liftDesign_holeDeficitLowDeg_of_not_unassigned {n p d₀ : ℕ} [NeZero p] (hd1 : 1 ≤ d₀)
    (ρ : PHPRestriction n) {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hL0 : IsDesign (ρ.restrictedSystem p) d₀ L0)
    {j : Fin n} (hj : j ∉ ρ.unassignedHoles) :
    (ρ.liftDesign L0) (holeDeficitLowDeg hd1 j) = 0 := by
  have hex : ∃ iStar : Fin (n + 1), ρ.assign iStar = some j := by
    simp only [PHPRestriction.unassignedHoles, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    push Not at hj
    exact hj
  rcases hex with ⟨iStar, hs⟩
  have hω := liftDesign_isDesign ρ hL0
  let ωlin := linearMapOfAddLowDeg (ρ.liftDesign L0) hω.map_add
  have hc1 : ωlin (constLowDeg 1) = 1 := hω.map_const 1
  change ωlin (holeColSumLowDeg hd1 j - constLowDeg 1) = 0
  rw [map_sub, hc1]
  unfold holeColSumLowDeg
  rw [map_sum]
  have hterm : ∀ i : Fin (n + 1),
      ωlin (lowDegX hd1 i j) = if i = iStar then 1 else 0 :=
    liftDesign_lowDegX_of_assign_some hd1 ρ hL0 hs
  simp_rw [hterm]
  simp

lemma liftDesign_holeDeficitLowDeg_of_unassigned {n p d₀ : ℕ} [NeZero p] (hd1 : 1 ≤ d₀)
    (ρ : PHPRestriction n) {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hadd : ∀ g h, L0 (g + h) = L0 g + L0 h)
    {j : Fin n} (hj : j ∈ ρ.unassignedHoles) :
    (ρ.liftDesign L0) (holeDeficitLowDeg hd1 j) =
      (∑ q : { i // i ∈ ρ.unassignedPigeons }, L0 (lowDegRestrX hd1 ρ q ⟨j, hj⟩)) -
        L0 (constLowDeg 1) := by
  have hL0 : L0 0 = 0 := addLowDeg_map_zero hadd
  have hadd_lift : ∀ g h : LowDegPoly (PHPVar n) p d₀,
      (ρ.liftDesign L0) (g + h) = (ρ.liftDesign L0) g + (ρ.liftDesign L0) h := by
    intro g h
    unfold PHPRestriction.liftDesign
    have hsub : ρ.restrictLowDeg p d₀ (g + h) =
        ρ.restrictLowDeg p d₀ g + ρ.restrictLowDeg p d₀ h :=
      Subtype.ext (map_add (ρ.restrictPoly p) g.1 h.1)
    rw [hsub]
    exact hadd _ _
  let ωlin := linearMapOfAddLowDeg (ρ.liftDesign L0) hadd_lift
  have hconst1 : ωlin (constLowDeg 1) = L0 (constLowDeg 1) := by
    change (ρ.liftDesign L0) (constLowDeg 1) = L0 (constLowDeg 1)
    unfold PHPRestriction.liftDesign
    have hsub : ρ.restrictLowDeg p d₀ (constLowDeg 1) = constLowDeg 1 :=
      Subtype.ext (by simp [PHPRestriction.restrictLowDeg, PHPRestriction.restrictPoly, constLowDeg])
    rw [hsub]
  change ωlin (holeColSumLowDeg hd1 j - constLowDeg 1) = _
  rw [map_sub, hconst1]
  congr 1
  unfold holeColSumLowDeg
  rw [map_sum]
  have hterm : ∀ i : Fin (n + 1),
      ωlin (lowDegX hd1 i j) =
        if hi : i ∈ ρ.unassignedPigeons then L0 (lowDegRestrX hd1 ρ ⟨i, hi⟩ ⟨j, hj⟩) else 0 :=
    liftDesign_lowDegX_of_unassignedHole hd1 ρ hL0 hj
  simp_rw [hterm]
  exact sum_dite_mem_eq_sum_subtype ρ.unassignedPigeons
    (fun q => L0 (lowDegRestrX hd1 ρ q ⟨j, hj⟩))

lemma liftDesign_weightedColLowDeg_of_unassigned {n p d₀ : ℕ} [NeZero p] (hd1 : 1 ≤ d₀)
    (ρ : PHPRestriction n) {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hadd : ∀ g h, L0 (g + h) = L0 g + L0 h)
    (w : Fin (n + 1) → ZMod p) {j : Fin n} (hj : j ∈ ρ.unassignedHoles) :
    (ρ.liftDesign L0) (weightedColLowDeg hd1 w j) =
      ∑ q : { i // i ∈ ρ.unassignedPigeons }, w q.1 * L0 (lowDegRestrX hd1 ρ q ⟨j, hj⟩) := by
  have hL0 : L0 0 = 0 := addLowDeg_map_zero hadd
  have hadd_lift : ∀ g h : LowDegPoly (PHPVar n) p d₀,
      (ρ.liftDesign L0) (g + h) = (ρ.liftDesign L0) g + (ρ.liftDesign L0) h := by
    intro g h
    unfold PHPRestriction.liftDesign
    have hsub : ρ.restrictLowDeg p d₀ (g + h) =
        ρ.restrictLowDeg p d₀ g + ρ.restrictLowDeg p d₀ h :=
      Subtype.ext (map_add (ρ.restrictPoly p) g.1 h.1)
    rw [hsub]
    exact hadd _ _
  let ωlin := linearMapOfAddLowDeg (ρ.liftDesign L0) hadd_lift
  change ωlin (∑ i : Fin (n + 1), w i • lowDegX hd1 i j) = _
  rw [map_sum]
  have hterm : ∀ i : Fin (n + 1),
      ωlin (w i • lowDegX hd1 i j) =
        if hi : i ∈ ρ.unassignedPigeons then
          w i * L0 (lowDegRestrX hd1 ρ ⟨i, hi⟩ ⟨j, hj⟩)
        else 0 := by
    intro i
    rw [map_smul, smul_eq_mul]
    change w i * (ρ.liftDesign L0) (lowDegX hd1 i j) = _
    rw [liftDesign_lowDegX_of_unassignedHole hd1 ρ hL0 hj i]
    by_cases hi : i ∈ ρ.unassignedPigeons <;> simp [hi]
  simp_rw [hterm]
  exact sum_dite_mem_eq_sum_subtype ρ.unassignedPigeons
    (fun q => w q.1 * L0 (lowDegRestrX hd1 ρ q ⟨j, hj⟩))

lemma conflictBisectOutcome_invariant {n p d₀ : ℕ} [NeZero p] (hn : 1 ≤ n) (hd1 : 1 ≤ d₀)
    (ρ : PHPRestriction n) {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hL0 : IsDesign (ρ.restrictedSystem p) d₀ L0) :
    ∀ (fuel lo hi : ℕ) (curVal : ZMod p),
      lo < hi → hi ≤ n → hi - lo ≤ 2 ^ fuel →
      curVal ≠ 0 →
      (ρ.liftDesign L0) (intervalFinSum (holeDeficitLowDeg hd1) lo hi) = curVal →
      let out := conflictBisectOutcome hn hd1 (ρ.liftDesign L0) lo hi curVal fuel
      out.1 ∈ ρ.unassignedHoles ∧
      out.2 ≠ 0 ∧
      (ρ.liftDesign L0) (holeDeficitLowDeg hd1 out.1) = out.2
  | 0, lo, hi, curVal, hlt, hhi, hpow, hcur, heval => by
      have hhi_eq : hi = lo + 1 := by simp at hpow; omega
      have hlo_lt : lo < n := by omega
      unfold conflictBisectOutcome
      simp only [hlo_lt, ↓reduceIte]
      rw [hhi_eq, intervalFinSum_singleton _ hlo_lt] at heval
      refine ⟨?_, hcur, heval⟩
      by_contra hnj
      rw [liftDesign_holeDeficitLowDeg_of_not_unassigned hd1 ρ hL0 hnj] at heval
      exact hcur heval.symm
  | fuel + 1, lo, hi, curVal, hlt, hhi, hpow, hcur, heval => by
      have hω := liftDesign_isDesign ρ hL0
      unfold conflictBisectOutcome
      by_cases hsingle : hi ≤ lo + 1
      · simp only [hsingle, ↓reduceIte]
        refine conflictBisectOutcome_invariant hn hd1 ρ hL0 fuel lo hi curVal
          hlt hhi ?_ hcur heval
        have : 1 ≤ 2 ^ fuel := Nat.one_le_two_pow
        omega
      · simp only [hsingle, ↓reduceIte]
        let mid := (lo + hi) / 2
        have h1 : lo < mid := by omega
        have h2 : mid < hi := by omega
        have hpow1 : mid - lo ≤ 2 ^ fuel := by rw [pow_succ] at hpow; omega
        have hpow2 : hi - mid ≤ 2 ^ fuel := by rw [pow_succ] at hpow; omega
        by_cases ha0 : (ρ.liftDesign L0) (intervalFinSum (holeDeficitLowDeg hd1) lo ((lo + hi) / 2)) = 0
        · simp only [ne_eq, ha0, not_true_eq_false, ↓reduceIte]
          have heval2 : (ρ.liftDesign L0) (intervalFinSum (holeDeficitLowDeg hd1) mid hi) = curVal := by
            have hsplit := intervalFinSum_split (holeDeficitLowDeg (p := p) hd1 (n := n))
              (le_of_lt h1) (le_of_lt h2)
            rw [hsplit, hω.map_add] at heval
            change (ρ.liftDesign L0) (intervalFinSum (holeDeficitLowDeg hd1) lo ((lo + hi) / 2)) +
              (ρ.liftDesign L0) (intervalFinSum (holeDeficitLowDeg hd1) mid hi) = curVal at heval
            rw [ha0, zero_add] at heval
            exact heval
          exact conflictBisectOutcome_invariant hn hd1 ρ hL0 fuel mid hi curVal
            h2 hhi hpow2 hcur heval2
        · simp only [ne_eq, ha0, not_false_eq_true, ↓reduceIte]
          exact conflictBisectOutcome_invariant hn hd1 ρ hL0 fuel lo mid _
            h1 (by omega) hpow1 ha0 rfl

lemma conflictBisectOutcome_congr {n p d₀ : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d₀)
    (ω₁ ω₂ : LowDegPoly (PHPVar n) p d₀ → ZMod p)
    (hadd₁ : ∀ a b, ω₁ (a + b) = ω₁ a + ω₁ b) (h0₁ : ω₁ 0 = 0)
    (hadd₂ : ∀ a b, ω₂ (a + b) = ω₂ a + ω₂ b) (h0₂ : ω₂ 0 = 0)
    (heq : ∀ j : Fin n, ω₁ (holeDeficitLowDeg hd1 j) = ω₂ (holeDeficitLowDeg hd1 j)) :
    ∀ (fuel lo hi : ℕ) (curVal : ZMod p),
      conflictBisectOutcome hn hd1 ω₁ lo hi curVal fuel =
        conflictBisectOutcome hn hd1 ω₂ lo hi curVal fuel := by
  have hint : ∀ lo hi : ℕ,
      ω₁ (intervalFinSum (holeDeficitLowDeg hd1) lo hi) =
        ω₂ (intervalFinSum (holeDeficitLowDeg hd1) lo hi) := by
    intro lo hi
    unfold intervalFinSum
    have hsum : ∀ s : Finset (Fin n),
        ω₁ (∑ j ∈ s, if lo ≤ j.1 ∧ j.1 < hi then holeDeficitLowDeg hd1 j else 0) =
          ω₂ (∑ j ∈ s, if lo ≤ j.1 ∧ j.1 < hi then holeDeficitLowDeg hd1 j else 0) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [h0₁, h0₂]
      | cons j s _ ih =>
        rw [Finset.sum_cons, hadd₁, hadd₂, ih]
        by_cases hc : lo ≤ j.1 ∧ j.1 < hi <;> simp [hc, heq, h0₁, h0₂]
    exact hsum Finset.univ
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
      intro lo hi curVal
      unfold conflictBisectOutcome
      by_cases hsingle : hi ≤ lo + 1
      · simp [hsingle, ih]
      · simp only [hsingle, ↓reduceIte, hint]
        split_ifs <;> exact ih _ _ _

lemma conflictTree_fail_imp {n p d₀ t : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hd2 : 2 ≤ d₀)
    (A : Fin t → Fin (n + 1) → ZMod p)
    (ρ : PHPRestriction n) {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hL0 : IsDesign (ρ.restrictedSystem p) d₀ L0)
    (hfail : ¬ IsConflictPair (ρ.liftDesign L0)
      ((conflictHoleBisectTree hn (by omega : 1 ≤ d₀) A 0 n 1 (Nat.clog 2 n)).eval
        (ρ.liftDesign L0))) :
    let hd1 : 1 ≤ d₀ := by omega
    let out := conflictBisectOutcome hn hd1 (ρ.liftDesign L0) 0 n 1 (Nat.clog 2 n)
    ∃ hj : out.1 ∈ ρ.unassignedHoles,
      out.2 = -1 ∧
      ∀ r : Fin t,
        (∑ q : { i // i ∈ ρ.unassignedPigeons },
          A r q.1 * L0 (lowDegRestrX hd1 ρ q ⟨out.1, hj⟩)) = 0 := by
  have hd1 : 1 ≤ d₀ := by omega
  have hω : IsDesign (negPHPSystem n p) d₀ (ρ.liftDesign L0) := liftDesign_isDesign ρ hL0
  have hpow : n - 0 ≤ 2 ^ (Nat.clog 2 n) := by
    simpa using Nat.le_pow_clog (by norm_num : 1 < 2) n
  have heval_full : (ρ.liftDesign L0) (intervalFinSum (holeDeficitLowDeg hd1) 0 n) = 1 := by
    rw [intervalFinSum_full]
    exact design_eval_sum_holeDeficitLowDeg hd1 hω
  have hinv := conflictBisectOutcome_invariant hn hd1 ρ hL0 (Nat.clog 2 n) 0 n 1
    (by omega) (le_refl _) hpow one_ne_zero heval_full
  let out := conflictBisectOutcome hn hd1 (ρ.liftDesign L0) 0 n 1 (Nat.clog 2 n)
  rcases hinv with ⟨hj, hout_ne, hout_eval⟩
  have htree_eq := eval_conflictHoleBisectTree_eq hn hd1 A (ρ.liftDesign L0)
    (Nat.clog 2 n) 0 n 1
  rw [htree_eq] at hfail
  have hdef_ne : (ρ.liftDesign L0) (holeDeficitLowDeg hd1 out.1) ≠ 0 := by
    rw [hout_eval]; exact hout_ne
  have h1add0 : 1 + out.2 = 0 := by
    by_contra hne0
    have hite :
        (if 1 + out.2 ≠ 0 then
          SearchTree.leaf
            (weightedColLowDeg hd1 (fun _ => 1) out.1, holeDeficitLowDeg hd1 out.1)
        else conflictProbeTree hd1 A out.1 0 t) =
        SearchTree.leaf
          (weightedColLowDeg hd1 (fun _ => 1) out.1, holeDeficitLowDeg hd1 out.1) := by
      split_ifs with h <;> [rfl; exact absurd hne0 h]
    rw [hite, SearchTree.eval] at hfail
    have hw_eq : weightedColLowDeg (p := p) hd1 (fun _ => 1) out.1 =
        constLowDeg 1 + holeDeficitLowDeg hd1 out.1 := by
      unfold weightedColLowDeg holeDeficitLowDeg holeColSumLowDeg
      simp only [one_smul]
      abel
    have hw_ne : (ρ.liftDesign L0) (weightedColLowDeg hd1 (fun _ => 1) out.1) ≠ 0 := by
      rw [hw_eq, hω.map_add, hω.map_const 1, hout_eval]
      exact hne0
    exact hfail (isConflictPair_weighted_holeDeficit hd2 (fun _ => 1) out.1 hω hw_ne hdef_ne)
  have hout2 : out.2 = -1 := by
    have : out.2 + 1 = 0 := by rw [add_comm]; exact h1add0
    exact eq_neg_of_add_eq_zero_left this
  have hite_neg :
      (if 1 + out.2 ≠ 0 then
        SearchTree.leaf
          (weightedColLowDeg hd1 (fun _ => 1) out.1, holeDeficitLowDeg hd1 out.1)
      else conflictProbeTree hd1 A out.1 0 t) =
      conflictProbeTree hd1 A out.1 0 t := by
    split_ifs with h <;> [exact absurd h1add0 h; rfl]
  rw [hite_neg] at hfail
  refine ⟨hj, hout2, ?_⟩
  intro r
  rw [← liftDesign_weightedColLowDeg_of_unassigned hd1 ρ hL0.map_add (A r) hj]
  by_contra hr_ne
  exact hfail (conflictProbeTree_succeeds_of_exists_nonzero hd2 A out.1 hω hdef_ne
    t 0 (by omega) ⟨r, Nat.zero_le _, hr_ne⟩)

private lemma mem_desRhoSet_iff {n p d : ℕ} [NeZero p] (ρ : PHPRestriction n)
    (L : LowDegPoly ρ.RestrictedVar p d → ZMod p) :
    L ∈ DesRhoSet p d ρ ↔ IsDesign (ρ.restrictedSystem p) d L := by
  unfold DesRhoSet
  simp

/-- Degree-`d₀` projections of `DesRhoSet p d ρ`. -/
noncomputable def ProjDesRhoSet {n : ℕ} (p d₀ d : ℕ) [NeZero p] (hd : d₀ ≤ d)
    (ρ : PHPRestriction n) :
    Finset (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) :=
  (DesRhoSet p d ρ).image (restrictDesignDegree hd)

lemma mem_projDesRhoSet_isDesign {n p d₀ d : ℕ} [NeZero p] {hd : d₀ ≤ d}
    {ρ : PHPRestriction n} {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hL0 : L0 ∈ ProjDesRhoSet p d₀ d hd ρ) :
    IsDesign (ρ.restrictedSystem p) d₀ L0 := by
  rcases Finset.mem_image.mp hL0 with ⟨L, hL, rfl⟩
  unfold DesRhoSet at hL
  exact restrictDesignDegree_isDesign hd (Finset.mem_filter.mp hL).2

lemma omegaRestrictedWithHoles_eq_image_projPair {n p m d₀ d : ℕ} [NeZero p] (hd : d₀ ≤ d) :
    OmegaRestrictedWithHoles n p m d₀ d hd =
      ((ResWithHoles n m).sigma (fun ρ => ProjDesRhoSet p d₀ d hd ρ)).image
        (fun s => s.1.liftDesign s.2) := by
  ext ω
  simp only [OmegaRestrictedWithHoles, OmegaWithHoles, OmegaPairWithHoles, ProjDesRhoSet,
    Finset.mem_image, Finset.mem_sigma]
  constructor
  · rintro ⟨_, ⟨⟨ρ, L⟩, ⟨hρ, hL⟩, rfl⟩, rfl⟩
    exact ⟨⟨ρ, restrictDesignDegree hd L⟩, ⟨hρ, ⟨L, hL, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨ρ, L0⟩, ⟨hρ, ⟨L, hL, hproj⟩⟩, rfl⟩
    dsimp at hρ L hL hproj ⊢
    rw [← hproj]
    exact ⟨ρ.liftDesign L, ⟨⟨ρ, L⟩, ⟨hρ, hL⟩, rfl⟩, rfl⟩

private structure IsHomogRestrDesign {n : ℕ} (p d : ℕ) (ρ : PHPRestriction n)
    (Δ : LowDegPoly ρ.RestrictedVar p d → ZMod p) : Prop where
  map_const_zero : ∀ a : ZMod p, Δ (constLowDeg a) = 0
  map_add : ∀ g h : LowDegPoly ρ.RestrictedVar p d, Δ (g + h) = Δ g + Δ h
  map_axiom_mul : ∀ f ∈ ρ.restrictedSystem p, ∀ g : LowDegPoly ρ.RestrictedVar p d,
    ∀ hfg : (f * g.1).totalDegree ≤ d, Δ ⟨f * g.1, hfg⟩ = 0

private lemma isHomogRestrDesign_zero {n : ℕ} (p d : ℕ) (ρ : PHPRestriction n) :
    IsHomogRestrDesign p d ρ 0 where
  map_const_zero _ := rfl
  map_add _ _ := (add_zero 0).symm
  map_axiom_mul _ _ _ _ := rfl

private lemma IsHomogRestrDesign.add {n p d : ℕ} {ρ : PHPRestriction n}
    {Δ₁ Δ₂ : LowDegPoly ρ.RestrictedVar p d → ZMod p}
    (h₁ : IsHomogRestrDesign p d ρ Δ₁) (h₂ : IsHomogRestrDesign p d ρ Δ₂) :
    IsHomogRestrDesign p d ρ (Δ₁ + Δ₂) where
  map_const_zero a := by show Δ₁ (constLowDeg a) + Δ₂ (constLowDeg a) = 0; rw [h₁.1, h₂.1, add_zero]
  map_add g h := by show Δ₁ (g + h) + Δ₂ (g + h) = (Δ₁ g + Δ₂ g) + (Δ₁ h + Δ₂ h); rw [h₁.2, h₂.2]; ring
  map_axiom_mul f hf g hfg := by
    show Δ₁ ⟨f * g.1, hfg⟩ + Δ₂ ⟨f * g.1, hfg⟩ = 0
    rw [h₁.3 f hf g hfg, h₂.3 f hf g hfg, add_zero]

private lemma IsHomogRestrDesign.neg {n p d : ℕ} {ρ : PHPRestriction n}
    {Δ : LowDegPoly ρ.RestrictedVar p d → ZMod p}
    (h : IsHomogRestrDesign p d ρ Δ) :
    IsHomogRestrDesign p d ρ (-Δ) where
  map_const_zero a := by show -Δ (constLowDeg a) = 0; rw [h.1, neg_zero]
  map_add g g' := by show -Δ (g + g') = -Δ g + -Δ g'; rw [h.2]; ring
  map_axiom_mul f hf g hfg := by show -Δ ⟨f * g.1, hfg⟩ = 0; rw [h.3 f hf g hfg, neg_zero]

private lemma IsHomogRestrDesign.smul {n p d : ℕ} {ρ : PHPRestriction n}
    {Δ : LowDegPoly ρ.RestrictedVar p d → ZMod p}
    (h : IsHomogRestrDesign p d ρ Δ) (c : ZMod p) :
    IsHomogRestrDesign p d ρ (c • Δ) where
  map_const_zero a := by show c * Δ (constLowDeg a) = 0; rw [h.1, mul_zero]
  map_add g g' := by show c * Δ (g + g') = c * Δ g + c * Δ g'; rw [h.2]; ring
  map_axiom_mul f hf g hfg := by show c * Δ ⟨f * g.1, hfg⟩ = 0; rw [h.3 f hf g hfg, mul_zero]

private lemma isHomogRestrDesign_finsetSum {n p d : ℕ} {ρ : PHPRestriction n}
    {ι : Type} (s : Finset ι) (f : ι → LowDegPoly ρ.RestrictedVar p d → ZMod p)
    (hf : ∀ i ∈ s, IsHomogRestrDesign p d ρ (f i)) :
    IsHomogRestrDesign p d ρ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isHomogRestrDesign_zero p d ρ
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih (fun x hx => hf x (Finset.mem_cons_of_mem hx)))

private lemma isHomogRestrDesign_sub_of_isDesign {n p d : ℕ} {ρ : PHPRestriction n}
    {L₁ L₂ : LowDegPoly ρ.RestrictedVar p d → ZMod p}
    (h₁ : IsDesign (ρ.restrictedSystem p) d L₁)
    (h₂ : IsDesign (ρ.restrictedSystem p) d L₂) :
    IsHomogRestrDesign p d ρ (L₁ - L₂) where
  map_const_zero a := by
    show L₁ (constLowDeg a) - L₂ (constLowDeg a) = 0
    rw [h₁.map_const, h₂.map_const, sub_self]
  map_add g h := by
    show L₁ (g + h) - L₂ (g + h) = (L₁ g - L₂ g) + (L₁ h - L₂ h)
    rw [h₁.map_add, h₂.map_add]; ring
  map_axiom_mul f hf g hfg := by
    show L₁ ⟨f * g.1, hfg⟩ - L₂ ⟨f * g.1, hfg⟩ = 0
    rw [h₁.map_axiom_mul f hf g hfg, h₂.map_axiom_mul f hf g hfg, sub_self]

private lemma projDesRhoSet_add_mem_of_homog {n p d₀ d : ℕ} [NeZero p] {hd : d₀ ≤ d}
    {ρ : PHPRestriction n} {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hL0 : L0 ∈ ProjDesRhoSet p d₀ d hd ρ)
    {Δ : LowDegPoly ρ.RestrictedVar p d → ZMod p}
    (hΔ : IsHomogRestrDesign p d ρ Δ) :
    L0 + restrictDesignDegree hd Δ ∈ ProjDesRhoSet p d₀ d hd ρ := by
  rcases Finset.mem_image.mp hL0 with ⟨L, hL, rfl⟩
  unfold DesRhoSet at hL
  have hDesL : IsDesign (ρ.restrictedSystem p) d L := (Finset.mem_filter.mp hL).2
  have hDes' : IsDesign (ρ.restrictedSystem p) d (L + Δ) :=
    { map_const := fun a => by
        show L (constLowDeg a) + Δ (constLowDeg a) = a
        rw [hDesL.map_const, hΔ.1, add_zero]
      map_add := fun g h => by
        show L (g + h) + Δ (g + h) = (L g + Δ g) + (L h + Δ h)
        rw [hDesL.map_add, hΔ.2]; ring
      map_axiom_mul := fun f hf g hfg => by
        show L ⟨f * g.1, hfg⟩ + Δ ⟨f * g.1, hfg⟩ = 0
        rw [hDesL.map_axiom_mul f hf g hfg, hΔ.3 f hf g hfg, add_zero] }
  refine Finset.mem_image.mpr ⟨L + Δ, (mem_desRhoSet_iff ρ (L + Δ)).mpr hDes', rfl⟩

private lemma per_rho_proj_conflict_fail_mul_le {n p m d₀ d t : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hd2 : 2 ≤ d₀) (hd : d₀ ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n)
    {ρ : PHPRestriction n} (hρ : ρ ∈ ResWithHoles n m)
    (A : Fin t → Fin (n + 1) → ZMod p) :
    let hd1 : 1 ≤ d₀ := by omega
    let T₀ := conflictHoleBisectTree hn hd1 A 0 n 1 (Nat.clog 2 n)
    (((ProjDesRhoSet p d₀ d hd ρ).filter (fun L0 =>
        ¬ IsConflictPair (ρ.liftDesign L0) (T₀.eval (ρ.liftDesign L0)))).card) * p ^ m ≤
    Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)) *
      (ProjDesRhoSet p d₀ d hd ρ).card := by
  have hd1 : 1 ≤ d₀ := by omega
  have hd_pos : 1 ≤ d := by omega
  have hm_eq : ρ.nRho = m := (Finset.mem_filter.mp hρ).2
  have hP_card : ρ.unassignedPigeons.card = m + 1 :=
    card_unassignedPigeons_of_nRho ρ hm_eq hmn
  let _ : Finite ρ.RestrictedVar := PHPRestriction.restrictedVar_finite ρ
  let _ : Fintype (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) := Fintype.ofFinite _
  let T₀ := conflictHoleBisectTree hn hd1 A 0 n 1 (Nat.clog 2 n)
  let D_set := ProjDesRhoSet p d₀ d hd ρ
  let outOf (L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) : Fin n × ZMod p :=
    conflictBisectOutcome hn hd1 (ρ.liftDesign L0) 0 n 1 (Nat.clog 2 n)
  let H_p := { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons } → ZMod p
  let V₀ := zeroSumSubmodule (ZMod p) ρ.unassignedPigeons
  let W_grp : AddSubgroup H_p := V₀.toAddSubgroup
  have hcardW : Fintype.card W_grp = p ^ m := by
    have heqW : W_grp ≃ V₀ :=
      { toFun := fun w => ⟨w.1, w.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqW,
      card_zeroSumSubmodule (ZMod p) ρ.unassignedPigeons hP_card, ZMod.card]
  let Pzero : H_p → Prop := fun x =>
    ∀ r : Fin t, (∑ q : { i // i ∈ ρ.unassignedPigeons }, A r q.1 * x q) = 0
  have hcard_ker :
      (Finset.univ.filter (fun w : W_grp => Pzero w.1)).card =
        Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun (w : W_grp) hw =>
        (⟨⟨w.1, w.2⟩, by
          have hP : Pzero w.1 := (Finset.mem_filter.mp hw).2
          rw [LinearMap.mem_ker]; funext r; exact hP r⟩ :
          LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (congrArg (fun z => z.1.1) h))
      (fun z _ =>
        ⟨⟨z.1.1, z.1.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => congrFun z.2 r⟩,
          Subtype.ext (Subtype.ext rfl)⟩)
  let F_hole (j₀ : { j // j ∈ ρ.unassignedHoles }) :
      Finset (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) :=
    D_set.filter (fun L0 => (outOf L0).1 = j₀.1 ∧ (outOf L0).2 = -1)
  let E_hole (j₀ : { j // j ∈ ρ.unassignedHoles }) :
      Finset (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) :=
    (F_hole j₀).filter (fun L0 => Pzero (fun q => L0 (lowDegRestrX hd1 ρ q j₀)))
  have hfail_sub :
      D_set.filter (fun L0 => ¬ IsConflictPair (ρ.liftDesign L0) (T₀.eval (ρ.liftDesign L0))) ⊆
      (Finset.univ : Finset { j // j ∈ ρ.unassignedHoles }).biUnion E_hole := by
    intro L0 hL0
    rcases Finset.mem_filter.mp hL0 with ⟨hmemD, hfail⟩
    rcases conflictTree_fail_imp hn hd2 A ρ (mem_projDesRhoSet_isDesign hmemD) hfail with
      ⟨hj, hout2, hprobes⟩
    refine Finset.mem_biUnion.mpr ⟨⟨(outOf L0).1, hj⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmemD, rfl, hout2⟩, hprobes⟩
  have hdisj_F :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset { j // j ∈ ρ.unassignedHoles })) F_hole := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro L0 h1 h2
    exact hne (Subtype.ext (((Finset.mem_filter.mp h1).2.1).symm.trans
      (Finset.mem_filter.mp h2).2.1))
  have hsum_F_le :
      (∑ j₀ : { j // j ∈ ρ.unassignedHoles }, (F_hole j₀).card) ≤ D_set.card := by
    rw [← Finset.card_biUnion hdisj_F]
    refine Finset.card_le_card (fun L0 hL0 => ?_)
    rcases Finset.mem_biUnion.mp hL0 with ⟨j₀, _, hF⟩
    exact (Finset.mem_filter.mp hF).1
  let K₀ : AddSubgroup (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) :=
    { carrier := { D0 |
        (∃ Δ : LowDegPoly ρ.RestrictedVar p d → ZMod p,
          IsHomogRestrDesign p d ρ Δ ∧ restrictDesignDegree hd Δ = D0) ∧
        ∀ j : Fin n, (ρ.liftDesign D0) (holeDeficitLowDeg hd1 j) = 0 }
      zero_mem' := ⟨⟨0, isHomogRestrDesign_zero p d ρ, rfl⟩, fun _ => rfl⟩
      add_mem' := fun {a b} ⟨⟨Δa, ha, ha_eq⟩, hda⟩ ⟨⟨Δb, hb, hb_eq⟩, hdb⟩ =>
        ⟨⟨Δa + Δb, ha.add hb, by rw [← ha_eq, ← hb_eq]; rfl⟩, fun j => by
          show (ρ.liftDesign a) (holeDeficitLowDeg hd1 j) +
            (ρ.liftDesign b) (holeDeficitLowDeg hd1 j) = 0
          rw [hda j, hdb j, add_zero]⟩
      neg_mem' := fun {a} ⟨⟨Δa, ha, ha_eq⟩, hda⟩ =>
        ⟨⟨-Δa, ha.neg, by rw [← ha_eq]; rfl⟩, fun j => by
          show -(ρ.liftDesign a) (holeDeficitLowDeg hd1 j) = 0
          rw [hda j, neg_zero]⟩ }
  have hper_hole : ∀ j₀ : { j // j ∈ ρ.unassignedHoles },
      (E_hole j₀).card * p ^ m =
        Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)) *
          (F_hole j₀).card := by
    intro j₀
    let π : (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) →+ H_p :=
      { toFun := fun L0 q => L0 (lowDegRestrX hd1 ρ q j₀)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hclosed : ∀ L0 ∈ F_hole j₀, ∀ k : K₀, L0 + k.1 ∈ F_hole j₀ := by
      intro L0 hL0F k
      rcases Finset.mem_filter.mp hL0F with ⟨hL0D, hDj, hDs⟩
      rcases k.2 with ⟨⟨Δ, hΔ, hΔ_eq⟩, hk_def⟩
      have hmemD' : L0 + k.1 ∈ D_set := by
        rw [← hΔ_eq]
        exact projDesRhoSet_add_mem_of_homog hL0D hΔ
      refine Finset.mem_filter.mpr ⟨hmemD', ?_⟩
      have hDes_L0 := mem_projDesRhoSet_isDesign hL0D
      have hDes_L0' := mem_projDesRhoSet_isDesign hmemD'
      have hω1 := liftDesign_isDesign ρ hDes_L0'
      have hω2 := liftDesign_isDesign ρ hDes_L0
      have hout_eq : outOf (L0 + k.1) = outOf L0 :=
        conflictBisectOutcome_congr hn hd1 (ρ.liftDesign (L0 + k.1)) (ρ.liftDesign L0)
          hω1.map_add (addLowDeg_map_zero hω1.map_add)
          hω2.map_add (addLowDeg_map_zero hω2.map_add)
          (fun j => by
            show (ρ.liftDesign L0) (holeDeficitLowDeg hd1 j) +
              (ρ.liftDesign k.1) (holeDeficitLowDeg hd1 j) =
              (ρ.liftDesign L0) (holeDeficitLowDeg hd1 j)
            rw [hk_def j, add_zero])
          (Nat.clog 2 n) 0 n 1
      rw [hout_eq]
      exact ⟨hDj, hDs⟩
    have hFW : ∀ L0 ∈ F_hole j₀, π L0 ∈ W_grp := by
      intro L0 hL0F
      rcases Finset.mem_filter.mp hL0F with ⟨hL0D, hDj, hDs⟩
      have hDes_L0 := mem_projDesRhoSet_isDesign hL0D
      have hω := liftDesign_isDesign ρ hDes_L0
      have hinv := conflictBisectOutcome_invariant hn hd1 ρ hDes_L0 (Nat.clog 2 n) 0 n 1
        (by omega) (le_refl _) (by simpa using Nat.le_pow_clog (by norm_num : 1 < 2) n)
        one_ne_zero (by rw [intervalFinSum_full]; exact design_eval_sum_holeDeficitLowDeg hd1 hω)
      have hev : (ρ.liftDesign L0) (holeDeficitLowDeg hd1 j₀.1) = -1 := by
        rw [← hDj, hinv.2.2, hDs]
      rw [liftDesign_holeDeficitLowDeg_of_unassigned hd1 ρ hDes_L0.map_add j₀.2,
        hDes_L0.map_const 1] at hev
      exact sub_eq_iff_eq_add.mp hev |>.trans (neg_add_cancel 1)
    have hKW : ∀ k : K₀, π k.1 ∈ W_grp := by
      intro k
      rcases k.2 with ⟨⟨Δ, hΔ, hΔ_eq⟩, hk_def⟩
      have hadd_k : ∀ g h, k.1 (g + h) = k.1 g + k.1 h := by
        intro g h
        rw [← hΔ_eq]
        exact hΔ.map_add ⟨g.1, g.2.trans hd⟩ ⟨h.1, h.2.trans hd⟩
      have hc1 : k.1 (constLowDeg 1) = 0 := by
        rw [← hΔ_eq]; exact hΔ.map_const_zero 1
      have hk0 := hk_def j₀.1
      rw [liftDesign_holeDeficitLowDeg_of_unassigned hd1 ρ hadd_k j₀.2, hc1, sub_zero] at hk0
      exact hk0
    have hsurj : Function.Surjective (fun k : K₀ => (⟨π k.1, hKW k⟩ : W_grp)) := by
      intro w
      have hH_card : Fintype.card { j : Fin n // j ∈ ρ.unassignedHoles } = m := by
        rw [Fintype.card_coe]; exact hm_eq
      have hm2 : 2 ≤ m := by omega
      have hex_j1 : ∃ j₁ : { j // j ∈ ρ.unassignedHoles }, j₀ ≠ j₁ := by
        have hcard_er :
            ((Finset.univ : Finset { j // j ∈ ρ.unassignedHoles }).erase j₀).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, hH_card]
        rcases Finset.card_pos.mp
            (by omega : 0 < ((Finset.univ : Finset { j // j ∈ ρ.unassignedHoles }).erase j₀).card)
          with ⟨j₁, hj₁⟩
        exact ⟨j₁, (Finset.mem_erase.mp hj₁).1.symm⟩
      rcases hex_j1 with ⟨j₁, hj01⟩
      have hneP : ρ.unassignedPigeons.Nonempty :=
        Finset.card_pos.mp (by rw [hP_card]; omega)
      rcases hneP with ⟨i₀, hi₀⟩
      let q₀ : { i // i ∈ ρ.unassignedPigeons } := ⟨i₀, hi₀⟩
      have hD_ex : ∀ q : { i // i ∈ ρ.unassignedPigeons },
          ∃ L : LowDegPoly ρ.RestrictedVar p d → ZMod p,
            IsDesign (ρ.restrictedSystem p) d L ∧
            ∀ (q' : { i // i ∈ ρ.unassignedPigeons })
              (j' : { j // j ∈ ρ.unassignedHoles })
              (hdeg : (MvPolynomial.X (R := ZMod p) (q', j')).totalDegree ≤ d),
              L ⟨MvPolynomial.X (q', j'), hdeg⟩ =
                if j' = j₀ then (if q' = q then 1 else 0)
                else if j' = j₁ then (if q' = q then 0 else 1)
                else 0 := by
        intro q
        rcases exists_basis_octet_design { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons }
            { j : Fin n // j ∈ ρ.unassignedHoles } p d hd_pos
            (by rw [hH_card]; exact hdm) q j₀ j₁ hj01 with ⟨L, hDes, hX⟩
        exact ⟨L, hDes, fun q' j' hdeg => by rw [hX q' j' hdeg]; split_ifs <;> rfl⟩
      choose L_of hDes_of hX_of using hD_ex
      let Δ : LowDegPoly ρ.RestrictedVar p d → ZMod p :=
        ∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q • (L_of q - L_of q₀)
      have hΔ_homog : IsHomogRestrDesign p d ρ Δ :=
        isHomogRestrDesign_finsetSum Finset.univ _ (fun q _ =>
          (isHomogRestrDesign_sub_of_isDesign (hDes_of q) (hDes_of q₀)).smul (w.1 q))
      let D0 := restrictDesignDegree hd Δ
      have hD0_def : ∀ j : Fin n, (ρ.liftDesign D0) (holeDeficitLowDeg hd1 j) = 0 := by
        intro j
        by_cases hj : j ∈ ρ.unassignedHoles
        · have hadd_D0 : ∀ g h, D0 (g + h) = D0 g + D0 h :=
            fun g h => hΔ_homog.map_add ⟨g.1, g.2.trans hd⟩ ⟨h.1, h.2.trans hd⟩
          have hc1_D0 : D0 (constLowDeg 1) = 0 := hΔ_homog.map_const_zero 1
          rw [liftDesign_holeDeficitLowDeg_of_unassigned hd1 ρ hadd_D0 hj, hc1_D0, sub_zero]
          have hdegX : ∀ q' : { i // i ∈ ρ.unassignedPigeons },
              (MvPolynomial.X (R := ZMod p) (q', (⟨j, hj⟩ : { j // j ∈ ρ.unassignedHoles }))).totalDegree ≤ d :=
            fun q' => (totalDegree_X_le_one_ring _).trans hd_pos
          have hcol0 : ∀ q : { i // i ∈ ρ.unassignedPigeons },
              (∑ q' : { i // i ∈ ρ.unassignedPigeons },
                (L_of q ⟨MvPolynomial.X (q', ⟨j, hj⟩), hdegX q'⟩ -
                  L_of q₀ ⟨MvPolynomial.X (q', ⟨j, hj⟩), hdegX q'⟩)) = 0 := by
            intro q
            simp_rw [hX_of q _ _ (hdegX _), hX_of q₀ _ _ (hdegX _)]
            rw [Finset.sum_sub_distrib, sub_eq_zero]
            by_cases h0 : (⟨j, hj⟩ : { j // j ∈ ρ.unassignedHoles }) = j₀
            · simp [h0]
            · by_cases h1 : (⟨j, hj⟩ : { j // j ∈ ρ.unassignedHoles }) = j₁
              · simp only [h1, hj01.symm, ↓reduceIte]
                have hsum_er : ∀ x : { i // i ∈ ρ.unassignedPigeons },
                    (∑ q' : { i // i ∈ ρ.unassignedPigeons },
                      (if q' = x then (0 : ZMod p) else 1)) =
                    (((Finset.univ : Finset { i // i ∈ ρ.unassignedPigeons }).erase x).card :
                      ZMod p) := by
                  intro x
                  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ x)]
                  have her : ∀ q' ∈ (Finset.univ : Finset _).erase x,
                      (if q' = x then (0 : ZMod p) else 1) = 1 :=
                    fun q' hq' => by simp [(Finset.mem_erase.mp hq').1]
                  rw [Finset.sum_congr rfl her]
                  simp
                rw [hsum_er q, hsum_er q₀,
                  Finset.card_erase_of_mem (Finset.mem_univ q),
                  Finset.card_erase_of_mem (Finset.mem_univ q₀)]
              · simp [h0, h1]
          have hswap :
              (∑ q' : { i // i ∈ ρ.unassignedPigeons }, D0 (lowDegRestrX hd1 ρ q' ⟨j, hj⟩)) =
              ∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q *
                (∑ q' : { i // i ∈ ρ.unassignedPigeons },
                  (L_of q ⟨MvPolynomial.X (q', ⟨j, hj⟩), hdegX q'⟩ -
                    L_of q₀ ⟨MvPolynomial.X (q', ⟨j, hj⟩), hdegX q'⟩)) := by
            have hd_el : ∀ q' : { i // i ∈ ρ.unassignedPigeons },
                (⟨(lowDegRestrX hd1 ρ q' ⟨j, hj⟩).1,
                  (lowDegRestrX hd1 ρ q' ⟨j, hj⟩).2.trans hd⟩ :
                  LowDegPoly ρ.RestrictedVar p d) =
                ⟨MvPolynomial.X (q', ⟨j, hj⟩), hdegX q'⟩ := fun _ => rfl
            simp only [D0, restrictDesignDegree, hd_el, Δ, Finset.sum_apply, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun q _ => (Finset.mul_sum _ _ _).symm)
          rw [hswap]
          exact Finset.sum_eq_zero (fun q _ => by rw [hcol0 q, mul_zero])
        · have hsub_zero : ∀ q : { i // i ∈ ρ.unassignedPigeons },
              (ρ.liftDesign (restrictDesignDegree hd (L_of q))) (holeDeficitLowDeg hd1 j) -
                (ρ.liftDesign (restrictDesignDegree hd (L_of q₀))) (holeDeficitLowDeg hd1 j) = 0 := by
            intro q
            rw [liftDesign_holeDeficitLowDeg_of_not_unassigned hd1 ρ
              (restrictDesignDegree_isDesign hd (hDes_of q)) hj,
              liftDesign_holeDeficitLowDeg_of_not_unassigned hd1 ρ
                (restrictDesignDegree_isDesign hd (hDes_of q₀)) hj, sub_self]
          have hlin_sum :
              (ρ.liftDesign D0) (holeDeficitLowDeg hd1 j) =
              ∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q *
                ((ρ.liftDesign (restrictDesignDegree hd (L_of q))) (holeDeficitLowDeg hd1 j) -
                  (ρ.liftDesign (restrictDesignDegree hd (L_of q₀))) (holeDeficitLowDeg hd1 j)) := by
            unfold PHPRestriction.liftDesign
            simp only [D0, restrictDesignDegree, Δ, Finset.sum_apply, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul]
          rw [hlin_sum]
          exact Finset.sum_eq_zero (fun q _ => by rw [hsub_zero q, mul_zero])
      refine ⟨⟨D0, ⟨Δ, hΔ_homog, rfl⟩, hD0_def⟩, Subtype.ext ?_⟩
      funext q'
      have hdeg0 : (MvPolynomial.X (R := ZMod p) (q', j₀)).totalDegree ≤ d :=
        (totalDegree_X_le_one_ring _).trans hd_pos
      have hlhs : π D0 q' = ∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q *
          (L_of q ⟨MvPolynomial.X (q', j₀), hdeg0⟩ -
            L_of q₀ ⟨MvPolynomial.X (q', j₀), hdeg0⟩) := by
        change ((∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q • (L_of q - L_of q₀))
          ⟨MvPolynomial.X (q', j₀), hdeg0⟩) = _
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      change π D0 q' = w.1 q'
      rw [hlhs]
      simp only [hX_of _ q' j₀ hdeg0, ↓reduceIte, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hw0 : (∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q) = 0 := w.2
      rw [hw0, zero_mul, sub_zero]
      simp
    have hpush := card_filter_closed_opaque (F_hole j₀) K₀ W_grp hclosed π hFW hKW hsurj Pzero
    have hE_eq : ((F_hole j₀).filter (fun x => Pzero (π x))).card = (E_hole j₀).card := by
      congr 1
    rw [hE_eq, hcardW, hcard_ker] at hpush
    exact hpush
  calc ((D_set.filter (fun L0 =>
          ¬ IsConflictPair (ρ.liftDesign L0) (T₀.eval (ρ.liftDesign L0)))).card) * p ^ m
    _ ≤ ((Finset.univ : Finset { j // j ∈ ρ.unassignedHoles }).biUnion E_hole).card * p ^ m :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hfail_sub)
    _ ≤ (∑ j₀ : { j // j ∈ ρ.unassignedHoles }, (E_hole j₀).card) * p ^ m :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ j₀ : { j // j ∈ ρ.unassignedHoles }, ((E_hole j₀).card * p ^ m) :=
          Finset.sum_mul _ _ _
    _ = ∑ j₀ : { j // j ∈ ρ.unassignedHoles },
          (Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)) *
            (F_hole j₀).card) :=
          Finset.sum_congr rfl (fun j₀ _ => hper_hole j₀)
    _ = Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)) *
          (∑ j₀ : { j // j ∈ ρ.unassignedHoles }, (F_hole j₀).card) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)) *
          D_set.card :=
          Nat.mul_le_mul_left _ hsum_F_le

/-! ### Part 4: `ρ`-Uniformity, Column-Identifiability, and Transfer to `OmegaRestrictedWithHoles` -/

private noncomputable def renameLowDeg {V₁ V₂ : Type} (e : V₁ ≃ V₂) {p d : ℕ}
    (g : LowDegPoly V₁ p d) : LowDegPoly V₂ p d :=
  ⟨MvPolynomial.rename e g.1, (MvPolynomial.totalDegree_rename_le e g.1).trans g.2⟩

private lemma renameLowDeg_apply_symm {V₁ V₂ : Type} (e : V₁ ≃ V₂) {p d : ℕ}
    (g : LowDegPoly V₂ p d) :
    renameLowDeg e (renameLowDeg e.symm g) = g := by
  apply Subtype.ext
  show MvPolynomial.rename e (MvPolynomial.rename e.symm g.1) = g.1
  rw [MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id, AlgHom.id_apply]

private lemma pullback_isDesign_rename {P₁ H₁ P₂ H₂ : Type} [Fintype H₁] [Fintype H₂]
    (eP : P₁ ≃ P₂) (eH : H₁ ≃ H₂) {p d : ℕ}
    {L₂ : LowDegPoly (P₂ × H₂) p d → ZMod p}
    (hL₂ : IsDesign (negPHPSystemOn P₂ H₂ p) d L₂) :
    IsDesign (negPHPSystemOn P₁ H₁ p) d
      (fun g => L₂ (renameLowDeg (Equiv.prodCongr eP eH) g)) := by
  let eV := Equiv.prodCongr eP eH
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have hsub : renameLowDeg eV (constLowDeg (V := P₁ × H₁) (p := p) (d := d) a) = constLowDeg a :=
      Subtype.ext (MvPolynomial.rename_C eV a)
    change L₂ (renameLowDeg eV (constLowDeg a)) = a
    rw [hsub]
    exact hL₂.map_const a
  · intro g h
    have hsub : renameLowDeg eV (g + h) = renameLowDeg eV g + renameLowDeg eV h :=
      Subtype.ext (map_add (MvPolynomial.rename eV) g.1 h.1)
    change L₂ (renameLowDeg eV (g + h)) = _
    rw [hsub]
    exact hL₂.map_add _ _
  · intro f hf g hfg
    let f' := MvPolynomial.rename eV f
    let g' := renameLowDeg eV g
    have hmul : MvPolynomial.rename eV (f * g.1) = f' * g'.1 :=
      map_mul (MvPolynomial.rename eV) f g.1
    have hdeg' : (f' * g'.1).totalDegree ≤ d := by
      rw [← hmul]
      exact (MvPolynomial.totalDegree_rename_le eV (f * g.1)).trans hfg
    have hsub : renameLowDeg eV ⟨f * g.1, hfg⟩ = ⟨f' * g'.1, hdeg'⟩ :=
      Subtype.ext hmul
    have hmem' : f' ∈ negPHPSystemOn P₂ H₂ p := by
      dsimp [f']
      rcases hf with (((⟨i₁, i₂, j, hne, rfl⟩ | ⟨i, j₁, j₂, hne, rfl⟩) | ⟨i, rfl⟩) | ⟨v, rfl⟩)
      · rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
        exact Or.inl (Or.inl (Or.inl ⟨eP i₁, eP i₂, eH j, eP.injective.ne hne, rfl⟩))
      · rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
        exact Or.inl (Or.inl (Or.inr ⟨eP i, eH j₁, eH j₂, eH.injective.ne hne, rfl⟩))
      · rw [map_sub, map_one, map_sum]
        have hsum_eq :
            (∑ j : H₁, MvPolynomial.rename eV (MvPolynomial.X (R := ZMod p) (i, j))) =
              ∑ j' : H₂, MvPolynomial.X (R := ZMod p) (eP i, j') := by
          have h1 : ∀ j : H₁, MvPolynomial.rename eV (MvPolynomial.X (R := ZMod p) (i, j)) =
              MvPolynomial.X (eP i, eH j) := fun j => MvPolynomial.rename_X _ _
          simp_rw [h1]
          exact Equiv.sum_comp eH (fun j' => MvPolynomial.X (R := ZMod p) (eP i, j'))
        rw [hsum_eq]
        exact Or.inl (Or.inr ⟨eP i, rfl⟩)
      · rw [map_sub, map_pow, MvPolynomial.rename_X]
        exact Or.inr ⟨eV v, rfl⟩
    change L₂ (renameLowDeg eV ⟨f * g.1, hfg⟩) = 0
    rw [hsub]
    exact hL₂.map_axiom_mul f' hmem' g' hdeg'

private lemma card_projDesRhoSet_le_of_resWithHoles {n p m d₀ d : ℕ} [NeZero p]
    (hd : d₀ ≤ d) (hmn : m ≤ n)
    {ρ₁ ρ₂ : PHPRestriction n}
    (hρ₁ : ρ₁ ∈ ResWithHoles n m) (hρ₂ : ρ₂ ∈ ResWithHoles n m) :
    (ProjDesRhoSet p d₀ d hd ρ₂).card ≤ (ProjDesRhoSet p d₀ d hd ρ₁).card := by
  have hm₁ : ρ₁.nRho = m := (Finset.mem_filter.mp hρ₁).2
  have hm₂ : ρ₂.nRho = m := (Finset.mem_filter.mp hρ₂).2
  have hP_eq : Fintype.card { i // i ∈ ρ₁.unassignedPigeons } =
      Fintype.card { i // i ∈ ρ₂.unassignedPigeons } := by
    rw [Fintype.card_coe, Fintype.card_coe,
      card_unassignedPigeons_of_nRho ρ₁ hm₁ hmn,
      card_unassignedPigeons_of_nRho ρ₂ hm₂ hmn]
  have hH_eq : Fintype.card { j // j ∈ ρ₁.unassignedHoles } =
      Fintype.card { j // j ∈ ρ₂.unassignedHoles } := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hm₁.trans hm₂.symm
  let eP := Fintype.equivOfCardEq hP_eq
  let eH := Fintype.equivOfCardEq hH_eq
  let eV : ρ₁.RestrictedVar ≃ ρ₂.RestrictedVar := Equiv.prodCongr eP eH
  refine Finset.card_le_card_of_injOn
    (fun (L0₂ : LowDegPoly ρ₂.RestrictedVar p d₀ → ZMod p)
      (g : LowDegPoly ρ₁.RestrictedVar p d₀) => L0₂ (renameLowDeg eV g))
    (fun L0₂ hL0₂ => ?_) (fun L0a _ L0b _ heq => ?_)
  · rcases Finset.mem_image.mp hL0₂ with ⟨L₂, hL₂, rfl⟩
    have hDes₂ : IsDesign (ρ₂.restrictedSystem p) d L₂ := (mem_desRhoSet_iff ρ₂ L₂).mp hL₂
    let L₁ : LowDegPoly ρ₁.RestrictedVar p d → ZMod p :=
      fun g => L₂ (renameLowDeg eV g)
    have hDes₁ : IsDesign (ρ₁.restrictedSystem p) d L₁ :=
      pullback_isDesign_rename eP eH hDes₂
    exact Finset.mem_image.mpr ⟨L₁, (mem_desRhoSet_iff ρ₁ L₁).mpr hDes₁, rfl⟩
  · funext g₂
    have h := congrFun heq (renameLowDeg eV.symm g₂)
    dsimp at h
    rw [renameLowDeg_apply_symm eV g₂] at h
    exact h

lemma card_projDesRhoSet_eq {n p m d₀ d : ℕ} [NeZero p]
    (hd : d₀ ≤ d) (hmn : m ≤ n)
    {ρ₁ ρ₂ : PHPRestriction n}
    (hρ₁ : ρ₁ ∈ ResWithHoles n m) (hρ₂ : ρ₂ ∈ ResWithHoles n m) :
    (ProjDesRhoSet p d₀ d hd ρ₁).card = (ProjDesRhoSet p d₀ d hd ρ₂).card :=
  le_antisymm
    (card_projDesRhoSet_le_of_resWithHoles hd hmn hρ₂ hρ₁)
    (card_projDesRhoSet_le_of_resWithHoles hd hmn hρ₁ hρ₂)

private lemma eight_mul_m_succ_le_five_mul_pow {m p : ℕ} (hm : 4 ≤ m) (hp : 2 ≤ p) :
    8 * m * (m + 1) ≤ 5 * p ^ (m + 1) := by
  have hbase2 : ∀ k : ℕ, 8 * (k + 4) * (k + 5) ≤ 5 * 2 ^ (k + 5) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      calc 8 * (k + 1 + 4) * (k + 1 + 5)
        _ = 8 * (k + 5) * (k + 6) := by ring
        _ ≤ 8 * (k + 5) * (2 * (k + 4)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (8 * (k + 4) * (k + 5)) := by ring
        _ ≤ 2 * (5 * 2 ^ (k + 5)) := Nat.mul_le_mul_left 2 ih
        _ = 5 * 2 ^ (k + 1 + 5) := by rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; ring
  have hm2 : 8 * m * (m + 1) ≤ 5 * 2 ^ (m + 1) := by
    have h := hbase2 (m - 4)
    have h1 : m - 4 + 4 = m := by omega
    have h2 : m - 4 + 5 = m + 1 := by omega
    rw [h1, h2] at h
    exact h
  exact hm2.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hp (m + 1)))

/-- Predicate that column `j ∈ R^ρ` of `L0` on `D^ρ` is a standard basis vector $e_{q^*}$. -/
def IsStdBasisRestrCol {n p d₀ : ℕ} (hd1 : 1 ≤ d₀) (ρ : PHPRestriction n)
    (L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p)
    (j : { j // j ∈ ρ.unassignedHoles }) : Prop :=
  ∃ qStar : { i // i ∈ ρ.unassignedPigeons },
    ∀ q : { i // i ∈ ρ.unassignedPigeons },
      L0 (lowDegRestrX hd1 ρ q j) = if q = qStar then 1 else 0

/-- Column-identifiable subset of `ProjDesRhoSet p d₀ d hd ρ`: no unassigned hole column on `D^ρ`
is a standard basis vector. -/
noncomputable def GoodProjDesRhoSet {n : ℕ} (p d₀ d : ℕ) [NeZero p]
    (hd1 : 1 ≤ d₀) (hd : d₀ ≤ d) (ρ : PHPRestriction n) :
    Finset (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) :=
  (ProjDesRhoSet p d₀ d hd ρ).filter (fun L0 =>
    ∀ j : { j // j ∈ ρ.unassignedHoles }, ¬ IsStdBasisRestrCol hd1 ρ L0 j)

private lemma three_mul_projDesRhoSet_le_eight_mul_good {n p m d₀ d : ℕ} [Fact p.Prime]
    (hd2 : 2 ≤ d₀) (hd : d₀ ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n)
    {ρ : PHPRestriction n} (hρ : ρ ∈ ResWithHoles n m) :
    3 * (ProjDesRhoSet p d₀ d hd ρ).card ≤
      8 * (GoodProjDesRhoSet p d₀ d (by omega : 1 ≤ d₀) hd ρ).card := by
  have hd1 : 1 ≤ d₀ := by omega
  have hd_pos : 1 ≤ d := by omega
  have hm4 : 4 ≤ m := by omega
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm_eq : ρ.nRho = m := (Finset.mem_filter.mp hρ).2
  have hP_card : ρ.unassignedPigeons.card = m + 1 :=
    card_unassignedPigeons_of_nRho ρ hm_eq hmn
  have hH_card : Fintype.card { j : Fin n // j ∈ ρ.unassignedHoles } = m := by
    rw [Fintype.card_coe]; exact hm_eq
  let _ : Finite ρ.RestrictedVar := PHPRestriction.restrictedVar_finite ρ
  let _ : Fintype (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) := Fintype.ofFinite _
  let D_set := ProjDesRhoSet p d₀ d hd ρ
  let H_p := { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons } → ZMod p
  let W_top : AddSubgroup H_p := ⊤
  have hcardW : Fintype.card W_top = p ^ (m + 1) := by
    have heq : W_top ≃ H_p :=
      { toFun := fun w => w.1
        invFun := fun v => ⟨v, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq]
    simp [H_p, ZMod.card, hP_card]
  let Pbas : H_p → Prop := fun c =>
    ∃ qStar : { i // i ∈ ρ.unassignedPigeons },
      ∀ q : { i // i ∈ ρ.unassignedPigeons }, c q = if q = qStar then 1 else 0
  have hcard_bas :
      (Finset.univ.filter (fun w : W_top => Pbas w.1)).card ≤ m + 1 := by
    let mkBas (qStar : { i // i ∈ ρ.unassignedPigeons }) : W_top :=
      ⟨fun q => if q = qStar then 1 else 0, trivial⟩
    have hsub : Finset.univ.filter (fun w : W_top => Pbas w.1) ⊆
        (Finset.univ : Finset { i // i ∈ ρ.unassignedPigeons }).image mkBas := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨qStar, hq⟩
      refine Finset.mem_image.mpr ⟨qStar, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      funext q
      exact (hq q).symm
    calc (Finset.univ.filter (fun w : W_top => Pbas w.1)).card
      _ ≤ ((Finset.univ : Finset { i // i ∈ ρ.unassignedPigeons }).image mkBas).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset { i // i ∈ ρ.unassignedPigeons }).card :=
            Finset.card_image_le
      _ = m + 1 := by rw [Finset.card_univ, Fintype.card_coe, hP_card]
  let K_full : AddSubgroup (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) :=
    { carrier := { D0 |
        ∃ Δ : LowDegPoly ρ.RestrictedVar p d → ZMod p,
          IsHomogRestrDesign p d ρ Δ ∧ restrictDesignDegree hd Δ = D0 }
      zero_mem' := ⟨0, isHomogRestrDesign_zero p d ρ, rfl⟩
      add_mem' := fun {a b} ⟨Δa, ha, ha_eq⟩ ⟨Δb, hb, hb_eq⟩ =>
        ⟨Δa + Δb, ha.add hb, by rw [← ha_eq, ← hb_eq]; rfl⟩
      neg_mem' := fun {a} ⟨Δa, ha, ha_eq⟩ =>
        ⟨-Δa, ha.neg, by rw [← ha_eq]; rfl⟩ }
  let Bad_hole (j₀ : { j // j ∈ ρ.unassignedHoles }) :
      Finset (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) :=
    D_set.filter (fun L0 => IsStdBasisRestrCol hd1 ρ L0 j₀)
  have hper_hole : ∀ j₀ : { j // j ∈ ρ.unassignedHoles },
      (Bad_hole j₀).card * p ^ (m + 1) ≤ (m + 1) * D_set.card := by
    intro j₀
    let π : (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p) →+ H_p :=
      { toFun := fun L0 q => L0 (lowDegRestrX hd1 ρ q j₀)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hclosed : ∀ L0 ∈ D_set, ∀ k : K_full, L0 + k.1 ∈ D_set := by
      intro L0 hL0 k
      rcases k.2 with ⟨Δ, hΔ, hΔ_eq⟩
      rw [← hΔ_eq]
      exact projDesRhoSet_add_mem_of_homog hL0 hΔ
    have hFW : ∀ L0 ∈ D_set, π L0 ∈ W_top := fun _ _ => trivial
    have hKW : ∀ k : K_full, π k.1 ∈ W_top := fun _ => trivial
    have hsurj : Function.Surjective (fun k : K_full => (⟨π k.1, hKW k⟩ : W_top)) := by
      intro w
      have hex_j1 : ∃ j₁ : { j // j ∈ ρ.unassignedHoles }, j₀ ≠ j₁ := by
        have hcard_er :
            ((Finset.univ : Finset { j // j ∈ ρ.unassignedHoles }).erase j₀).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, hH_card]
        rcases Finset.card_pos.mp
            (by omega : 0 < ((Finset.univ : Finset { j // j ∈ ρ.unassignedHoles }).erase j₀).card)
          with ⟨j₁, hj₁⟩
        exact ⟨j₁, (Finset.mem_erase.mp hj₁).1.symm⟩
      rcases hex_j1 with ⟨j₁, hj01⟩
      rcases exists_octet_design { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons }
          { j : Fin n // j ∈ ρ.unassignedHoles } p d hd_pos
          (by rw [hH_card]; omega) j₁ with
        ⟨L_zero, hDes_zero, _, _, hX_zero⟩
      have hD_ex : ∀ q : { i // i ∈ ρ.unassignedPigeons },
          ∃ L : LowDegPoly ρ.RestrictedVar p d → ZMod p,
            IsDesign (ρ.restrictedSystem p) d L ∧
            ∀ (q' : { i // i ∈ ρ.unassignedPigeons })
              (j' : { j // j ∈ ρ.unassignedHoles })
              (hdeg : (MvPolynomial.X (R := ZMod p) (q', j')).totalDegree ≤ d),
              L ⟨MvPolynomial.X (q', j'), hdeg⟩ =
                if j' = j₀ then (if q' = q then 1 else 0)
                else if j' = j₁ then (if q' = q then 0 else 1)
                else 0 := by
        intro q
        rcases exists_basis_octet_design { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons }
            { j : Fin n // j ∈ ρ.unassignedHoles } p d hd_pos
            (by rw [hH_card]; exact hdm) q j₀ j₁ hj01 with ⟨L, hDes, hX⟩
        exact ⟨L, hDes, fun q' j' hdeg => by rw [hX q' j' hdeg]; split_ifs <;> rfl⟩
      choose L_bas hDes_bas hX_bas using hD_ex
      let Δ : LowDegPoly ρ.RestrictedVar p d → ZMod p :=
        ∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q • (L_bas q - L_zero)
      have hΔ_homog : IsHomogRestrDesign p d ρ Δ :=
        isHomogRestrDesign_finsetSum Finset.univ _ (fun q _ =>
          (isHomogRestrDesign_sub_of_isDesign (hDes_bas q) hDes_zero).smul (w.1 q))
      refine ⟨⟨restrictDesignDegree hd Δ, Δ, hΔ_homog, rfl⟩, Subtype.ext ?_⟩
      funext q'
      have hdeg0 : (MvPolynomial.X (R := ZMod p) (q', j₀)).totalDegree ≤ d :=
        (totalDegree_X_le_one_ring _).trans hd_pos
      have hlhs : π (restrictDesignDegree hd Δ) q' =
          ∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q *
            (L_bas q ⟨MvPolynomial.X (q', j₀), hdeg0⟩ -
              L_zero ⟨MvPolynomial.X (q', j₀), hdeg0⟩) := by
        change ((∑ q : { i // i ∈ ρ.unassignedPigeons }, w.1 q • (L_bas q - L_zero))
          ⟨MvPolynomial.X (q', j₀), hdeg0⟩) = _
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      change π (restrictDesignDegree hd Δ) q' = w.1 q'
      rw [hlhs]
      simp only [hX_bas _ q' j₀ hdeg0, hX_zero q' j₀ hdeg0, ↓reduceIte, hj01, sub_zero]
      simp
    have hpush := card_filter_closed_opaque D_set K_full W_top hclosed π hFW hKW hsurj Pbas
    have hBad_eq : (D_set.filter (fun x => Pbas (π x))).card = (Bad_hole j₀).card := by
      congr 1
      ext L0
      simp [Bad_hole, IsStdBasisRestrCol, Pbas, π]
    rw [hBad_eq, hcardW] at hpush
    rw [hpush]
    exact Nat.mul_le_mul_right _ hcard_bas
  let Bad_all := D_set.filter (fun L0 =>
    ¬ ∀ j : { j // j ∈ ρ.unassignedHoles }, ¬ IsStdBasisRestrCol hd1 ρ L0 j)
  have hBad_sub : Bad_all ⊆
      (Finset.univ : Finset { j // j ∈ ρ.unassignedHoles }).biUnion Bad_hole := by
    intro L0 hL0
    rcases Finset.mem_filter.mp hL0 with ⟨hmemD, hnot_all⟩
    push Not at hnot_all
    rcases hnot_all with ⟨j₀, hj₀⟩
    exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hmemD, hj₀⟩⟩
  have hBad_mul : Bad_all.card * p ^ (m + 1) ≤ m * (m + 1) * D_set.card := by
    calc Bad_all.card * p ^ (m + 1)
      _ ≤ ((Finset.univ : Finset { j // j ∈ ρ.unassignedHoles }).biUnion Bad_hole).card *
            p ^ (m + 1) := Nat.mul_le_mul_right _ (Finset.card_le_card hBad_sub)
      _ ≤ (∑ j₀ : { j // j ∈ ρ.unassignedHoles }, (Bad_hole j₀).card) * p ^ (m + 1) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ j₀ : { j // j ∈ ρ.unassignedHoles }, ((Bad_hole j₀).card * p ^ (m + 1)) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ _j₀ : { j // j ∈ ρ.unassignedHoles }, ((m + 1) * D_set.card) :=
            Finset.sum_le_sum (fun j₀ _ => hper_hole j₀)
      _ = m * (m + 1) * D_set.card := by
            rw [Finset.sum_const, Finset.card_univ, hH_card, smul_eq_mul, Nat.mul_assoc]
  have hpow_pos : 0 < p ^ (m + 1) := Nat.pow_pos (by omega)
  have h8_bad : 8 * Bad_all.card ≤ 5 * D_set.card := by
    have hmul_pow : (8 * Bad_all.card) * p ^ (m + 1) ≤ (5 * D_set.card) * p ^ (m + 1) := by
      calc (8 * Bad_all.card) * p ^ (m + 1)
        _ = 8 * (Bad_all.card * p ^ (m + 1)) := by ring
        _ ≤ 8 * (m * (m + 1) * D_set.card) := Nat.mul_le_mul_left 8 hBad_mul
        _ = (8 * m * (m + 1)) * D_set.card := by ring
        _ ≤ (5 * p ^ (m + 1)) * D_set.card :=
              Nat.mul_le_mul_right _ (eight_mul_m_succ_le_five_mul_pow hm4 hp2)
        _ = (5 * D_set.card) * p ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul_pow hpow_pos
  have hpart : (GoodProjDesRhoSet p d₀ d hd1 hd ρ).card + Bad_all.card = D_set.card :=
    Finset.card_filter_add_card_filter_not _
  dsimp only [D_set] at h8_bad hpart
  omega

private lemma liftDesign_injective_of_same_rho {n p d₀ : ℕ} (ρ : PHPRestriction n)
    {L0₁ L0₂ : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (heq : ρ.liftDesign L0₁ = ρ.liftDesign L0₂) :
    L0₁ = L0₂ := by
  let _ : Finite ρ.RestrictedVar := PHPRestriction.restrictedVar_finite ρ
  let _ : Fintype ρ.RestrictedVar := Fintype.ofFinite _
  let σ : ρ.RestrictedVar → MvPolynomial (PHPVar n) (ZMod p) :=
    fun v => MvPolynomial.X (v.1.1, v.2.1)
  have hσ_deg : ∀ v : ρ.RestrictedVar, (σ v).totalDegree ≤ 1 :=
    fun v => totalDegree_X_le_one_ring (v.1.1, v.2.1)
  let incl : MvPolynomial ρ.RestrictedVar (ZMod p) →ₐ[ZMod p] MvPolynomial (PHPVar n) (ZMod p) :=
    MvPolynomial.aeval σ
  have hcomp : (ρ.restrictPoly p).comp incl = AlgHom.id (ZMod p) _ := by
    apply MvPolynomial.algHom_ext
    intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simp only [AlgHom.comp_apply, AlgHom.id_apply, incl, σ, MvPolynomial.aeval_X]
    unfold PHPRestriction.restrictPoly
    rw [MvPolynomial.aeval_X]
    unfold PHPRestriction.substVar
    have hnone : ρ.assign i = none := (Finset.mem_filter.mp hi).2
    simp [hnone, hi, hj]
  funext h
  let g : LowDegPoly (PHPVar n) p d₀ :=
    ⟨incl h.1, (totalDegree_aeval_le_of_le_one σ hσ_deg h.1).trans h.2⟩
  have hrg : ρ.restrictLowDeg p d₀ g = h := by
    apply Subtype.ext
    show ((ρ.restrictPoly p).comp incl) h.1 = h.1
    rw [hcomp, AlgHom.id_apply]
  have hev := congrFun heq g
  unfold PHPRestriction.liftDesign at hev
  rw [hrg] at hev
  exact hev

private def IsFullStdBasisCol {n p d₀ : ℕ} (hd1 : 1 ≤ d₀)
    (ω : LowDegPoly (PHPVar n) p d₀ → ZMod p) (j : Fin n) : Prop :=
  ∃ iStar : Fin (n + 1), ∀ i : Fin (n + 1),
    ω (lowDegX hd1 i j) = if i = iStar then 1 else 0

private lemma assign_eq_some_iff_of_good {n p d₀ d : ℕ} [Fact p.Prime]
    (hd1 : 1 ≤ d₀) (hd : d₀ ≤ d) (ρ : PHPRestriction n)
    {L0 : LowDegPoly ρ.RestrictedVar p d₀ → ZMod p}
    (hgood : L0 ∈ GoodProjDesRhoSet p d₀ d hd1 hd ρ)
    (i : Fin (n + 1)) (j : Fin n) :
    ρ.assign i = some j ↔
      IsFullStdBasisCol hd1 (ρ.liftDesign L0) j ∧
      (ρ.liftDesign L0) (lowDegX hd1 i j) = 1 := by
  rcases Finset.mem_filter.mp hgood with ⟨hmemD, hnot_bas⟩
  have hL0 : IsDesign (ρ.restrictedSystem p) d₀ L0 := mem_projDesRhoSet_isDesign hmemD
  have hL_zero : L0 0 = 0 := addLowDeg_map_zero hL0.map_add
  constructor
  · intro hs
    refine ⟨⟨i, liftDesign_lowDegX_of_assign_some hd1 ρ hL0 hs⟩, ?_⟩
    rw [liftDesign_lowDegX_of_assign_some hd1 ρ hL0 hs i]
    simp
  · rintro ⟨⟨iStar, hcol⟩, hval1⟩
    have hnj : j ∉ ρ.unassignedHoles := by
      intro hj
      have hiStar_val : (ρ.liftDesign L0) (lowDegX hd1 iStar j) = 1 := by
        rw [hcol iStar]; simp
      have hiStar_mem : iStar ∈ ρ.unassignedPigeons := by
        by_contra hni
        rw [liftDesign_lowDegX_of_unassignedHole hd1 ρ hL_zero hj iStar] at hiStar_val
        simp [hni] at hiStar_val
      refine hnot_bas ⟨j, hj⟩ ⟨⟨iStar, hiStar_mem⟩, ?_⟩
      intro q
      have hq := hcol q.1
      rw [liftDesign_lowDegX_of_unassignedHole hd1 ρ hL_zero hj q.1] at hq
      simp only [q.2, ↓reduceDIte] at hq
      rw [hq]
      by_cases hqq : q = ⟨iStar, hiStar_mem⟩
      · subst hqq; simp
      · have hne_val : q.1 ≠ iStar := fun h => hqq (Subtype.ext h)
        simp [hqq, hne_val]
    have hex : ∃ i₀ : Fin (n + 1), ρ.assign i₀ = some j := by
      simp only [PHPRestriction.unassignedHoles, Finset.mem_filter, Finset.mem_univ,
        true_and] at hnj
      push Not at hnj
      exact hnj
    rcases hex with ⟨i₀, hs₀⟩
    rw [liftDesign_lowDegX_of_assign_some hd1 ρ hL0 hs₀ i] at hval1
    by_cases hii₀ : i = i₀
    · rw [hii₀]; exact hs₀
    · simp [hii₀] at hval1

private lemma liftPair_injOn_goodPairSet {n p m d₀ d : ℕ} [Fact p.Prime]
    (hd1 : 1 ≤ d₀) (hd : d₀ ≤ d) :
    Set.InjOn
      (fun s : (Σ ρ : PHPRestriction n, (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p)) =>
        s.1.liftDesign s.2)
      (↑((ResWithHoles n m).sigma (fun ρ => GoodProjDesRhoSet p d₀ d hd1 hd ρ))) := by
  intro ⟨ρ₁, L0₁⟩ hs₁ ⟨ρ₂, L0₂⟩ hs₂ heq
  dsimp at heq
  have hg₁ : L0₁ ∈ GoodProjDesRhoSet p d₀ d hd1 hd ρ₁ :=
    (Finset.mem_sigma.mp (Finset.mem_coe.mp hs₁)).2
  have hg₂ : L0₂ ∈ GoodProjDesRhoSet p d₀ d hd1 hd ρ₂ :=
    (Finset.mem_sigma.mp (Finset.mem_coe.mp hs₂)).2
  have hρ_eq : ρ₁ = ρ₂ := by
    apply PHPRestriction.ext
    funext i
    have hiff : ∀ j : Fin n, ρ₁.assign i = some j ↔ ρ₂.assign i = some j := by
      intro j
      rw [assign_eq_some_iff_of_good hd1 hd ρ₁ hg₁ i j,
        assign_eq_some_iff_of_good hd1 hd ρ₂ hg₂ i j, heq]
    cases h1 : ρ₁.assign i with
    | none =>
      cases h2 : ρ₂.assign i with
      | none => rfl
      | some j =>
        have := (hiff j).mpr h2
        rw [h1] at this
        cases this
    | some j =>
      exact ((hiff j).mp h1).symm
  subst hρ_eq
  have hL_eq : L0₁ = L0₂ := liftDesign_injective_of_same_rho ρ₁ heq
  subst hL_eq
  rfl

/-- **Degree-2 Adaptive Conflict Search Tree on `OmegaRestrictedWithHoles n p m d₀ d hd`**:
For every prime `p`, `2 ≤ d₀`, `d₀ ≤ d`, `2 * d ≤ m`, `m ≤ n`, and `t : ℕ`, there exists an
adaptive conflict search tree `T` querying polynomials of degree `≤ d₀` of height
`T.height ≤ Nat.clog 2 n + t` whose failure probability on the distinct-map set
`OmegaRestrictedWithHoles n p m d₀ d hd` satisfies
`conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T ≤ (8 / 3) * (1 / p^t + 1 / p^m)`. -/
theorem exists_conflict_tree_omegaRestrictedWithHoles_le
    (n p m d₀ d t : ℕ) [Fact p.Prime]
    (hd2 : 2 ≤ d₀) (hd : d₀ ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n) :
    ∃ T : SearchTree (PHPVar n) p d₀ (LowDegPoly (PHPVar n) p d₀ × LowDegPoly (PHPVar n) p d₀),
      T.height ≤ Nat.clog 2 n + t ∧
      conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T ≤
        (8 / 3 : ℚ) * ((1 : ℚ) / ((p : ℚ) ^ t) + (1 : ℚ) / ((p : ℚ) ^ m)) := by
  have hd1 : 1 ≤ d₀ := by omega
  have hd_pos : 1 ≤ d := by omega
  have hn : 1 ≤ n := by omega
  let ρ₀ := canonicalPHPRestriction hmn
  have hρ₀ : ρ₀ ∈ ResWithHoles n m := canonicalPHPRestriction_mem_resWithHoles hmn
  have : Nonempty { ρ : PHPRestriction n // ρ ∈ ResWithHoles n m } := ⟨⟨ρ₀, hρ₀⟩⟩
  rcases exists_probe_matrix_zeroSum_ker_bound (ZMod p) t m
      (fun r : { ρ : PHPRestriction n // ρ ∈ ResWithHoles n m } => r.1.unassignedPigeons)
      (fun r => card_unassignedPigeons_of_nRho r.1 (Finset.mem_filter.mp r.2).2 hmn) with
    ⟨A, hA⟩
  rw [ZMod.card] at hA
  let T₀ := conflictHoleBisectTree hn hd1 A 0 n 1 (Nat.clog 2 n)
  refine ⟨T₀, height_conflictHoleBisectTree_le hn hd1 A (Nat.clog 2 n) 0 n 1, ?_⟩
  let Ω := OmegaRestrictedWithHoles n p m d₀ d hd
  let ProjPairs := (ResWithHoles n m).sigma (fun ρ => ProjDesRhoSet p d₀ d hd ρ)
  let GoodPairs := (ResWithHoles n m).sigma (fun ρ => GoodProjDesRhoSet p d₀ d hd1 hd ρ)
  let liftPair : (Σ ρ : PHPRestriction n, (LowDegPoly ρ.RestrictedVar p d₀ → ZMod p)) →
      (LowDegPoly (PHPVar n) p d₀ → ZMod p) :=
    fun s => s.1.liftDesign s.2
  have hΩ_eq : Ω = ProjPairs.image liftPair := omegaRestrictedWithHoles_eq_image_projPair hd
  -- 1. Upper bound on failing elements of Ω via failing elements of ProjPairs
  have hfail_Ω_le :
      (Ω.filter (fun ω => ¬ IsConflictPair ω (T₀.eval ω))).card ≤
        (ProjPairs.filter (fun s =>
          ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).card := by
    have hsub : Ω.filter (fun ω => ¬ IsConflictPair ω (T₀.eval ω)) ⊆
        (ProjPairs.filter (fun s =>
          ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).image liftPair := by
      intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hωΩ, hfail⟩
      rw [hΩ_eq] at hωΩ
      rcases Finset.mem_image.mp hωΩ with ⟨s, hs, rfl⟩
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hfail⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- 2. Lower bound 3 * ProjPairs.card ≤ 8 * Ω.card via column-identifiable GoodPairs
  have h3_proj_le_8_Ω : 3 * ProjPairs.card ≤ 8 * Ω.card := by
    have hgood_sub : GoodPairs.image liftPair ⊆ Ω := by
      rw [hΩ_eq]
      refine Finset.image_subset_image (fun s hs => ?_)
      rcases Finset.mem_sigma.mp hs with ⟨hρ, hg⟩
      exact Finset.mem_sigma.mpr ⟨hρ, (Finset.mem_filter.mp hg).1⟩
    have hgood_card : GoodPairs.card ≤ Ω.card := by
      rw [← Finset.card_image_of_injOn (liftPair_injOn_goodPairSet hd1 hd)]
      exact Finset.card_le_card hgood_sub
    have hsum_3_8 : 3 * ProjPairs.card ≤ 8 * GoodPairs.card := by
      dsimp [ProjPairs, GoodPairs]
      rw [Finset.card_sigma, Finset.card_sigma, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun ρ hρ =>
        three_mul_projDesRhoSet_le_eight_mul_good hd2 hd hdm hmn hρ)
    exact hsum_3_8.trans (Nat.mul_le_mul_left 8 hgood_card)
  -- 3. Uniformity of (ProjDesRhoSet ρ).card = C and total ProjPairs failure bound
  let C := (ProjDesRhoSet p d₀ d hd ρ₀).card
  have hProj_card : ProjPairs.card = (ResWithHoles n m).card * C := by
    dsimp [ProjPairs]
    rw [Finset.card_sigma]
    have hconst : ∀ ρ ∈ ResWithHoles n m, (ProjDesRhoSet p d₀ d hd ρ).card = C :=
      fun ρ hρ => card_projDesRhoSet_eq hd hmn hρ hρ₀
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hsum_ker_eq :
      (∑ r : { ρ : PHPRestriction n // ρ ∈ ResWithHoles n m },
        Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A r.1.unassignedPigeons))) =
      ∑ ρ ∈ ResWithHoles n m,
        Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)) := by
    refine Finset.sum_bij (fun r _ => r.1) (fun r _ => r.2)
      (fun a _ b _ h => Subtype.ext h)
      (fun ρ hρ => ⟨⟨ρ, hρ⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hpair_fail_eq :
      (ProjPairs.filter (fun s =>
        ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).card =
      ∑ ρ ∈ ResWithHoles n m,
        ((ProjDesRhoSet p d₀ d hd ρ).filter (fun L0 =>
          ¬ IsConflictPair (ρ.liftDesign L0) (T₀.eval (ρ.liftDesign L0)))).card := by
    dsimp [ProjPairs]
    rw [← Finset.card_sigma]
    congr 1
    ext ⟨ρ, L0⟩
    simp [liftPair, and_assoc]
  have hpair_nat :
      (ProjPairs.filter (fun s =>
        ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).card * (p ^ m * p ^ t) ≤
      ProjPairs.card * (p ^ m + p ^ t) := by
    have hstep1 :
        (ProjPairs.filter (fun s =>
          ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).card * p ^ m ≤
        (∑ ρ ∈ ResWithHoles n m,
          Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons))) * C := by
      rw [hpair_fail_eq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum (fun ρ hρ => ?_)
      change ((ProjDesRhoSet p d₀ d hd ρ).filter (fun L0 =>
        ¬ IsConflictPair (ρ.liftDesign L0) (T₀.eval (ρ.liftDesign L0)))).card * p ^ m ≤
        Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons)) *
          (ProjDesRhoSet p d₀ d hd ρ₀).card
      rw [← card_projDesRhoSet_eq hd hmn hρ hρ₀]
      exact per_rho_proj_conflict_fail_mul_le hn hd2 hd hdm hmn hρ A
    have hR_card : Fintype.card { ρ : PHPRestriction n // ρ ∈ ResWithHoles n m } =
        (ResWithHoles n m).card := Fintype.card_coe (ResWithHoles n m)
    rw [hsum_ker_eq, hR_card] at hA
    calc (ProjPairs.filter (fun s =>
            ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).card * (p ^ m * p ^ t)
      _ = ((ProjPairs.filter (fun s =>
            ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).card * p ^ m) * p ^ t := by ring
      _ ≤ ((∑ ρ ∈ ResWithHoles n m,
            Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons))) * C) *
            p ^ t := Nat.mul_le_mul_right _ hstep1
      _ = ((∑ ρ ∈ ResWithHoles n m,
            Fintype.card (LinearMap.ker (probeEvalMap (ZMod p) A ρ.unassignedPigeons))) *
            p ^ t) * C := by ring
      _ ≤ ((ResWithHoles n m).card * (p ^ m + p ^ t)) * C :=
            Nat.mul_le_mul_right C hA
      _ = ProjPairs.card * (p ^ m + p ^ t) := by rw [hProj_card]; ring
  -- 4. Combine into the rational conflictFailProb bound on Ω
  have hΩ_ne : Ω.Nonempty :=
    (omegaRestrictedWithHoles_nonempty_and_designs n p m d₀ d hd_pos hd (by omega) hmn).1
  have hΩ_pos : (0 : ℚ) < (Ω.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr hΩ_ne
  have hp_pos : (0 : ℚ) < (p : ℚ) := by
    have : 0 < p := (Fact.out : p.Prime).pos
    exact_mod_cast this
  have hpt_pos : (0 : ℚ) < (p : ℚ) ^ t := pow_pos hp_pos t
  have hpm_pos : (0 : ℚ) < (p : ℚ) ^ m := pow_pos hp_pos m
  have hnat_final :
      3 * (Ω.filter (fun ω => ¬ IsConflictPair ω (T₀.eval ω))).card * (p ^ t * p ^ m) ≤
        8 * Ω.card * (p ^ t + p ^ m) := by
    calc 3 * (Ω.filter (fun ω => ¬ IsConflictPair ω (T₀.eval ω))).card * (p ^ t * p ^ m)
      _ ≤ 3 * (ProjPairs.filter (fun s =>
            ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).card * (p ^ t * p ^ m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hfail_Ω_le)
      _ = 3 * ((ProjPairs.filter (fun s =>
            ¬ IsConflictPair (liftPair s) (T₀.eval (liftPair s)))).card * (p ^ m * p ^ t)) := by
            ring
      _ ≤ 3 * (ProjPairs.card * (p ^ m + p ^ t)) :=
            Nat.mul_le_mul_left 3 hpair_nat
      _ = (3 * ProjPairs.card) * (p ^ t + p ^ m) := by ring
      _ ≤ (8 * Ω.card) * (p ^ t + p ^ m) :=
            Nat.mul_le_mul_right _ h3_proj_le_8_Ω
  have hq_final :
      3 * ((Ω.filter (fun ω => ¬ IsConflictPair ω (T₀.eval ω))).card : ℚ) *
        ((p : ℚ) ^ t * (p : ℚ) ^ m) ≤
      8 * (Ω.card : ℚ) * ((p : ℚ) ^ t + (p : ℚ) ^ m) := by
    exact_mod_cast hnat_final
  unfold conflictFailProb
  change ((Ω.filter (fun ω => ¬ IsConflictPair ω (T₀.eval ω))).card : ℚ) / (Ω.card : ℚ) ≤ _
  rw [one_div_add_one_div (ne_of_gt hpt_pos) (ne_of_gt hpm_pos)]
  have hrr : (8 / 3 : ℚ) * (((p : ℚ) ^ t + (p : ℚ) ^ m) / ((p : ℚ) ^ t * (p : ℚ) ^ m)) =
      (8 * ((p : ℚ) ^ t + (p : ℚ) ^ m)) / (3 * ((p : ℚ) ^ t * (p : ℚ) ^ m)) := by ring
  rw [hrr, div_le_div_iff₀ hΩ_pos (mul_pos (by norm_num : (0 : ℚ) < 3) (mul_pos hpt_pos hpm_pos))]
  linarith

end TruthMines.Results.PHPPseudoSolutions
