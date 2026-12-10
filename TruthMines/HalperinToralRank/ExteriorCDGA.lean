import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fintype.Order
import TruthMines.HalperinToralRank.LieAlgebra

/-!
# Minimal Sullivan Exterior CDGA `HalperinCDGA s m`

Constructs the simply connected minimal Sullivan rational exterior algebra
`(HalperinCDGA s m, *, cdgaDegSubmodule, cdgaDiff)` dual to `HalperinLie s m = V ⊕ W ⊕ U` with
odd Chevalley–Eilenberg generators in cohomological degrees `(3, 5, 7)`:

- Exact exterior associative `ℚ`-algebra structure of dimension `2 ^ (n + w + u)` with graded
  commutativity `x * y = (-1)^(p * q) • (y * x)` for `x ∈ C^p, y ∈ C^q`,
- Simply connectivity (`C^0 = ℚ • 1`, `C^1 = ⊥`, `C^2 = ⊥`),
- Quadratic Chevalley–Eilenberg differential `cdgaDiff s m` of cohomological degree `+1`
  satisfying the graded Leibniz rule `cdgaDiff_mul`, nilpotency `(cdgaDiff s m) ∘ (cdgaDiff s m) = 0`
  (from the Jacobi identity on `HalperinLie s m`), and word-length filtration shift
  `d(F^p) ⊆ F^(p + 1)` (`p ≥ 1`, Sullivan minimality `d(C^+) ⊆ (C^+)^2`),
- Poincaré duality in formal dimension `formalDim s m = 3 n + 5 w + 7 u`: vanishing top trace
  `topTrace s m (cdgaDiff s m x) = 0`, nondegeneracy of `(x, y) ↦ topTrace s m (x * y)`, and
  oddness of `formalDim - dim Z(𝔤)` for `(5, 15)` (`= 5525`) and for `(h^2, 4 h^3 - h^2)` for all
  odd `h ≥ 3`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.HalperinToralRank

/-! ## Section 1: Linearly Ordered Generator Index and Basis of `HalperinLie s m` -/

/-- Total dimension `M = n + w + u` of `HalperinLie s m` (number of exterior CDGA generators). -/
abbrev dimLie (s m : ℕ) : ℕ :=
  dimV s m + dimW s m + dimU s m

/-- Raw disjoint-union generator index `(V) ⊕ (W) ⊕ (U)` for `HalperinLie s m`. -/
abbrev RawGenIdx (s m : ℕ) : Type :=
  Fin (dimV s m) ⊕ PairIdx (dimV s m) ⊕ IdxU s m

theorem card_rawGenIdx (s m : ℕ) : Fintype.card (RawGenIdx s m) = dimLie s m := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_pairIdx, card_idxU]
  unfold dimLie dimV dimW
  ring

/-- Linearly ordered finite generator index `Fin (dimLie s m)`. -/
abbrev GenIdx (s m : ℕ) : Type :=
  Fin (dimLie s m)

/-- Equivalence between `GenIdx s m` and `RawGenIdx s m`. -/
noncomputable def genIdxEquivRaw (s m : ℕ) : GenIdx s m ≃ RawGenIdx s m :=
  (Fintype.equivFinOfCardEq (card_rawGenIdx s m)).symm

/-- Natural Lie weight `1, 2, 3` of generator `i : GenIdx s m`. -/
noncomputable def genWeight (s m : ℕ) (i : GenIdx s m) : ℕ :=
  match genIdxEquivRaw s m i with
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr _) => 3

/-- Odd cohomological degree `2 * weight + 1 ∈ {3, 5, 7}` of generator `i : GenIdx s m`. -/
noncomputable def genCohomDeg (s m : ℕ) (i : GenIdx s m) : ℕ :=
  2 * genWeight s m i + 1

theorem genCohomDeg_ge_three (s m : ℕ) (i : GenIdx s m) : 3 ≤ genCohomDeg s m i := by
  unfold genCohomDeg genWeight
  split <;> omega

theorem odd_genCohomDeg (s m : ℕ) (i : GenIdx s m) : Odd (genCohomDeg s m i) :=
  ⟨genWeight s m i, rfl⟩

/-- `ℚ`-linear equivalence `(GenIdx s m → ℚ) ≃ₗ[ℚ] HalperinLie s m`. -/
noncomputable def lieEquivPi (s m : ℕ) : HalperinLie s m ≃ₗ[ℚ] (GenIdx s m → ℚ) where
  toFun x i :=
    match genIdxEquivRaw s m i with
    | Sum.inl a => x.v a
    | Sum.inr (Sum.inl p) => x.w p
    | Sum.inr (Sum.inr u) => x.u u
  invFun f :=
    { v := fun a => f ((genIdxEquivRaw s m).symm (Sum.inl a))
      w := fun p => f ((genIdxEquivRaw s m).symm (Sum.inr (Sum.inl p)))
      u := fun u => f ((genIdxEquivRaw s m).symm (Sum.inr (Sum.inr u))) }
  left_inv x := by
    ext <;> simp
  right_inv f := by
    ext i
    rcases h : genIdxEquivRaw s m i with a | p | u
    · have : (genIdxEquivRaw s m).symm (Sum.inl a) = i := (Equiv.symm_apply_eq _).mpr h.symm
      simp [h, this]
    · have : (genIdxEquivRaw s m).symm (Sum.inr (Sum.inl p)) = i :=
        (Equiv.symm_apply_eq _).mpr h.symm
      simp [h, this]
    · have : (genIdxEquivRaw s m).symm (Sum.inr (Sum.inr u)) = i :=
        (Equiv.symm_apply_eq _).mpr h.symm
      simp [h, this]
  map_add' x y := by
    ext i; dsimp
    cases genIdxEquivRaw s m i with
    | inl _ => rfl
    | inr r => cases r <;> rfl
  map_smul' r x := by
    ext i; dsimp
    cases genIdxEquivRaw s m i with
    | inl _ => rfl
    | inr r => cases r <;> rfl

/-- Standard weight-homogeneous basis of `HalperinLie s m` indexed by `GenIdx s m`. -/
noncomputable def lieStdBasis (s m : ℕ) : Module.Basis (GenIdx s m) ℚ (HalperinLie s m) :=
  Module.Basis.ofRepr
    ((lieEquivPi s m).trans (Finsupp.linearEquivFunOnFinite ℚ ℚ (GenIdx s m)).symm)

/-- Because `HalperinLie s m` is naturally graded in weights `1, 2, 3`, any nonvanishing structure
constant `c_{a, b}^k = (lieStdBasis s m).repr ⁅b_a, b_b⁆ k ≠ 0` satisfies
`genWeight a + genWeight b = genWeight k`. -/
theorem lieStdBasis_bracket_weight {s m : ℕ} {a b k : GenIdx s m}
    (h : (lieStdBasis s m).repr ⁅lieStdBasis s m a, lieStdBasis s m b⁆ k ≠ 0) :
    genWeight s m a + genWeight s m b = genWeight s m k := by
  have hrepr : ∀ (x : HalperinLie s m) (j : GenIdx s m),
      (lieStdBasis s m).repr x j = lieEquivPi s m x j := fun _ _ => rfl
  rw [hrepr] at h
  have hstd : ∀ c : GenIdx s m, lieStdBasis s m c = (lieEquivPi s m).symm (Pi.single c 1) := by
    intro c
    apply (lieEquivPi s m).injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    change (lieStdBasis s m).repr (lieStdBasis s m c) j = (Pi.single (M := fun _ => ℚ) c (1 : ℚ)) j
    rw [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases h : c = j
    · subst h; simp
    · have h' : j ≠ c := Ne.symm h; simp [h, h']
  have hba : lieStdBasis s m a = (lieEquivPi s m).symm (Pi.single a 1) := hstd a
  have hbb : lieStdBasis s m b = (lieEquivPi s m).symm (Pi.single b 1) := hstd b
  unfold genWeight
  rcases hk : genIdxEquivRaw s m k with ak | pk | uk
  · exfalso
    apply h
    simp [lieEquivPi, hk]
  · -- `k` has weight `2`: `[b_a, b_b].w ≠ 0` forces `b_a.v ≠ 0` and `b_b.v ≠ 0`, so `a, b` have weight `1`
    have hw_ne : (⁅lieStdBasis s m a, lieStdBasis s m b⁆).w pk ≠ 0 := by
      simpa [lieEquivPi, hk] using h
    have hav : (lieStdBasis s m a).v ≠ 0 := by
      intro h0; apply hw_ne; simp [h0]
    have hbv : (lieStdBasis s m b).v ≠ 0 := by
      intro h0; apply hw_ne; simp [h0]
    rcases ha : genIdxEquivRaw s m a with aa | pa | ua
    · rcases hb : genIdxEquivRaw s m b with ab | pb | ub
      · rfl
      · exfalso; apply hbv; ext t
        have hne : (genIdxEquivRaw s m).symm (Sum.inl t) ≠ b := by
          intro heq; have := (Equiv.symm_apply_eq _).mp heq; rw [hb] at this; cases this
        simp [hbb, lieEquivPi, Pi.single_eq_of_ne hne]
      · exfalso; apply hbv; ext t
        have hne : (genIdxEquivRaw s m).symm (Sum.inl t) ≠ b := by
          intro heq; have := (Equiv.symm_apply_eq _).mp heq; rw [hb] at this; cases this
        simp [hbb, lieEquivPi, Pi.single_eq_of_ne hne]
    · exfalso; apply hav; ext t
      have hne : (genIdxEquivRaw s m).symm (Sum.inl t) ≠ a := by
        intro heq; have := (Equiv.symm_apply_eq _).mp heq; rw [ha] at this; cases this
      simp [hba, lieEquivPi, Pi.single_eq_of_ne hne]
    · exfalso; apply hav; ext t
      have hne : (genIdxEquivRaw s m).symm (Sum.inl t) ≠ a := by
        intro heq; have := (Equiv.symm_apply_eq _).mp heq; rw [ha] at this; cases this
      simp [hba, lieEquivPi, Pi.single_eq_of_ne hne]
  · -- `k` has weight `3`: `[b_a, b_b].u = bracketVW a.v b.w - bracketVW b.v a.w ≠ 0`
    have hu_ne : (⁅lieStdBasis s m a, lieStdBasis s m b⁆).u uk ≠ 0 := by
      simpa [lieEquivPi, hk] using h
    have hv_zero_of_not_inl : ∀ {c : GenIdx s m}, (∀ ac, genIdxEquivRaw s m c ≠ Sum.inl ac) →
        (lieStdBasis s m c).v = 0 := by
      intro c hc; ext t
      have hne : (genIdxEquivRaw s m).symm (Sum.inl t) ≠ c := by
        intro heq; exact hc t ((Equiv.symm_apply_eq _).mp heq).symm
      rw [hstd c]; simp [lieEquivPi, Pi.single_eq_of_ne hne]
    have hw_zero_of_not_inrl : ∀ {c : GenIdx s m},
        (∀ pc, genIdxEquivRaw s m c ≠ Sum.inr (Sum.inl pc)) →
        (lieStdBasis s m c).w = 0 := by
      intro c hc; ext p
      have hne : (genIdxEquivRaw s m).symm (Sum.inr (Sum.inl p)) ≠ c := by
        intro heq; exact hc p ((Equiv.symm_apply_eq _).mp heq).symm
      rw [hstd c]; simp [lieEquivPi, Pi.single_eq_of_ne hne]
    rcases ha : genIdxEquivRaw s m a with aa | pa | ua
    · rcases hb : genIdxEquivRaw s m b with ab | pb | ub
      · exfalso; apply hu_ne
        have haw0 : (lieStdBasis s m a).w = 0 :=
          hw_zero_of_not_inrl (fun p hp => by rw [ha] at hp; cases hp)
        have hbw0 : (lieStdBasis s m b).w = 0 :=
          hw_zero_of_not_inrl (fun p hp => by rw [hb] at hp; cases hp)
        simp [haw0, hbw0, bracketVW_zero_right]
      · rfl
      · exfalso; apply hu_ne
        have haw0 : (lieStdBasis s m a).w = 0 :=
          hw_zero_of_not_inrl (fun p hp => by rw [ha] at hp; cases hp)
        have hbv0 : (lieStdBasis s m b).v = 0 :=
          hv_zero_of_not_inl (fun t ht => by rw [hb] at ht; cases ht)
        have hbw0 : (lieStdBasis s m b).w = 0 :=
          hw_zero_of_not_inrl (fun p hp => by rw [hb] at hp; cases hp)
        simp [haw0, hbv0, hbw0, bracketVW_zero_right]
    · rcases hb : genIdxEquivRaw s m b with ab | pb | ub
      · rfl
      · exfalso; apply hu_ne
        have hav0 : (lieStdBasis s m a).v = 0 :=
          hv_zero_of_not_inl (fun t ht => by rw [ha] at ht; cases ht)
        have hbv0 : (lieStdBasis s m b).v = 0 :=
          hv_zero_of_not_inl (fun t ht => by rw [hb] at ht; cases ht)
        simp [hav0, hbv0, bracketVW_zero_left]
      · exfalso; apply hu_ne
        have hav0 : (lieStdBasis s m a).v = 0 :=
          hv_zero_of_not_inl (fun t ht => by rw [ha] at ht; cases ht)
        have hbv0 : (lieStdBasis s m b).v = 0 :=
          hv_zero_of_not_inl (fun t ht => by rw [hb] at ht; cases ht)
        simp [hav0, hbv0, bracketVW_zero_left]
    · exfalso; apply hu_ne
      have hav0 : (lieStdBasis s m a).v = 0 :=
        hv_zero_of_not_inl (fun t ht => by rw [ha] at ht; cases ht)
      have haw0 : (lieStdBasis s m a).w = 0 :=
        hw_zero_of_not_inrl (fun p hp => by rw [ha] at hp; cases hp)
      simp [hav0, haw0, bracketVW_zero_left, bracketVW_zero_right]


/-! ## Section 2: Exterior Algebra Structure and Graded Commutativity on `HalperinCDGA s m` -/

/-- Underlying vector space of `HalperinCDGA s m`: functions on subsets `Finset (GenIdx s m) → ℚ`,
representing `Λ(V* ⊕ W* ⊕ U*)` in the sorted exterior monomial basis. -/
abbrev HalperinCDGA (s m : ℕ) : Type :=
  Finset (GenIdx s m) → ℚ

/-- Basis exterior monomial `e_S` (`S : Finset (GenIdx s m)`). -/
def cdgaMonomial (s m : ℕ) (S : Finset (GenIdx s m)) : HalperinCDGA s m :=
  Pi.single S 1

theorem finrank_halperinCDGA (s m : ℕ) :
    Module.finrank ℚ (HalperinCDGA s m) = 2 ^ dimLie s m := by
  rw [Module.finrank_pi, Fintype.card_finset, Fintype.card_fin]

/-- Inversion count `|{(a, b) ∈ S × T : b < a}|` governing exterior shuffle signs. -/
def invCount {N : ℕ} (S T : Finset (Fin N)) : ℕ :=
  ((S ×ˢ T).filter (fun p => p.2 < p.1)).card

/-- Koszul shuffle sign `(-1) ^ invCount S T ∈ ℚ`. -/
def koszulSign {N : ℕ} (S T : Finset (Fin N)) : ℚ :=
  (-1 : ℚ) ^ invCount S T

@[simp] theorem invCount_empty_left {N : ℕ} (T : Finset (Fin N)) :
    invCount ∅ T = 0 := by
  simp [invCount]

@[simp] theorem invCount_empty_right {N : ℕ} (S : Finset (Fin N)) :
    invCount S ∅ = 0 := by
  simp [invCount]

@[simp] theorem koszulSign_empty_left {N : ℕ} (T : Finset (Fin N)) :
    koszulSign ∅ T = 1 := by
  simp [koszulSign]

@[simp] theorem koszulSign_empty_right {N : ℕ} (S : Finset (Fin N)) :
    koszulSign S ∅ = 1 := by
  simp [koszulSign]

theorem invCount_union_left {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (C : Finset (Fin N)) :
    invCount (A ∪ B) C = invCount A C + invCount B C := by
  unfold invCount
  have hprod : (A ∪ B) ×ˢ C = (A ×ˢ C) ∪ (B ×ˢ C) := Finset.union_product
  have hdisj : Disjoint ((A ×ˢ C).filter (fun p => p.2 < p.1))
      ((B ×ˢ C).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hAB hp1.1.1 hp2.1.1
  rw [hprod, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

theorem invCount_union_right {N : ℕ} (A : Finset (Fin N)) {B C : Finset (Fin N)}
    (hBC : Disjoint B C) :
    invCount A (B ∪ C) = invCount A B + invCount A C := by
  unfold invCount
  have hprod : A ×ˢ (B ∪ C) = (A ×ˢ B) ∪ (A ×ˢ C) := Finset.product_union
  have hdisj : Disjoint ((A ×ˢ B).filter (fun p => p.2 < p.1))
      ((A ×ˢ C).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hBC hp1.1.2 hp2.1.2
  rw [hprod, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

theorem invCount_comm_sum {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B) :
    invCount A B + invCount B A = A.card * B.card := by
  unfold invCount
  let S₁ := (A ×ˢ B).filter (fun p => p.2 < p.1)
  let S₂ := (A ×ˢ B).filter (fun p => p.1 < p.2)
  have hbij : ((B ×ˢ A).filter (fun p => p.2 < p.1)).card = S₂.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨b, a⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, S₂] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h
      cases h; rfl
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, S₂] at hp
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  rw [hbij]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion : S₁ ∪ S₂ = A ×ˢ B := by
    ext ⟨a, b⟩
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hab
      rcases lt_trichotomy b a with hlt | rfl | hgt
      · exact Or.inl ⟨hab, hlt⟩
      · exact absurd hab.2 (Finset.disjoint_left.mp hAB hab.1)
      · exact Or.inr ⟨hab, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product]

/-- Exterior product on `HalperinCDGA s m`. -/
def cdgaMul {s m : ℕ} (f g : HalperinCDGA s m) : HalperinCDGA s m :=
  fun U => ∑ S ∈ U.powerset, koszulSign S (U \ S) * f S * g (U \ S)

theorem cdgaMul_zero_left {s m : ℕ} (g : HalperinCDGA s m) : cdgaMul 0 g = 0 := by
  ext U; simp [cdgaMul]

theorem cdgaMul_zero_right {s m : ℕ} (f : HalperinCDGA s m) : cdgaMul f 0 = 0 := by
  ext U; simp [cdgaMul]

theorem cdgaMul_add_left {s m : ℕ} (f₁ f₂ g : HalperinCDGA s m) :
    cdgaMul (f₁ + f₂) g = cdgaMul f₁ g + cdgaMul f₂ g := by
  ext U
  simp only [cdgaMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem cdgaMul_add_right {s m : ℕ} (f g₁ g₂ : HalperinCDGA s m) :
    cdgaMul f (g₁ + g₂) = cdgaMul f g₁ + cdgaMul f g₂ := by
  ext U
  simp only [cdgaMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem cdgaMul_smul_left {s m : ℕ} (r : ℚ) (f g : HalperinCDGA s m) :
    cdgaMul (r • f) g = r • cdgaMul f g := by
  ext U
  simp only [cdgaMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem cdgaMul_smul_right {s m : ℕ} (r : ℚ) (f g : HalperinCDGA s m) :
    cdgaMul f (r • g) = r • cdgaMul f g := by
  ext U
  simp only [cdgaMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem cdgaMul_monomial {s m : ℕ} (A B : Finset (GenIdx s m)) :
    cdgaMul (cdgaMonomial s m A) (cdgaMonomial s m B) =
      if Disjoint A B then koszulSign A B • cdgaMonomial s m (A ∪ B) else 0 := by
  ext U
  unfold cdgaMul cdgaMonomial
  by_cases hAB : Disjoint A B
  · simp only [hAB, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    by_cases hU : U = A ∪ B
    · subst hU
      rw [Finset.sum_eq_single A]
      · have hsdiff : (A ∪ B) \ A = B := Finset.union_sdiff_cancel_left hAB
        rw [hsdiff]
        simp
      · intro S _ hSA
        rw [Pi.single_eq_of_ne hSA]
        ring
      · intro hnot
        exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) hnot
    · rw [Pi.single_eq_of_ne hU, mul_zero]
      apply Finset.sum_eq_zero
      intro S hS
      by_cases hSA : S = A
      · subst S
        have hSB : U \ A ≠ B := by
          intro hEq
          apply hU
          have hsub : A ⊆ U := Finset.mem_powerset.mp hS
          rw [← hEq, Finset.union_sdiff_of_subset hsub]
        rw [Pi.single_eq_of_ne hSB]
        ring
      · rw [Pi.single_eq_of_ne hSA]
        ring
  · simp only [hAB, ↓reduceIte, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hSA : S = A
    · subst S
      have hSB : U \ A ≠ B := by
        intro hEq
        apply hAB
        rw [← hEq]
        exact Finset.disjoint_sdiff
      rw [Pi.single_eq_of_ne hSB]
      ring
    · rw [Pi.single_eq_of_ne hSA]
      ring

theorem cdga_decomp {s m : ℕ} (f : HalperinCDGA s m) :
    f = ∑ S : Finset (GenIdx s m), f S • cdgaMonomial s m S := by
  ext U
  simp only [cdgaMonomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S _ hSU; rw [Pi.single_eq_of_ne (Ne.symm hSU), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ U) hnot

theorem cdgaMul_one_left {s m : ℕ} (g : HalperinCDGA s m) :
    cdgaMul (cdgaMonomial s m ∅) g = g := by
  ext U
  unfold cdgaMul cdgaMonomial
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    rw [Pi.single_eq_of_ne hS]; ring
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset U)) hnot

theorem cdgaMul_one_right {s m : ℕ} (f : HalperinCDGA s m) :
    cdgaMul f (cdgaMonomial s m ∅) = f := by
  ext U
  unfold cdgaMul cdgaMonomial
  rw [Finset.sum_eq_single U]
  · simp
  · intro S hS hSU
    have hne : U \ S ≠ ∅ := by
      rw [Ne, Finset.sdiff_eq_empty_iff_subset]
      intro hsub
      exact hSU (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) hsub)
    rw [Pi.single_eq_of_ne hne]; ring
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl U)) hnot

theorem cdgaMul_monomial_assoc {s m : ℕ} (A B C : Finset (GenIdx s m)) :
    cdgaMul (cdgaMul (cdgaMonomial s m A) (cdgaMonomial s m B)) (cdgaMonomial s m C) =
      cdgaMul (cdgaMonomial s m A) (cdgaMul (cdgaMonomial s m B) (cdgaMonomial s m C)) := by
  by_cases hAB : Disjoint A B
  · by_cases hBC : Disjoint B C
    · by_cases hAC : Disjoint A C
      · have hAB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
        have hA_BC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
        simp only [cdgaMul_monomial, hAB, hBC, ↓reduceIte, cdgaMul_smul_left, cdgaMul_smul_right,
          hAB_C, hA_BC, smul_smul, Finset.union_assoc]
        congr 1
        unfold koszulSign
        rw [← pow_add, ← pow_add, invCount_union_left hAB C, invCount_union_right A hBC]
        ring_nf
      · have hAB_C : ¬Disjoint (A ∪ B) C := fun h => hAC (Finset.disjoint_union_left.mp h).1
        have hA_BC : ¬Disjoint A (B ∪ C) := fun h => hAC (Finset.disjoint_union_right.mp h).2
        simp [cdgaMul_monomial, hAB, hBC, hAB_C, hA_BC, cdgaMul_smul_left, cdgaMul_smul_right]
    · have hAB_C : ¬Disjoint (A ∪ B) C := fun h => hBC (Finset.disjoint_union_left.mp h).2
      simp [cdgaMul_monomial, hAB, hBC, hAB_C, cdgaMul_smul_left, cdgaMul_zero_right]
  · by_cases hBC : Disjoint B C
    · have hA_BC : ¬Disjoint A (B ∪ C) := fun h => hAB (Finset.disjoint_union_right.mp h).1
      simp [cdgaMul_monomial, hAB, hBC, hA_BC, cdgaMul_zero_left, cdgaMul_smul_right]
    · simp [cdgaMul_monomial, hAB, hBC, cdgaMul_zero_left, cdgaMul_zero_right]

theorem cdgaMul_sum_left {s m : ℕ} {ι : Type*} (S : Finset ι) (u : ι → HalperinCDGA s m)
    (v : HalperinCDGA s m) :
    cdgaMul (∑ i ∈ S, u i) v = ∑ i ∈ S, cdgaMul (u i) v := by
  classical
  refine Finset.induction_on S (by simp [cdgaMul_zero_left]) fun i T hi ih => ?_
  rw [Finset.sum_insert hi, Finset.sum_insert hi, cdgaMul_add_left, ih]

theorem cdgaMul_sum_right {s m : ℕ} {ι : Type*} (S : Finset ι) (u : HalperinCDGA s m)
    (v : ι → HalperinCDGA s m) :
    cdgaMul u (∑ i ∈ S, v i) = ∑ i ∈ S, cdgaMul u (v i) := by
  classical
  refine Finset.induction_on S (by simp [cdgaMul_zero_right]) fun i T hi ih => ?_
  rw [Finset.sum_insert hi, Finset.sum_insert hi, cdgaMul_add_right, ih]

theorem cdgaMul_assoc {s m : ℕ} (f g h : HalperinCDGA s m) :
    cdgaMul (cdgaMul f g) h = cdgaMul f (cdgaMul g h) := by
  conv_lhs => rw [cdga_decomp f]
  conv_rhs => rw [cdga_decomp f]
  simp only [cdgaMul_sum_left, cdgaMul_smul_left]
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  conv_lhs => rw [cdga_decomp g]
  conv_rhs => rw [cdga_decomp g]
  simp only [cdgaMul_sum_right, cdgaMul_sum_left, cdgaMul_smul_right, cdgaMul_smul_left]
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  conv_lhs => rw [cdga_decomp h]
  conv_rhs => rw [cdga_decomp h]
  simp only [cdgaMul_sum_right, cdgaMul_smul_right]
  refine Finset.sum_congr rfl fun C _ => ?_
  congr 1
  exact cdgaMul_monomial_assoc A B C

/-- Bilinear `ℚ`-linear exterior product map on `HalperinCDGA s m`. -/
def cdgaLeftMul (s m : ℕ) (x : HalperinCDGA s m) : HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m where
  toFun y := cdgaMul x y
  map_add' := cdgaMul_add_right x
  map_smul' r y := cdgaMul_smul_right r x y

theorem cdgaMul_singleton_anticomm {s m : ℕ} (a b : GenIdx s m) :
    cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m {b}) =
      -cdgaMul (cdgaMonomial s m {b}) (cdgaMonomial s m {a}) := by
  by_cases hab : a = b
  · subst hab
    simp [cdgaMul_monomial]
  · have hd1 : Disjoint ({a} : Finset (GenIdx s m)) {b} :=
      Finset.disjoint_singleton.mpr hab
    have hd2 : Disjoint ({b} : Finset (GenIdx s m)) {a} := hd1.symm
    simp only [cdgaMul_monomial, hd1, hd2, ↓reduceIte, Finset.union_comm {b} {a}]
    have hsum : invCount ({a} : Finset (GenIdx s m)) {b} + invCount {b} {a} = 1 := by
      simpa using invCount_comm_sum hd1
    have hsign : koszulSign ({a} : Finset (GenIdx s m)) {b} = -koszulSign {b} {a} := by
      unfold koszulSign
      have h1 : invCount ({a} : Finset (GenIdx s m)) {b} = 1 - invCount {b} {a} := by omega
      have hle : invCount ({b} : Finset (GenIdx s m)) {a} ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
      · rw [h0] at h1 ⊢; norm_num [h1]
      · rw [h1'] at h1 ⊢; norm_num [h1]
    rw [hsign, neg_smul]

theorem cdgaMul_singleton_cyclic {s m : ℕ} (a b c : GenIdx s m) :
    cdgaMul (cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m {b})) (cdgaMonomial s m {c}) =
      cdgaMul (cdgaMul (cdgaMonomial s m {b}) (cdgaMonomial s m {c})) (cdgaMonomial s m {a}) := by
  calc cdgaMul (cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m {b})) (cdgaMonomial s m {c})
      = cdgaMul (-cdgaMul (cdgaMonomial s m {b}) (cdgaMonomial s m {a})) (cdgaMonomial s m {c}) := by
          rw [cdgaMul_singleton_anticomm a b]
    _ = -cdgaMul (cdgaMonomial s m {b}) (cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m {c})) := by
          have h1 : -cdgaMul (cdgaMonomial s m {b}) (cdgaMonomial s m {a}) =
              (-1 : ℚ) • cdgaMul (cdgaMonomial s m {b}) (cdgaMonomial s m {a}) := by simp
          rw [h1, cdgaMul_smul_left, cdgaMul_assoc]; simp
    _ = -cdgaMul (cdgaMonomial s m {b}) (-cdgaMul (cdgaMonomial s m {c}) (cdgaMonomial s m {a})) := by
          rw [cdgaMul_singleton_anticomm a c]
    _ = cdgaMul (cdgaMul (cdgaMonomial s m {b}) (cdgaMonomial s m {c})) (cdgaMonomial s m {a}) := by
          have h2 : -cdgaMul (cdgaMonomial s m {c}) (cdgaMonomial s m {a}) =
              (-1 : ℚ) • cdgaMul (cdgaMonomial s m {c}) (cdgaMonomial s m {a}) := by simp
          rw [h2, cdgaMul_smul_right, ← cdgaMul_assoc]; simp


/-! ## Section 3: Cohomological Grading, Word-Length Filtration, and Simply Connectivity -/

/-- Cohomological degree `∑_{i ∈ S} genCohomDeg i` of an exterior monomial `e_S`. -/
noncomputable def monomCohomDeg (s m : ℕ) (S : Finset (GenIdx s m)) : ℕ :=
  ∑ i ∈ S, genCohomDeg s m i

@[simp] theorem monomCohomDeg_empty (s m : ℕ) : monomCohomDeg s m ∅ = 0 := by
  simp [monomCohomDeg]

@[simp] theorem monomCohomDeg_singleton (s m : ℕ) (i : GenIdx s m) :
    monomCohomDeg s m {i} = genCohomDeg s m i := by
  simp [monomCohomDeg]

theorem monomCohomDeg_union {s m : ℕ} {A B : Finset (GenIdx s m)} (hAB : Disjoint A B) :
    monomCohomDeg s m (A ∪ B) = monomCohomDeg s m A + monomCohomDeg s m B :=
  Finset.sum_union hAB

theorem neg_one_pow_monomCohomDeg (s m : ℕ) (S : Finset (GenIdx s m)) :
    (-1 : ℚ) ^ monomCohomDeg s m S = (-1 : ℚ) ^ S.card := by
  refine Finset.induction_on S (by simp) fun i T hi ih => ?_
  have hd : Disjoint ({i} : Finset (GenIdx s m)) T := Finset.disjoint_singleton_left.mpr hi
  rw [← Finset.singleton_union, monomCohomDeg_union hd, Finset.card_union_of_disjoint hd,
    Finset.card_singleton, pow_add, pow_add, ih, monomCohomDeg_singleton]
  unfold genCohomDeg
  rw [pow_add, pow_mul]
  norm_num

/-- Cohomological degree-`k` subspace `C^k ⊆ HalperinCDGA s m`. -/
noncomputable def cdgaDegSubmodule (s m : ℕ) (k : ℕ) : Submodule ℚ (HalperinCDGA s m) where
  carrier := { f | ∀ S : Finset (GenIdx s m), monomCohomDeg s m S ≠ k → f S = 0 }
  add_mem' {f g} hf hg S hS := by simp [hf S hS, hg S hS]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf S hS := by simp [hf S hS]

/-- Canonical projection `projCohomDeg s m k : C →ₗ[ℚ] C` onto `C^k`. -/
noncomputable def projCohomDeg (s m : ℕ) (k : ℕ) :
    HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m where
  toFun f S := if monomCohomDeg s m S = k then f S else 0
  map_add' f g := by ext S; by_cases h : monomCohomDeg s m S = k <;> simp [h]
  map_smul' r f := by ext S; by_cases h : monomCohomDeg s m S = k <;> simp [h]

theorem projCohomDeg_mem (s m k : ℕ) (f : HalperinCDGA s m) :
    projCohomDeg s m k f ∈ cdgaDegSubmodule s m k := by
  intro S hS; simp [projCohomDeg, hS]

theorem projCohomDeg_eq_self_of_mem {s m k : ℕ} {f : HalperinCDGA s m}
    (hf : f ∈ cdgaDegSubmodule s m k) :
    projCohomDeg s m k f = f := by
  ext S
  by_cases h : monomCohomDeg s m S = k
  · simp [projCohomDeg, h]
  · simp [projCohomDeg, h, hf S h]

theorem cdgaMonomial_mem_deg (s m : ℕ) (S : Finset (GenIdx s m)) :
    cdgaMonomial s m S ∈ cdgaDegSubmodule s m (monomCohomDeg s m S) := by
  intro T hT
  have hne : T ≠ S := fun h => hT (h ▸ rfl)
  exact Pi.single_eq_of_ne hne 1

/-- Simply connectivity of `HalperinCDGA s m`: `C^0 = ℚ • 1`, `C^1 = ⊥`, and `C^2 = ⊥`. -/
theorem cdgaDeg_simply_connected (s m : ℕ) :
    cdgaDegSubmodule s m 0 = Submodule.span ℚ {cdgaMonomial s m ∅} ∧
    cdgaDegSubmodule s m 1 = ⊥ ∧
    cdgaDegSubmodule s m 2 = ⊥ := by
  have hge3 : ∀ {S : Finset (GenIdx s m)}, S ≠ ∅ → 3 ≤ monomCohomDeg s m S := by
    intro S hS
    rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨i, hi⟩
    have hle1 : genCohomDeg s m i ≤ ∑ j ∈ S, genCohomDeg s m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
    exact le_trans (genCohomDeg_ge_three s m i) hle1
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · intro f hf
      rw [Submodule.mem_span_singleton]
      refine ⟨f ∅, ?_⟩
      ext S
      by_cases hS : S = ∅
      · subst hS; simp [cdgaMonomial]
      · have hpos : monomCohomDeg s m S ≠ 0 := by have := hge3 hS; omega
        simp [cdgaMonomial, Pi.single_eq_of_ne hS, hf S hpos]
    · rw [Submodule.span_singleton_le_iff_mem]
      simpa using cdgaMonomial_mem_deg s m ∅
  · rw [eq_bot_iff]
    intro f hf; ext S
    by_cases hS : S = ∅
    · subst hS; exact hf ∅ (by simp)
    · exact hf S (by have := hge3 hS; omega)
  · rw [eq_bot_iff]
    intro f hf; ext S
    by_cases hS : S = ∅
    · subst hS; exact hf ∅ (by simp)
    · exact hf S (by have := hge3 hS; omega)

theorem cdgaMul_mem_deg {s m p q : ℕ} {x y : HalperinCDGA s m}
    (hx : x ∈ cdgaDegSubmodule s m p) (hy : y ∈ cdgaDegSubmodule s m q) :
    cdgaMul x y ∈ cdgaDegSubmodule s m (p + q) := by
  intro U hU
  unfold cdgaMul
  apply Finset.sum_eq_zero
  intro S hS
  have hsub : S ⊆ U := Finset.mem_powerset.mp hS
  have hd : Disjoint S (U \ S) := Finset.disjoint_sdiff
  have hun : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset hsub
  have hdeg : monomCohomDeg s m S + monomCohomDeg s m (U \ S) = monomCohomDeg s m U := by
    rw [← monomCohomDeg_union hd, hun]
  by_cases hSp : monomCohomDeg s m S = p
  · have hq_ne : monomCohomDeg s m (U \ S) ≠ q := by omega
    rw [hy (U \ S) hq_ne]; ring
  · rw [hx S hSp]; ring

/-- Graded commutativity of `HalperinCDGA s m`: `x * y = (-1)^(p * q) • (y * x)` for `x ∈ C^p, y ∈ C^q`. -/
theorem cdgaMul_graded_comm {s m p q : ℕ} {x y : HalperinCDGA s m}
    (hx : x ∈ cdgaDegSubmodule s m p) (hy : y ∈ cdgaDegSubmodule s m q) :
    cdgaMul x y = ((-1 : ℚ) ^ (p * q)) • cdgaMul y x := by
  have hx_sum : x = ∑ A ∈ (Finset.univ : Finset (Finset (GenIdx s m))).filter
      (fun A => monomCohomDeg s m A = p), x A • cdgaMonomial s m A := by
    ext U
    simp only [Finset.sum_apply, Pi.smul_apply, cdgaMonomial, smul_eq_mul]
    by_cases hU : monomCohomDeg s m U = p
    · rw [Finset.sum_eq_single U]
      · simp
      · intro A _ hAU; rw [Pi.single_eq_of_ne (Ne.symm hAU), mul_zero]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩) hnot
    · rw [hx U hU]
      symm
      apply Finset.sum_eq_zero
      intro A hA
      have hAU : U ≠ A := fun h => hU (h ▸ (Finset.mem_filter.mp hA).2)
      rw [Pi.single_eq_of_ne hAU, mul_zero]
  have hy_sum : y = ∑ B ∈ (Finset.univ : Finset (Finset (GenIdx s m))).filter
      (fun B => monomCohomDeg s m B = q), y B • cdgaMonomial s m B := by
    ext U
    simp only [Finset.sum_apply, Pi.smul_apply, cdgaMonomial, smul_eq_mul]
    by_cases hU : monomCohomDeg s m U = q
    · rw [Finset.sum_eq_single U]
      · simp
      · intro B _ hBU; rw [Pi.single_eq_of_ne (Ne.symm hBU), mul_zero]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩) hnot
    · rw [hy U hU]
      symm
      apply Finset.sum_eq_zero
      intro B hB
      have hBU : U ≠ B := fun h => hU (h ▸ (Finset.mem_filter.mp hB).2)
      rw [Pi.single_eq_of_ne hBU, mul_zero]
  conv_lhs => rw [hx_sum]
  conv_rhs => rw [hy_sum]
  simp only [cdgaMul_sum_left, cdgaMul_smul_left, Finset.smul_sum]
  conv_lhs =>
    arg 2
    ext A
    rw [hy_sum]
  conv_rhs =>
    arg 2
    ext B
    rw [hx_sum]
  simp only [cdgaMul_sum_right, cdgaMul_smul_right, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
  have hpA : monomCohomDeg s m A = p := (Finset.mem_filter.mp hA).2
  have hqB : monomCohomDeg s m B = q := (Finset.mem_filter.mp hB).2
  by_cases hAB : Disjoint A B
  · have hBA : Disjoint B A := hAB.symm
    simp only [cdgaMul_monomial, hAB, hBA, ↓reduceIte, Finset.union_comm B A, smul_smul]
    congr 1
    have hsign_prod : koszulSign A B * koszulSign B A = (-1 : ℚ) ^ (p * q) := by
      unfold koszulSign
      rw [← pow_add, invCount_comm_sum hAB, pow_mul, ← neg_one_pow_monomCohomDeg s m A,
        hpA, ← pow_mul, mul_comm p B.card, pow_mul, ← neg_one_pow_monomCohomDeg s m B,
        hqB, ← pow_mul, mul_comm q p]
    have hks_sq : koszulSign B A * koszulSign B A = 1 := by
      unfold koszulSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc x A * (y B * koszulSign A B)
        = x A * y B * (koszulSign A B * (koszulSign B A * koszulSign B A)) := by
            rw [hks_sq]; ring
      _ = x A * y B * ((koszulSign A B * koszulSign B A) * koszulSign B A) := by ring
      _ = (-1 : ℚ) ^ (p * q) * (y B * (x A * koszulSign B A)) := by
            rw [hsign_prod]; ring
  · have hBA : ¬Disjoint B A := fun h => hAB h.symm
    simp [cdgaMul_monomial, hAB, hBA]

theorem cdgaMul_comm_of_even {s m p : ℕ} (hp : Even p) {x : HalperinCDGA s m}
    (hx : x ∈ cdgaDegSubmodule s m p) (y : HalperinCDGA s m) :
    cdgaMul x y = cdgaMul y x := by
  rcases hp with ⟨r, rfl⟩
  have hy_decomp : y = ∑ B : Finset (GenIdx s m), y B • cdgaMonomial s m B := cdga_decomp y
  conv_lhs => rw [hy_decomp]
  conv_rhs => rw [hy_decomp]
  simp only [cdgaMul_sum_left, cdgaMul_sum_right, cdgaMul_smul_left, cdgaMul_smul_right]
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  rw [cdgaMul_graded_comm hx (cdgaMonomial_mem_deg s m B)]
  have h1 : (-1 : ℚ) ^ ((r + r) * monomCohomDeg s m B) = 1 := by
    rw [← two_mul, mul_assoc, pow_mul]; norm_num
  rw [h1, one_smul]

/-- Word-length filtration `F^p C = span { e_S | p ≤ |S| }` (`F^1 C = C^+`, `F^p C = (C^+)^p`). -/
def wordFiltration (s m : ℕ) (p : ℕ) : Submodule ℚ (HalperinCDGA s m) where
  carrier := { f | ∀ S : Finset (GenIdx s m), S.card < p → f S = 0 }
  add_mem' {f g} hf hg S hS := by simp [hf S hS, hg S hS]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf S hS := by simp [hf S hS]

theorem wordFiltration_antitone (s m : ℕ) {p q : ℕ} (hpq : p ≤ q) :
    wordFiltration s m q ≤ wordFiltration s m p :=
  fun _ hf S hS => hf S (lt_of_lt_of_le hS hpq)

theorem cdgaMul_mem_wordFiltration {s m p q : ℕ} {x y : HalperinCDGA s m}
    (hx : x ∈ wordFiltration s m p) (hy : y ∈ wordFiltration s m q) :
    cdgaMul x y ∈ wordFiltration s m (p + q) := by
  intro U hU
  unfold cdgaMul
  apply Finset.sum_eq_zero
  intro S hS
  have hsub : S ⊆ U := Finset.mem_powerset.mp hS
  have hcard : S.card + (U \ S).card = U.card :=
    Finset.card_sdiff_add_card_eq_card hsub |>.symm |> fun h => by omega
  by_cases hSp : S.card < p
  · rw [hx S hSp]; ring
  · have hq : (U \ S).card < q := by omega
    rw [hy (U \ S) hq]; ring


/-! ## Section 4: Interior Contraction, Chevalley–Eilenberg Differential, `d² = 0`, and Poincaré Trace -/

/-- Interior contraction `ι_j` by standard basis vector `b_j` of `HalperinLie s m`. -/
def cdgaContract (s m : ℕ) (j : GenIdx s m) : HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m where
  toFun f T := if j ∈ T then 0 else koszulSign {j} T * f (insert j T)
  map_add' f g := by ext T; by_cases h : j ∈ T <;> simp [h, mul_add]
  map_smul' r f := by ext T; by_cases h : j ∈ T <;> simp [h]; ring

theorem cdgaContract_monomial (s m : ℕ) (j : GenIdx s m) (S : Finset (GenIdx s m)) :
    cdgaContract s m j (cdgaMonomial s m S) =
      if j ∈ S then koszulSign {j} (S.erase j) • cdgaMonomial s m (S.erase j) else 0 := by
  ext T
  unfold cdgaContract cdgaMonomial
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hjS : j ∈ S
  · simp only [hjS, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    by_cases hjT : j ∈ T
    · have hne : T ≠ S.erase j := by
        intro h; subst h; exact (Finset.mem_erase.mp hjT).1 rfl
      simp [hjT, Pi.single_eq_of_ne hne]
    · simp only [hjT, ↓reduceIte]
      by_cases hTS : T = S.erase j
      · subst hTS
        rw [Finset.insert_erase hjS]
        simp
      · have hne : insert j T ≠ S := by
          intro hEq
          apply hTS
          rw [← hEq, Finset.erase_insert hjT]
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hTS, mul_zero, mul_zero]
  · simp only [hjS, ↓reduceIte, Pi.zero_apply]
    by_cases hjT : j ∈ T
    · simp [hjT]
    · have hne : insert j T ≠ S := fun h => hjS (h ▸ Finset.mem_insert_self j T)
      simp [hjT, Pi.single_eq_of_ne hne]

theorem cdgaContract_mem_wordFiltration {s m p : ℕ} (j : GenIdx s m) {x : HalperinCDGA s m}
    (hx : x ∈ wordFiltration s m (p + 1)) :
    cdgaContract s m j x ∈ wordFiltration s m p := by
  intro T hT
  unfold cdgaContract
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hjT : j ∈ T
  · simp [hjT]
  · have hcard : (insert j T).card < p + 1 := by
      rw [Finset.card_insert_of_notMem hjT]; omega
    simp [hjT, hx (insert j T) hcard]

/-- Odd graded derivation law for `cdgaContract s m j` on exterior monomials. -/
theorem cdgaContract_mul_monomial (s m : ℕ) (j : GenIdx s m)
    (A B : Finset (GenIdx s m)) :
    cdgaContract s m j (cdgaMul (cdgaMonomial s m A) (cdgaMonomial s m B)) =
      cdgaMul (cdgaContract s m j (cdgaMonomial s m A)) (cdgaMonomial s m B) +
        ((-1 : ℚ) ^ A.card) •
          cdgaMul (cdgaMonomial s m A) (cdgaContract s m j (cdgaMonomial s m B)) := by
  have hks_sq : ∀ U V : Finset (GenIdx s m), koszulSign U V * koszulSign U V = 1 := by
    intro U V; unfold koszulSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  by_cases hAB : Disjoint A B
  · simp only [cdgaMul_monomial, hAB, ↓reduceIte, map_smul, cdgaContract_monomial]
    by_cases hjA : j ∈ A
    · have hjB : j ∉ B := Finset.disjoint_left.mp hAB hjA
      have hjAB : j ∈ A ∪ B := Finset.mem_union_left B hjA
      have herase_un : (A ∪ B).erase j = A.erase j ∪ B := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, hxA | hxB⟩
          · exact Or.inl ⟨hne, hxA⟩
          · exact Or.inr hxB
        · rintro (⟨hne, hxA⟩ | hxB)
          · exact ⟨hne, Or.inl hxA⟩
          · exact ⟨fun h => hjB (h ▸ hxB), Or.inr hxB⟩
      have hd_er : Disjoint (A.erase j) B := Disjoint.mono_left (Finset.erase_subset j A) hAB
      simp only [hjAB, hjA, hjB, ↓reduceIte, cdgaMul_smul_left,
        cdgaMul_zero_right, smul_zero, add_zero, cdgaMul_monomial, hd_er, herase_un, smul_smul]
      congr 1
      have hA_un : A = {j} ∪ A.erase j := by
        rw [Finset.singleton_union, Finset.insert_erase hjA]
      have hd_jA : Disjoint ({j} : Finset (GenIdx s m)) (A.erase j) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j A)
      have hinv1 : invCount A B = invCount {j} B + invCount (A.erase j) B := by
        conv_lhs => rw [hA_un]
        exact invCount_union_left hd_jA B
      have hinv2 : invCount {j} (A.erase j ∪ B) =
          invCount {j} (A.erase j) + invCount {j} B := invCount_union_right {j} hd_er
      unfold koszulSign
      rw [← pow_add, ← pow_add, hinv1, hinv2]
      have hexp : invCount {j} B + invCount (A.erase j) B +
          (invCount {j} (A.erase j) + invCount {j} B) =
          2 * invCount {j} B + (invCount {j} (A.erase j) + invCount (A.erase j) B) := by ring
      rw [hexp, pow_add, pow_mul]
      norm_num
    · by_cases hjB : j ∈ B
      · have hjAB : j ∈ A ∪ B := Finset.mem_union_right A hjB
        have herase_un : (A ∪ B).erase j = A ∪ B.erase j := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨hne, hxA | hxB⟩
            · exact Or.inl hxA
            · exact Or.inr ⟨hne, hxB⟩
          · rintro (hxA | ⟨hne, hxB⟩)
            · exact ⟨fun h => hjA (h ▸ hxA), Or.inl hxA⟩
            · exact ⟨hne, Or.inr hxB⟩
        have hd_er : Disjoint A (B.erase j) := Disjoint.mono_right (Finset.erase_subset j B) hAB
        simp only [hjAB, hjA, hjB, ↓reduceIte, cdgaMul_zero_left,
          zero_add, cdgaMul_smul_right, cdgaMul_monomial, hd_er, herase_un, smul_smul]
        congr 1
        have hB_un : B = {j} ∪ B.erase j := by
          rw [Finset.singleton_union, Finset.insert_erase hjB]
        have hd_jB : Disjoint ({j} : Finset (GenIdx s m)) (B.erase j) :=
          Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j B)
        have hd_Aj : Disjoint A ({j} : Finset (GenIdx s m)) :=
          Finset.disjoint_singleton_right.mpr hjA
        have hinv1 : invCount A B = invCount A {j} + invCount A (B.erase j) := by
          conv_lhs => rw [hB_un]
          exact invCount_union_right A hd_jB
        have hinv2 : invCount {j} (A ∪ B.erase j) =
            invCount {j} A + invCount {j} (B.erase j) := invCount_union_right {j} hd_er
        have hcomm : invCount A {j} + invCount {j} A = A.card := by
          simpa using invCount_comm_sum hd_Aj
        unfold koszulSign
        rw [← pow_add, ← pow_add, ← pow_add, hinv1, hinv2]
        have hexp : invCount A {j} + invCount A (B.erase j) +
            (invCount {j} A + invCount {j} (B.erase j)) =
            (invCount A {j} + invCount {j} A) +
              (invCount {j} (B.erase j) + invCount A (B.erase j)) := by ring
        rw [hexp, hcomm]
      · have hjAB : j ∉ A ∪ B := by
          rw [Finset.mem_union]; rintro (h | h) <;> [exact hjA h; exact hjB h]
        simp [hjAB, hjA, hjB, cdgaMul_zero_left, cdgaMul_zero_right]
  · simp only [cdgaMul_monomial, hAB, ↓reduceIte, map_zero, cdgaContract_monomial]
    by_cases hjA : j ∈ A
    · by_cases hjB : j ∈ B
      · simp only [hjA, hjB, ↓reduceIte, cdgaMul_smul_left, cdgaMul_smul_right]
        by_cases hd_er : Disjoint (A.erase j) (B.erase j)
        · have hd1 : Disjoint (A.erase j) B := by
            rw [Finset.disjoint_left]
            intro x hxA hxB
            have hne : x ≠ j := (Finset.mem_erase.mp hxA).1
            exact Finset.disjoint_left.mp hd_er hxA (Finset.mem_erase.mpr ⟨hne, hxB⟩)
          have hd2 : Disjoint A (B.erase j) := by
            rw [Finset.disjoint_left]
            intro x hxA hxB
            have hne : x ≠ j := (Finset.mem_erase.mp hxB).1
            exact Finset.disjoint_left.mp hd_er (Finset.mem_erase.mpr ⟨hne, hxA⟩) hxB
          have hun_eq : A.erase j ∪ B = A ∪ B.erase j := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]
            by_cases hxj : x = j
            · subst hxj; simp [hjA, hjB]
            · simp [hxj]
          simp only [cdgaMul_monomial, hd1, hd2, ↓reduceIte, hun_eq, smul_smul, ← add_smul]
          suffices hzero :
              koszulSign {j} (A.erase j) * koszulSign (A.erase j) B +
                (-1 : ℚ) ^ A.card * (koszulSign {j} (B.erase j) * koszulSign A (B.erase j)) = 0 by
            rw [hzero, zero_smul]
          have hA_un : A = {j} ∪ A.erase j := by
            rw [Finset.singleton_union, Finset.insert_erase hjA]
          have hB_un : B = {j} ∪ B.erase j := by
            rw [Finset.singleton_union, Finset.insert_erase hjB]
          have hd_jA : Disjoint ({j} : Finset (GenIdx s m)) (A.erase j) :=
            Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j A)
          have hd_jB : Disjoint ({j} : Finset (GenIdx s m)) (B.erase j) :=
            Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j B)
          have hinvB : invCount (A.erase j) B =
              invCount (A.erase j) {j} + invCount (A.erase j) (B.erase j) := by
            conv_lhs => rw [hB_un]
            exact invCount_union_right (A.erase j) hd_jB
          have hinvA : invCount A (B.erase j) =
              invCount {j} (B.erase j) + invCount (A.erase j) (B.erase j) := by
            conv_lhs => rw [hA_un]
            exact invCount_union_left hd_jA (B.erase j)
          have hcommA : invCount {j} (A.erase j) + invCount (A.erase j) {j} = (A.erase j).card := by
            simpa using invCount_comm_sum hd_jA
          have hcardA : A.card = (A.erase j).card + 1 :=
            (Finset.card_erase_add_one hjA).symm
          unfold koszulSign
          rw [← pow_add, ← pow_add, ← pow_add, hinvB, hinvA, hcardA]
          have hexp1 : invCount {j} (A.erase j) +
              (invCount (A.erase j) {j} + invCount (A.erase j) (B.erase j)) =
              (A.erase j).card + invCount (A.erase j) (B.erase j) := by omega
          have hexp2 : (A.erase j).card + 1 +
              (invCount {j} (B.erase j) +
                (invCount {j} (B.erase j) + invCount (A.erase j) (B.erase j))) =
              2 * invCount {j} (B.erase j) + 1 +
                ((A.erase j).card + invCount (A.erase j) (B.erase j)) := by ring
          let E := (A.erase j).card + invCount (A.erase j) (B.erase j)
          change (-1 : ℚ) ^ _ + (-1 : ℚ) ^ _ = 0
          rw [hexp1, hexp2]
          change (-1 : ℚ) ^ E + (-1 : ℚ) ^ ((2 * invCount {j} (B.erase j) + 1) + E) = 0
          rw [pow_add (-1 : ℚ) _ E, pow_add (-1 : ℚ) _ 1, pow_mul]
          norm_num
        · have hnd1 : ¬Disjoint (A.erase j) B :=
            fun h => hd_er (Disjoint.mono_right (Finset.erase_subset j B) h)
          have hnd2 : ¬Disjoint A (B.erase j) :=
            fun h => hd_er (Disjoint.mono_left (Finset.erase_subset j A) h)
          simp [cdgaMul_monomial, hnd1, hnd2]
      · have hnd1 : ¬Disjoint (A.erase j) B := by
          intro h
          apply hAB
          rw [Finset.disjoint_left]
          intro x hxA hxB
          have hne : x ≠ j := fun hEq => hjB (hEq ▸ hxB)
          exact Finset.disjoint_left.mp h (Finset.mem_erase.mpr ⟨hne, hxA⟩) hxB
        simp [hjA, hjB, cdgaMul_smul_left, cdgaMul_zero_right, cdgaMul_monomial, hnd1]
    · by_cases hjB : j ∈ B
      · have hnd2 : ¬Disjoint A (B.erase j) := by
          intro h
          apply hAB
          rw [Finset.disjoint_left]
          intro x hxA hxB
          have hne : x ≠ j := fun hEq => hjA (hEq ▸ hxA)
          exact Finset.disjoint_left.mp h hxA (Finset.mem_erase.mpr ⟨hne, hxB⟩)
        simp [hjA, hjB, cdgaMul_zero_left, cdgaMul_smul_right, cdgaMul_monomial, hnd2]
      · simp [hjA, hjB, cdgaMul_zero_left, cdgaMul_zero_right]

theorem cdgaContract_mul {s m p : ℕ} (j : GenIdx s m) {x : HalperinCDGA s m}
    (hx : x ∈ cdgaDegSubmodule s m p) (y : HalperinCDGA s m) :
    cdgaContract s m j (cdgaMul x y) =
      cdgaMul (cdgaContract s m j x) y +
        ((-1 : ℚ) ^ p) • cdgaMul x (cdgaContract s m j y) := by
  have hx_sum : x = ∑ A ∈ (Finset.univ : Finset (Finset (GenIdx s m))).filter
      (fun A => monomCohomDeg s m A = p), x A • cdgaMonomial s m A := by
    ext U
    simp only [Finset.sum_apply, Pi.smul_apply, cdgaMonomial, smul_eq_mul]
    by_cases hU : monomCohomDeg s m U = p
    · rw [Finset.sum_eq_single U]
      · simp
      · intro A _ hAU; rw [Pi.single_eq_of_ne (Ne.symm hAU), mul_zero]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩) hnot
    · rw [hx U hU]
      symm
      apply Finset.sum_eq_zero
      intro A hA
      have hAU : U ≠ A := fun h => hU (h ▸ (Finset.mem_filter.mp hA).2)
      rw [Pi.single_eq_of_ne hAU, mul_zero]
  conv_lhs => rw [hx_sum, cdga_decomp y]
  conv_rhs => rw [hx_sum, cdga_decomp y]
  simp only [cdgaMul_sum_left, cdgaMul_sum_right, cdgaMul_smul_left, cdgaMul_smul_right,
    map_sum, map_smul, Finset.smul_sum]
  conv_rhs =>
    arg 1
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hpA : (-1 : ℚ) ^ p = (-1 : ℚ) ^ A.card := by
    rw [← (Finset.mem_filter.mp hA).2, neg_one_pow_monomCohomDeg]
  rw [cdgaContract_mul_monomial, hpA, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul, smul_smul]
  congr 1; congr 1; ring

/-- Structure constant `c_{a, b}^k = (lieStdBasis s m).repr ⁅b_a, b_b⁆ k` of `HalperinLie s m`. -/
noncomputable def structConst (s m : ℕ) (a b k : GenIdx s m) : ℚ :=
  (lieStdBasis s m).repr ⁅lieStdBasis s m a, lieStdBasis s m b⁆ k

theorem structConst_swap (s m : ℕ) (a b k : GenIdx s m) :
    structConst s m b a k = -structConst s m a b k := by
  unfold structConst
  rw [← lie_skew (lieStdBasis s m b) (lieStdBasis s m a), map_neg, Finsupp.coe_neg, Pi.neg_apply]

theorem structConst_self (s m : ℕ) (a k : GenIdx s m) :
    structConst s m a a k = 0 := by
  unfold structConst; simp

/-- Quadratic Chevalley–Eilenberg image `ω_k = d(e_{k}) = -(1/2) ∑_{a, b} c_{a,b}^k (e_{a} ∧ e_{b})`. -/
noncomputable def genQuadDiff (s m : ℕ) (k : GenIdx s m) : HalperinCDGA s m :=
  (-(1 / 2 : ℚ)) •
    ∑ a : GenIdx s m, ∑ b : GenIdx s m,
      structConst s m a b k • cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m {b})

theorem genQuadDiff_mem_deg (s m : ℕ) (k : GenIdx s m) :
    genQuadDiff s m k ∈ cdgaDegSubmodule s m (genCohomDeg s m k + 1) := by
  unfold genQuadDiff
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
  by_cases hc : structConst s m a b k = 0
  · rw [hc, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    have hw := lieStdBasis_bracket_weight hc
    have hdeg_eq : monomCohomDeg s m {a} + monomCohomDeg s m {b} = genCohomDeg s m k + 1 := by
      simp only [monomCohomDeg_singleton, genCohomDeg]
      omega
    rw [← hdeg_eq]
    exact cdgaMul_mem_deg (cdgaMonomial_mem_deg s m {a}) (cdgaMonomial_mem_deg s m {b})

theorem even_genCohomDeg_add_one (s m : ℕ) (k : GenIdx s m) :
    Even (genCohomDeg s m k + 1) := by
  unfold genCohomDeg
  exact ⟨genWeight s m k + 1, by ring⟩

theorem genQuadDiff_comm (s m : ℕ) (k : GenIdx s m) (y : HalperinCDGA s m) :
    cdgaMul (genQuadDiff s m k) y = cdgaMul y (genQuadDiff s m k) :=
  cdgaMul_comm_of_even (even_genCohomDeg_add_one s m k) (genQuadDiff_mem_deg s m k) y

theorem genQuadDiff_mem_wordFiltration_two (s m : ℕ) (k : GenIdx s m) :
    genQuadDiff s m k ∈ wordFiltration s m 2 := by
  unfold genQuadDiff
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
  refine Submodule.smul_mem _ _ ?_
  have h1 : ∀ i : GenIdx s m, cdgaMonomial s m {i} ∈ wordFiltration s m 1 := by
    intro i S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hSe
    exact Pi.single_eq_of_ne (by simp) 1
  exact cdgaMul_mem_wordFiltration (h1 a) (h1 b)

/-- Chevalley–Eilenberg differential `cdgaDiff s m : C →ₗ[ℚ] C` of degree `+1`. -/
noncomputable def cdgaDiff (s m : ℕ) : HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m :=
  ∑ k : GenIdx s m, (cdgaLeftMul s m (genQuadDiff s m k)).comp (cdgaContract s m k)

theorem cdgaDiff_apply (s m : ℕ) (x : HalperinCDGA s m) :
    cdgaDiff s m x = ∑ k : GenIdx s m, cdgaMul (genQuadDiff s m k) (cdgaContract s m k x) := by
  unfold cdgaDiff
  simp [LinearMap.sum_apply, cdgaLeftMul]

@[simp] theorem cdgaDiff_one (s m : ℕ) : cdgaDiff s m (cdgaMonomial s m ∅) = 0 := by
  rw [cdgaDiff_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [cdgaContract_monomial]
  simp [cdgaMul_zero_right]

@[simp] theorem cdgaDiff_singleton (s m : ℕ) (k : GenIdx s m) :
    cdgaDiff s m (cdgaMonomial s m {k}) = genQuadDiff s m k := by
  rw [cdgaDiff_apply, Finset.sum_eq_single k]
  · rw [cdgaContract_monomial]
    simp [cdgaMul_one_right]
  · intro j _ hjk
    have hnot : j ∉ ({k} : Finset (GenIdx s m)) := Finset.notMem_singleton.mpr hjk
    simp [cdgaContract_monomial, hnot, cdgaMul_zero_right]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- **Graded Leibniz rule** for `cdgaDiff s m`:
`d(x ∧ y) = (dx) ∧ y + (-1)^p • (x ∧ dy)` for `x ∈ C^p` and `y ∈ C`. -/
theorem cdgaDiff_mul {s m p : ℕ} {x : HalperinCDGA s m}
    (hx : x ∈ cdgaDegSubmodule s m p) (y : HalperinCDGA s m) :
    cdgaDiff s m (cdgaMul x y) =
      cdgaMul (cdgaDiff s m x) y + ((-1 : ℚ) ^ p) • cdgaMul x (cdgaDiff s m y) := by
  simp only [cdgaDiff_apply, cdgaMul_sum_left, cdgaMul_sum_right, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cdgaContract_mul k hx y, cdgaMul_add_right, ← cdgaMul_assoc, cdgaMul_smul_right]
  congr 2
  rw [← cdgaMul_assoc, genQuadDiff_comm s m k x, cdgaMul_assoc]

/-- `cdgaDiff s m` raises cohomological degree by `+1`: `d(C^p) ⊆ C^(p + 1)`. -/
theorem cdgaDiff_mem_deg {s m p : ℕ} {x : HalperinCDGA s m}
    (hx : x ∈ cdgaDegSubmodule s m p) :
    cdgaDiff s m x ∈ cdgaDegSubmodule s m (p + 1) := by
  have hx_sum : x = ∑ A ∈ (Finset.univ : Finset (Finset (GenIdx s m))).filter
      (fun A => monomCohomDeg s m A = p), x A • cdgaMonomial s m A := by
    ext U
    simp only [Finset.sum_apply, Pi.smul_apply, cdgaMonomial, smul_eq_mul]
    by_cases hU : monomCohomDeg s m U = p
    · rw [Finset.sum_eq_single U]
      · simp
      · intro A _ hAU; rw [Pi.single_eq_of_ne (Ne.symm hAU), mul_zero]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩) hnot
    · rw [hx U hU]
      symm
      apply Finset.sum_eq_zero
      intro A hA
      have hAU : U ≠ A := fun h => hU (h ▸ (Finset.mem_filter.mp hA).2)
      rw [Pi.single_eq_of_ne hAU, mul_zero]
  rw [hx_sum, map_sum]
  refine Submodule.sum_mem _ fun A hA => ?_
  rw [map_smul, cdgaDiff_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
  rw [cdgaContract_monomial]
  by_cases hjk : k ∈ A
  · simp only [hjk, ↓reduceIte, cdgaMul_smul_right]
    refine Submodule.smul_mem _ _ ?_
    have hpA : monomCohomDeg s m A = p := (Finset.mem_filter.mp hA).2
    have hsplit : monomCohomDeg s m A = genCohomDeg s m k + monomCohomDeg s m (A.erase k) := by
      unfold monomCohomDeg
      conv_lhs => rw [← Finset.insert_erase hjk]
      rw [Finset.sum_insert (Finset.notMem_erase k A)]
    have hdeg_eq : (genCohomDeg s m k + 1) + monomCohomDeg s m (A.erase k) = p + 1 := by omega
    rw [← hdeg_eq]
    exact cdgaMul_mem_deg (genQuadDiff_mem_deg s m k) (cdgaMonomial_mem_deg s m (A.erase k))
  · simp [hjk, cdgaMul_zero_right]

/-- Sullivan minimality / filtration shift: `cdgaDiff s m` maps `F^p C` into `F^(p + 1) C` (`p ≥ 1`,
and in fact for all `p : ℕ` since `d(1) = 0`). -/
theorem cdgaDiff_mem_wordFiltration {s m p : ℕ} {x : HalperinCDGA s m}
    (hx : x ∈ wordFiltration s m (p + 1)) :
    cdgaDiff s m x ∈ wordFiltration s m (p + 2) := by
  rw [cdgaDiff_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h1 : cdgaContract s m k x ∈ wordFiltration s m p := cdgaContract_mem_wordFiltration k hx
  have h2 : genQuadDiff s m k ∈ wordFiltration s m 2 := genQuadDiff_mem_wordFiltration_two s m k
  simpa [Nat.add_comm 2 p] using cdgaMul_mem_wordFiltration h2 h1

/-- Jacobi identity in `HalperinLie s m` implies `d(d(e_{k})) = d(ω_k) = 0` for every generator `k`. -/
theorem cdgaDiff_genQuadDiff_eq_zero (s m : ℕ) (k : GenIdx s m) :
    cdgaDiff s m (genQuadDiff s m k) = 0 := by
  unfold genQuadDiff
  rw [map_smul, map_sum]
  simp_rw [map_sum, map_smul]
  have hleib : ∀ a b : GenIdx s m,
      cdgaDiff s m (cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m {b})) =
        cdgaMul (genQuadDiff s m a) (cdgaMonomial s m {b}) -
          cdgaMul (genQuadDiff s m b) (cdgaMonomial s m {a}) := by
    intro a b
    rw [cdgaDiff_mul (cdgaMonomial_mem_deg s m {a}), cdgaDiff_singleton, cdgaDiff_singleton,
      neg_one_pow_monomCohomDeg, Finset.card_singleton, pow_one, ← genQuadDiff_comm s m b]
    ext U; simp [sub_eq_add_neg]
  simp_rw [hleib, smul_sub, Finset.sum_sub_distrib]
  have hswap_sum :
      (∑ a : GenIdx s m, ∑ b : GenIdx s m,
        structConst s m a b k • cdgaMul (genQuadDiff s m b) (cdgaMonomial s m {a})) =
      -(∑ a : GenIdx s m, ∑ b : GenIdx s m,
        structConst s m a b k • cdgaMul (genQuadDiff s m a) (cdgaMonomial s m {b})) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [structConst_swap s m b a k, neg_smul]
  rw [hswap_sum, sub_neg_eq_add, ← two_smul ℚ, smul_smul]
  have hneg1 : -(1 / 2 : ℚ) * (2 : ℚ) = -1 := by norm_num
  rw [hneg1]
  suffices hzero :
      (∑ a : GenIdx s m, ∑ b : GenIdx s m,
        structConst s m a b k • cdgaMul (genQuadDiff s m a) (cdgaMonomial s m {b})) = 0 by
    rw [hzero, smul_zero]
  -- Expand `genQuadDiff s m a` and combine `∑_a c_{p,q}^a c_{a,b}^k = repr ⁅⁅b_p, b_q⁆, b_b⁆ k`
  have hexp :
      (∑ a : GenIdx s m, ∑ b : GenIdx s m,
        structConst s m a b k • cdgaMul (genQuadDiff s m a) (cdgaMonomial s m {b})) =
      (-(1 / 2 : ℚ)) •
        ∑ p : GenIdx s m, ∑ q : GenIdx s m, ∑ b : GenIdx s m,
          ((lieStdBasis s m).repr
            ⁅⁅lieStdBasis s m p, lieStdBasis s m q⁆, lieStdBasis s m b⁆ k) •
            cdgaMul (cdgaMul (cdgaMonomial s m {p}) (cdgaMonomial s m {q}))
              (cdgaMonomial s m {b}) := by
    have hbracket_exp : ∀ (p q b : GenIdx s m),
        (∑ a : GenIdx s m, structConst s m p q a * structConst s m a b k) =
          (lieStdBasis s m).repr
            ⁅⁅lieStdBasis s m p, lieStdBasis s m q⁆, lieStdBasis s m b⁆ k := by
      intro p q b
      have hrepr_sum : ⁅lieStdBasis s m p, lieStdBasis s m q⁆ =
          ∑ a : GenIdx s m, structConst s m p q a • lieStdBasis s m a := by
        have hs := ((lieStdBasis s m).sum_repr ⁅lieStdBasis s m p, lieStdBasis s m q⁆).symm
        exact hs
      conv_rhs => rw [hrepr_sum, sum_lie, map_sum]
      rw [Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_lie, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    unfold genQuadDiff
    simp only [cdgaMul_smul_left, cdgaMul_sum_left, smul_smul, Finset.smul_sum]
    -- Rearrange `(a, b, p, q)` into `(p, q, b)` and contract `a`
    trans (∑ p : GenIdx s m, ∑ q : GenIdx s m, ∑ b : GenIdx s m,
        (-(1 / 2 : ℚ) * ∑ a : GenIdx s m, structConst s m p q a * structConst s m a b k) •
          cdgaMul (cdgaMul (cdgaMonomial s m {p}) (cdgaMonomial s m {q})) (cdgaMonomial s m {b}))
    · ext U
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ b : GenIdx s m, ∑ p : GenIdx s m, ∑ q : GenIdx s m, ∑ a : GenIdx s m,
          (-(1 / 2 : ℚ) * (structConst s m p q a * structConst s m a b k)) *
            cdgaMul (cdgaMul (cdgaMonomial s m {p}) (cdgaMonomial s m {q}))
              (cdgaMonomial s m {b}) U)
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun b _ => ?_
      rw [hbracket_exp]
  rw [hexp]
  let S₃ : HalperinCDGA s m :=
    ∑ p : GenIdx s m, ∑ q : GenIdx s m, ∑ b : GenIdx s m,
      ((lieStdBasis s m).repr
        ⁅⁅lieStdBasis s m p, lieStdBasis s m q⁆, lieStdBasis s m b⁆ k) •
        cdgaMul (cdgaMul (cdgaMonomial s m {p}) (cdgaMonomial s m {q}))
          (cdgaMonomial s m {b})
  change (-(1 / 2 : ℚ)) • S₃ = 0
  have hcyc2 : S₃ =
      ∑ p : GenIdx s m, ∑ q : GenIdx s m, ∑ b : GenIdx s m,
        ((lieStdBasis s m).repr
          ⁅⁅lieStdBasis s m b, lieStdBasis s m p⁆, lieStdBasis s m q⁆ k) •
          cdgaMul (cdgaMul (cdgaMonomial s m {p}) (cdgaMonomial s m {q}))
            (cdgaMonomial s m {b}) := by
    dsimp [S₃]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => ?_
    rw [cdgaMul_singleton_cyclic b p q]
  have hcyc1 : S₃ =
      ∑ p : GenIdx s m, ∑ q : GenIdx s m, ∑ b : GenIdx s m,
        ((lieStdBasis s m).repr
          ⁅⁅lieStdBasis s m q, lieStdBasis s m b⁆, lieStdBasis s m p⁆ k) •
          cdgaMul (cdgaMul (cdgaMonomial s m {p}) (cdgaMonomial s m {q}))
            (cdgaMonomial s m {b}) := by
    conv_lhs => rw [hcyc2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => ?_
    rw [cdgaMul_singleton_cyclic b p q]
  have h3S : (3 : ℚ) • S₃ = 0 := by
    have h3 : (3 : ℚ) • S₃ = S₃ + S₃ + S₃ := by
      ext U; simp; ring
    rw [h3]
    conv_lhs =>
      arg 1
      arg 2
      rw [hcyc1]
    conv_lhs =>
      arg 2
      rw [hcyc2]
    dsimp [S₃]
    simp only [← Finset.sum_add_distrib, ← add_smul]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    apply Finset.sum_eq_zero; intro b _
    have hjac :
        ⁅⁅lieStdBasis s m p, lieStdBasis s m q⁆, lieStdBasis s m b⁆ +
        ⁅⁅lieStdBasis s m q, lieStdBasis s m b⁆, lieStdBasis s m p⁆ +
        ⁅⁅lieStdBasis s m b, lieStdBasis s m p⁆, lieStdBasis s m q⁆ = 0 := by
      have hl := leibniz_lie (lieStdBasis s m p) (lieStdBasis s m q) (lieStdBasis s m b)
      have hs1 : ⁅⁅lieStdBasis s m q, lieStdBasis s m b⁆, lieStdBasis s m p⁆ =
          -⁅lieStdBasis s m p, ⁅lieStdBasis s m q, lieStdBasis s m b⁆⁆ := by
        rw [← lie_skew]
      have hs2 : ⁅⁅lieStdBasis s m b, lieStdBasis s m p⁆, lieStdBasis s m q⁆ =
          ⁅lieStdBasis s m q, ⁅lieStdBasis s m p, lieStdBasis s m b⁆⁆ := by
        rw [← lie_skew _ (lieStdBasis s m q),
          ← lie_skew (lieStdBasis s m b) (lieStdBasis s m p), lie_neg, neg_neg]
      rw [hs1, hs2, hl]
      abel
    have hrepr0 :
        (lieStdBasis s m).repr ⁅⁅lieStdBasis s m p, lieStdBasis s m q⁆, lieStdBasis s m b⁆ k +
        (lieStdBasis s m).repr ⁅⁅lieStdBasis s m q, lieStdBasis s m b⁆, lieStdBasis s m p⁆ k +
        (lieStdBasis s m).repr ⁅⁅lieStdBasis s m b, lieStdBasis s m p⁆, lieStdBasis s m q⁆ k = 0 := by
      have hmap := congrArg (fun z => (lieStdBasis s m).repr z k) hjac
      simpa using hmap
    rw [hrepr0, zero_smul]
  have hS0 : S₃ = 0 := by
    have h1 := congrArg (fun z => (1 / 3 : ℚ) • z) h3S
    simpa [smul_smul] using h1
  rw [hS0, smul_zero]

/-- **Nilpotency of the Chevalley–Eilenberg differential**: `(cdgaDiff s m) ∘ (cdgaDiff s m) = 0`. -/
theorem cdgaDiff_comp_cdgaDiff (s m : ℕ) :
    (cdgaDiff s m).comp (cdgaDiff s m) = 0 := by
  -- `d ∘ d` is an even derivation of `cdgaMul` on homogeneous elements
  have hd2_mul : ∀ {p : ℕ} {x : HalperinCDGA s m}, x ∈ cdgaDegSubmodule s m p →
      ∀ y : HalperinCDGA s m,
        cdgaDiff s m (cdgaDiff s m (cdgaMul x y)) =
          cdgaMul (cdgaDiff s m (cdgaDiff s m x)) y +
            cdgaMul x (cdgaDiff s m (cdgaDiff s m y)) := by
    intro p x hx y
    have hdx : cdgaDiff s m x ∈ cdgaDegSubmodule s m (p + 1) := cdgaDiff_mem_deg hx
    rw [cdgaDiff_mul hx y, map_add, map_smul, cdgaDiff_mul hdx y, cdgaDiff_mul hx (cdgaDiff s m y),
      smul_add, smul_smul]
    have hsucc : (-1 : ℚ) ^ (p + 1) = -((-1 : ℚ) ^ p) := by
      rw [pow_succ]; ring
    have hsq1 : (-1 : ℚ) ^ p * (-1 : ℚ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsq1, one_smul, hsucc]
    ext U
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmonom : ∀ n : ℕ, ∀ S : Finset (GenIdx s m), S.card = n →
      cdgaDiff s m (cdgaDiff s m (cdgaMonomial s m S)) = 0 := by
    intro n
    induction n with
    | zero =>
        intro S hS
        rw [Finset.card_eq_zero.mp hS, cdgaDiff_one, map_zero]
    | succ n ih =>
        intro S hS
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨a, ha⟩
        let T := S.erase a
        have hT_card : T.card = n := by
          have := Finset.card_erase_add_one ha
          dsimp [T]; omega
        have hd_aT : Disjoint ({a} : Finset (GenIdx s m)) T :=
          Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a S)
        have hun : {a} ∪ T = S := by
          rw [Finset.singleton_union]; exact Finset.insert_erase ha
        have hks_sq : koszulSign ({a} : Finset (GenIdx s m)) T *
            koszulSign ({a} : Finset (GenIdx s m)) T = 1 := by
          unfold koszulSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hfac : cdgaMonomial s m S =
            koszulSign ({a} : Finset (GenIdx s m)) T •
              cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m T) := by
          simp only [cdgaMul_monomial, hd_aT, ↓reduceIte, hun, smul_smul, hks_sq, one_smul]
        rw [hfac, map_smul, map_smul, hd2_mul (cdgaMonomial_mem_deg s m {a}) (cdgaMonomial s m T),
          cdgaDiff_singleton, cdgaDiff_genQuadDiff_eq_zero, ih T hT_card, cdgaMul_zero_left,
          cdgaMul_zero_right, add_zero, smul_zero]
  apply LinearMap.ext
  intro f
  ext U
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  conv_lhs => rw [cdga_decomp f]
  rw [map_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro S _
  rw [map_smul, map_smul, hmonom S.card S rfl, smul_zero, Pi.zero_apply]


/-! ## Section 5: Formal Dimension, Poincaré Duality Top Trace, and Parity Theorems -/

/-- Formal cohomological dimension `N = 3 n + 5 w + 7 u` of `HalperinCDGA s m`. -/
def formalDim (s m : ℕ) : ℕ :=
  3 * dimV s m + 5 * dimW s m + 7 * dimU s m

theorem monomCohomDeg_univ_eq_formalDim (s m : ℕ) :
    monomCohomDeg s m Finset.univ = formalDim s m := by
  unfold monomCohomDeg
  rw [← Equiv.sum_comp (genIdxEquivRaw s m).symm]
  simp only [Fintype.sum_sum_type, genCohomDeg, genWeight, Equiv.apply_symm_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_pairIdx, card_idxU, smul_eq_mul]
  unfold formalDim dimV dimW
  ring

/-- Top-degree Poincaré trace extracting the `Finset.univ` exterior monomial coefficient. -/
def topTrace (s m : ℕ) : HalperinCDGA s m →ₗ[ℚ] ℚ :=
  LinearMap.proj (Finset.univ : Finset (GenIdx s m))

/-- **Poincaré coboundary trace vanishing**: `topTrace s m (cdgaDiff s m x) = 0` for all `x ∈ C`. -/
theorem topTrace_cdgaDiff_eq_zero (s m : ℕ) (x : HalperinCDGA s m) :
    topTrace s m (cdgaDiff s m x) = 0 := by
  unfold topTrace
  rw [LinearMap.proj_apply, cdgaDiff_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  unfold genQuadDiff
  rw [cdgaMul_smul_left, Pi.smul_apply, smul_eq_mul, cdgaMul_sum_left, Finset.sum_apply]
  suffices h0 :
      (∑ a : GenIdx s m,
        cdgaMul (∑ b : GenIdx s m,
          structConst s m a b k • cdgaMul (cdgaMonomial s m {a}) (cdgaMonomial s m {b}))
          (cdgaContract s m k x) Finset.univ) = 0 by
    rw [h0, mul_zero]
  apply Finset.sum_eq_zero
  intro a _
  rw [cdgaMul_sum_left, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro b _
  rw [cdgaMul_smul_left, Pi.smul_apply, smul_eq_mul]
  by_cases hc : structConst s m a b k = 0
  · rw [hc, zero_mul]
  · have hw : genWeight s m a + genWeight s m b = genWeight s m k :=
      lieStdBasis_bracket_weight hc
    have hw_pos : ∀ j : GenIdx s m, 1 ≤ genWeight s m j := by
      intro j; unfold genWeight; split <;> omega
    have hak : k ≠ a := by
      intro hEq; subst hEq; have := hw_pos b; omega
    have hbk : k ≠ b := by
      intro hEq; subst hEq; have := hw_pos a; omega
    by_cases hab : Disjoint ({a} : Finset (GenIdx s m)) {b}
    · simp only [cdgaMul_monomial, hab, ↓reduceIte, cdgaMul_smul_left, Pi.smul_apply, smul_eq_mul]
      unfold cdgaMul
      have hzero_sum :
          (∑ S ∈ (Finset.univ : Finset (GenIdx s m)).powerset,
            koszulSign S (Finset.univ \ S) *
              cdgaMonomial s m ({a} ∪ {b}) S *
              cdgaContract s m k x (Finset.univ \ S)) = 0 := by
        apply Finset.sum_eq_zero
        intro S _
        by_cases hSab : S = {a} ∪ {b}
        · subst S
          have hk_not : k ∉ ({a} ∪ {b} : Finset (GenIdx s m)) := by
            simp [hak, hbk]
          have hk_mem : k ∈ (Finset.univ : Finset (GenIdx s m)) \ ({a} ∪ {b}) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_not⟩
          have hcon0 : cdgaContract s m k x (Finset.univ \ ({a} ∪ {b})) = 0 := by
            unfold cdgaContract
            simp only [LinearMap.coe_mk, AddHom.coe_mk]
            exact ite_eq_left_iff.mpr fun hnot => absurd hk_mem hnot
          rw [hcon0, mul_zero]
        · rw [cdgaMonomial, Pi.single_eq_of_ne hSab, mul_zero, zero_mul]
      rw [hzero_sum, mul_zero, mul_zero]
    · rw [cdgaMul_monomial]
      simp only [hab, ↓reduceIte, cdgaMul_zero_left, Pi.zero_apply, mul_zero]

/-- **Nondegeneracy of the Poincaré trace pairing** `(x, y) ↦ topTrace s m (cdgaMul x y)`. -/
theorem poincarePairing_nondegenerate (s m : ℕ) {x : HalperinCDGA s m} (hx : x ≠ 0) :
    ∃ y : HalperinCDGA s m, topTrace s m (cdgaMul x y) ≠ 0 := by
  have hex : ∃ S : Finset (GenIdx s m), x S ≠ 0 := by
    by_contra hno
    apply hx
    ext S
    exact by_contra fun h => hno ⟨S, h⟩
  rcases hex with ⟨S₀, hS₀⟩
  refine ⟨cdgaMonomial s m (Finset.univ \ S₀), ?_⟩
  unfold topTrace cdgaMul cdgaMonomial
  rw [LinearMap.proj_apply, Finset.sum_eq_single S₀]
  · rw [Pi.single_eq_same, mul_one]
    have hks_ne : koszulSign S₀ (Finset.univ \ S₀) ≠ 0 := by
      unfold koszulSign
      exact pow_ne_zero _ (by norm_num)
    exact mul_ne_zero hks_ne hS₀
  · intro S _ hSS₀
    have hne : Finset.univ \ S ≠ Finset.univ \ S₀ := by
      intro hEq
      apply hSS₀
      rw [← Finset.compl_eq_univ_sdiff, ← Finset.compl_eq_univ_sdiff] at hEq
      exact compl_injective hEq
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ S₀)) hnot

/-- At `(s, m) = (5, 15)`, `formalDim 5 15 - dim_ℚ Z(𝔤) = 5525` is odd. -/
theorem odd_formalDim_sub_center_five_fifteen :
    formalDim 5 15 - Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15)) = 5525 ∧
    Odd (formalDim 5 15 - Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15))) := by
  rw [HalperinLie.finrank_center_eq (by decide) (by decide)]
  have hval : formalDim 5 15 - (dimW 5 15 - dimP 5 15 + dimU 5 15) = 5525 := by decide
  rw [hval]
  exact ⟨rfl, ⟨2762, by decide⟩⟩

/-- For every odd `h ≥ 3`, `formalDim (h²) (4 h³ - h²) - dim_ℚ Z(𝔤)` is odd (Amann–Zoller
Proposition 2.7 manifold realization parity hypothesis). -/
theorem odd_formalDim_sub_center_infinite_family {h : ℕ} (hh : 3 ≤ h) (hodd : Odd h) :
    let s := h ^ 2
    let m := 4 * h ^ 3 - h ^ 2
    Odd (formalDim s m - Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie s m))) := by
  intro s m
  have hs : 2 ≤ s := by dsimp [s]; nlinarith
  have hm : 2 * s + 3 ≤ m := by
    dsimp [s, m]
    have h1 : 3 * h ^ 2 + 3 ≤ 4 * h ^ 3 := by
      have : 2 * h ^ 2 ≤ h ^ 3 := by nlinarith
      nlinarith
    omega
  rw [HalperinLie.finrank_center_eq hs hm]
  unfold formalDim
  have hpw : dimP s m ≤ dimW s m := by
    unfold dimP dimW dimV
    have hsm : s + m = 4 * h ^ 3 := by dsimp [s, m]; omega
    have hms : m + s = 4 * h ^ 3 := by omega
    rw [Nat.add_assoc, hms, show 2 * s + 2 * m = 8 * h ^ 3 by omega, Nat.choose_two_right,
      Nat.choose_two_right]
    have h2s : 2 * s = 2 * h ^ 2 := rfl
    rw [h2s]
    have h1 : 2 * h ^ 2 * (2 * h ^ 2 - 1) / 2 ≤ 2 * h ^ 4 := by
      have hle : 2 * h ^ 2 * (2 * h ^ 2 - 1) ≤ 2 * h ^ 2 * (2 * h ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      have hrr : 2 * h ^ 2 * (2 * h ^ 2) = 4 * h ^ 4 := by ring
      rw [hrr] at hle
      omega
    have h2 : 2 * h ^ 4 + 4 * h ^ 3 ≤ 8 * h ^ 3 * (8 * h ^ 3 - 1) / 2 := by
      have hpos : 1 ≤ 8 * h ^ 3 := by nlinarith
      have h3 : 4 * h ^ 4 + 8 * h ^ 3 + 8 * h ^ 3 ≤ 64 * h ^ 6 := by
        have : h ^ 4 ≤ h ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        have : h ^ 3 ≤ h ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      have hmul : 8 * h ^ 3 * (8 * h ^ 3 - 1) = 64 * h ^ 6 - 8 * h ^ 3 := by
        have hp6 : 8 * h ^ 3 ≤ 64 * h ^ 6 := by
          have : h ^ 3 ≤ h ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        zify [hpos, hp6]; ring
      omega
    omega
  have hrew : 3 * dimV s m + 5 * dimW s m + 7 * dimU s m -
      (dimW s m - dimP s m + dimU s m) =
      3 * dimV s m + 4 * dimW s m + 6 * dimU s m + dimP s m := by omega
  rw [hrew]
  have heven_n : Even (dimV s m) := ⟨s + m, by unfold dimV; ring⟩
  have hodd_b : Odd (dimP s m) := by
    unfold dimP
    have hsm : m + s = 4 * h ^ 3 := by
      have : h ^ 2 ≤ 4 * h ^ 3 := by nlinarith
      dsimp [s, m]; omega
    rw [Nat.add_assoc, hsm, Nat.choose_two_right]
    rcases hodd with ⟨k, rfl⟩
    have h2s : 2 * s = 2 * (2 * k + 1) ^ 2 := rfl
    rw [h2s]
    have hpos : 1 ≤ 2 * (2 * k + 1) ^ 2 := by nlinarith
    have hdiv : 2 * (2 * k + 1) ^ 2 * (2 * (2 * k + 1) ^ 2 - 1) / 2 =
        (2 * k + 1) ^ 2 * (2 * (2 * k + 1) ^ 2 - 1) := by
      rw [Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
    rw [hdiv]
    have h1 : (2 * k + 1) ^ 2 * (2 * (2 * k + 1) ^ 2 - 1) + 4 * (2 * k + 1) ^ 3 =
        2 * (16 * k ^ 4 + 48 * k ^ 3 + 46 * k ^ 2 + 18 * k + 2) + 1 := by
      have hp2 : 1 ≤ 2 * (2 * k + 1) ^ 2 := by nlinarith
      zify [hp2]; ring
    rw [h1]
    exact ⟨_, rfl⟩
  rcases heven_n with ⟨rn, hrn⟩
  rcases hodd_b with ⟨rb, hrb⟩
  rw [hrn, hrb]
  exact ⟨3 * rn + 2 * dimW s m + 3 * dimU s m + rb, by ring⟩

end TruthMines.HalperinToralRank
