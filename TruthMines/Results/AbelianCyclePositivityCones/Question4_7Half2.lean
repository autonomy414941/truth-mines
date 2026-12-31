module

public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import TruthMines.Results.AbelianCyclePositivityCones.Question4_7Half1

/-!
# Second Half of Rempel's Question 4.7 (`codimension 2g - k`, `1 ≤ k ≤ g`)

This file resolves the second half of Max Rempel's Question 4.7
([`arXiv:1109.2483v2`, p. 26](https://arxiv.org/abs/1109.2483)) on `A × A` in codimension
`2g - k` (`1 ≤ k ≤ g`) via `hermiteTopSymBlock`:
1. Linearity and semipositivity of `hermiteTopSymBlock`, and direct reduction of `k = g`
   (`2g - g = g`) to the first half (`question4_7_firstHalf_iff`).
2. Exact evaluation of `iterPairContraction` of every canonical monomial `canMonomial L R m a b`
   on all basis tuples in `Fin (2 * g)`, yielding symmetry and injectivity of
   `hermiteTopSymBlock` on `CanonicalCycleSpace L R 2 (2 * g - k)` for all `1 ≤ k ≤ g`.
3. Coset-averaging expansion of `hermiteTopSymBlock` on `(2g - k)`-fold rank-`1` divisor products,
   establishing the positive extremal-ray equivalence for `k = 1` and `k = 2` and disproving it
   for all `3 ≤ k ≤ g - 1` via signed-complement semipositivity transfer and a `3`-root
   (`{0, 1, -1}`) pair-swap obstruction.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open TruthMines.Core.AlgebraicGeometry.Hodge

/-! ### 1. Elementary calculus of `hermiteTopSymBlock` and the `k = g` boundary case -/

section TopSymBlockCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

theorem hermiteTopSymBlock_zero
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V) :
    hermiteTopSymBlock L hkg u
      (0 : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))) = 0 := by
  ext i j
  simp [hermiteTopSymBlock, map_zero, iterPairContraction_zero]

theorem hermiteTopSymBlock_add
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α β : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))) :
    hermiteTopSymBlock L hkg u (α + β) =
      hermiteTopSymBlock L hkg u α + hermiteTopSymBlock L hkg u β := by
  ext i j
  rw [Matrix.add_apply]
  unfold hermiteTopSymBlock
  simp only [map_add, iterPairContraction_add, Finset.sum_add_distrib, Complex.add_re]

theorem hermiteTopSymBlock_real_smul
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (c : ℝ) (α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))) :
    hermiteTopSymBlock L hkg u ((c : ℂ) • α) = c • hermiteTopSymBlock L hkg u α := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold hermiteTopSymBlock
  simp only [LinearEquiv.map_smul, iterPairContraction_csmul, ← Finset.mul_sum]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem hermiteTopSymBlock_sub
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α β : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))) :
    hermiteTopSymBlock L hkg u (α - β) =
      hermiteTopSymBlock L hkg u α - hermiteTopSymBlock L hkg u β := by
  have hneg : α - β = α + ((-1 : ℝ) : ℂ) • β := by simp [sub_eq_add_neg]
  rw [hneg, hermiteTopSymBlock_add, hermiteTopSymBlock_real_smul]
  ext i j
  simp [sub_eq_add_neg]

theorem hermiteTopSymBlock_sum {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (s : Finset ι)
    (f : ι → TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))) :
    hermiteTopSymBlock L hkg u (∑ r ∈ s, f r) =
      ∑ r ∈ s, hermiteTopSymBlock L hkg u (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermiteTopSymBlock_zero]
  | @insert r s hr ih =>
      rw [Finset.sum_insert hr, hermiteTopSymBlock_add, ih, Finset.sum_insert hr]

theorem hermiteTopSymBlock_psd_of_semiPositive
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))}
    (hα : α ∈ SemiPositiveCone (powerLattice L 2) (2 * g - k))
    (z : Fin (k + 1) → ℝ) :
    0 ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      z i * hermiteTopSymBlock L hkg u α i j * z j := by
  let cardIdx (S : Finset (Fin k)) : Fin (k + 1) :=
    ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
  let eqv : Finset (Fin k) ≃ Fin (Fintype.card (Finset (Fin k))) :=
    Fintype.equivFin (Finset (Fin k))
  let c : Fin (Fintype.card (Finset (Fin k))) → ℂ :=
    fun r => (z (cardIdx (eqv.symm r)) : ℂ)
  let x : Fin (Fintype.card (Finset (Fin k))) → Fin (2 * g - k) → (Fin 2 → V) :=
    fun r => topSymTupleForSubset hkg u (eqv.symm r)
  have hpos := hα.2 (Fintype.card (Finset (Fin k))) c x
  let ω := (torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm α
  have hrew :
      (∑ r₁ : Fin (Fintype.card (Finset (Fin k))),
       ∑ r₂ : Fin (Fintype.card (Finset (Fin k))),
        starRingEnd ℂ (c r₁) * c r₂ * iterPairContraction (2 * g - k) (x r₁) (x r₂) ω) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (z i : ℂ) * (z j : ℂ) *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
           ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
            iterPairContraction (2 * g - k)
              (topSymTupleForSubset hkg u S) (topSymTupleForSubset hkg u T) ω) := by
    have h1 :
        (∑ r₁ : Fin (Fintype.card (Finset (Fin k))),
         ∑ r₂ : Fin (Fintype.card (Finset (Fin k))),
          starRingEnd ℂ (c r₁) * c r₂ * iterPairContraction (2 * g - k) (x r₁) (x r₂) ω) =
        ∑ S : Finset (Fin k), ∑ T : Finset (Fin k),
          (z (cardIdx S) : ℂ) * (z (cardIdx T) : ℂ) *
            iterPairContraction (2 * g - k)
              (topSymTupleForSubset hkg u S) (topSymTupleForSubset hkg u T) ω := by
      rw [← eqv.sum_comp]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← eqv.sum_comp]
      refine Finset.sum_congr rfl fun T _ => ?_
      dsimp [c, x]
      simp [eqv.symm_apply_apply]
    rw [h1]
    have hpart_outer :
        (∑ S : Finset (Fin k), ∑ T : Finset (Fin k),
          (z (cardIdx S) : ℂ) * (z (cardIdx T) : ℂ) *
            iterPairContraction (2 * g - k)
              (topSymTupleForSubset hkg u S) (topSymTupleForSubset hkg u T) ω) =
        ∑ i : Fin (k + 1),
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => cardIdx S = i),
            ∑ T : Finset (Fin k),
              (z i : ℂ) * (z (cardIdx T) : ℂ) *
                iterPairContraction (2 * g - k)
                  (topSymTupleForSubset hkg u S) (topSymTupleForSubset hkg u T) ω := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cardIdx) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S hS => ?_
      have hSi : cardIdx S = i := (Finset.mem_filter.mp hS).2
      simp_rw [hSi]
    rw [hpart_outer]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfilt_i :
        Finset.univ.filter (fun S : Finset (Fin k) => cardIdx S = i) =
          Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1) := by
      ext S
      simp [cardIdx, Fin.ext_iff]
    rw [hfilt_i]
    trans (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
      ∑ j : Fin (k + 1),
        (z i : ℂ) * (z j : ℂ) *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
            iterPairContraction (2 * g - k)
              (topSymTupleForSubset hkg u S) (topSymTupleForSubset hkg u T) ω)
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := cardIdx) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfilt_j :
          Finset.univ.filter (fun T : Finset (Fin k) => cardIdx T = j) =
            Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1) := by
        ext T
        simp [cardIdx, Fin.ext_iff]
      rw [hfilt_j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTj : cardIdx T = j := Fin.ext (Finset.mem_filter.mp hT).2
      rw [hTj]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
  rw [hrew] at hpos
  convert hpos using 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  unfold hermiteTopSymBlock
  dsimp only [ω]
  ring

private theorem iterPairContraction_cast_deg
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (x y : Fin m₁ → W) (ω : W [⋀^Fin (2 * m₁)]→L[ℝ] ℂ) :
    iterPairContraction m₁ x y ω =
      iterPairContraction m₂ (x ∘ finCongr hm.symm) (y ∘ finCongr hm.symm)
        (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (congrArg (2 * ·) hm)) ω) := by
  subst hm; rfl

private theorem mem_canonicalCycleSpace_cast
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * m₁)) :
    α ∈ CanonicalCycleSpace L R 2 m₁ ↔
      cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) (congrArg (2 * ·) hm)) α ∈
        CanonicalCycleSpace L R 2 m₂ := by
  subst hm; rfl

private theorem mem_semiCanonicalCone_cast
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * m₁)) :
    α ∈ SemiCanonicalCone L R 2 m₁ ↔
      cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) (congrArg (2 * ·) hm)) α ∈
        SemiCanonicalCone L R 2 m₂ := by
  subst hm; rfl

private theorem isExtremal_symPsef1Canonical_cast
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * m₁)) :
    IsExtremalConeElement (SymPsef1CanonicalCone L R 2 m₁) α ↔
      IsExtremalConeElement (SymPsef1CanonicalCone L R 2 m₂)
        (cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) (congrArg (2 * ·) hm)) α) := by
  subst hm; rfl

/-- Boundary case `k = g` (`2g - g = g`) of the second half of Question 4.7, reducing directly
to `question4_7_firstHalf_iff`. -/
theorem question4_7_secondHalf_at_top
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 1 ≤ g) (hgg : g ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - g))}
    (hα_can : α ∈ CanonicalCycleSpace L R 2 (2 * g - g)) :
    IsExtremalConeElement (SymPsef1CanonicalCone L R 2 (2 * g - g)) α ↔
      (α ∈ SemiCanonicalCone L R 2 (2 * g - g) ∧
        Matrix.rank (hermiteTopSymBlock L hgg u α) = 1) := by
  have hm : 2 * g - g = g := by omega
  let α' : TorusDeRhamCohomology (powerLattice L 2) (2 * g) :=
    cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) (congrArg (2 * ·) hm)) α
  have hα'_can : α' ∈ CanonicalCycleSpace L R 2 g :=
    (mem_canonicalCycleSpace_cast L R hm α).mp hα_can
  have hmat : hermiteTopSymBlock L hgg u α = hermiteSymBlock L hgg u α' := by
    ext i j
    unfold hermiteTopSymBlock hermiteSymBlock
    dsimp only [α']
    rw [cohom_symm_cast (powerLattice L 2) (congrArg (2 * ·) hm) α]
    congr 1
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [iterPairContraction_cast_deg hm]
    have htuple (X : Finset (Fin g)) :
        topSymTupleForSubset hgg u X ∘ finCongr hm.symm = symTupleForSubset hgg u X := by
      funext r
      have hr : (finCongr hm.symm r).1 < g := by
        change r.1 < g
        exact r.2
      unfold topSymTupleForSubset symTupleForSubset
      dsimp only [Function.comp_apply]
      rw [dite_eq_left hr]
      have hfin : (⟨(finCongr hm.symm r).1, hr⟩ : Fin g) = r := Fin.ext rfl
      rw [hfin]
    rw [htuple S, htuple T]
  rw [isExtremal_symPsef1Canonical_cast L R hm α, mem_semiCanonicalCone_cast L R hm α, hmat]
  exact question4_7_firstHalf_iff L R hg hgg hB u hu hα'_can

end TopSymBlockCalculus

/-! ### 2. Basis pairing formula `fMon` on `Fin (2 * g)` and injectivity of `hermiteTopSymBlock` -/

section BasisPairingAndInjectivity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Code-indexed basis vector in `Fin 2 → V` for `c : Fin (2 * g)`, placing `u ⟨c / 2, _⟩` in
factor `⟨c % 2, _⟩`. -/
def vecOfCode {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (c : Fin (2 * g)) : Fin 2 → V :=
  Pi.single ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ (u ⟨c.1 / 2, by omega⟩)

/-- Bijection `Fin 2 × Fin g ≃ Fin (2 * g)` given by `(p, s) ↦ 2 * s + p`. -/
def sitePairEquiv (g : ℕ) : Fin 2 × Fin g ≃ Fin (2 * g) where
  toFun a := ⟨2 * a.2.1 + a.1.1, by omega⟩
  invFun c := (⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨c.1 / 2, by omega⟩)
  left_inv a := by
    apply Prod.ext <;> (apply Fin.ext; dsimp; omega)
  right_inv c := by
    apply Fin.ext; dsimp; omega

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem vecOfCode_sitePairEquiv {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (a : Fin 2 × Fin g) :
    vecOfCode u (sitePairEquiv g a) = powerBasisVec u a := by
  rcases a with ⟨p, s⟩
  unfold vecOfCode powerBasisVec sitePairEquiv
  dsimp only [Equiv.coe_fn_mk]
  have hp : (⟨(2 * s.1 + p.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = p := by
    apply Fin.ext; dsimp; omega
  have hs : (⟨(2 * s.1 + p.1) / 2, by omega⟩ : Fin g) = s := by
    apply Fin.ext; dsimp; omega
  rw [hp, hs]

/-- Pairing entry of `canMonTuple` on factor indices `p, q ∈ {0, 1}`. -/
def monPairVal (a b n p q : ℕ) : ℝ :=
  if n < a then
    if p = 0 ∧ q = 0 then 1 else 0
  else if n < a + b then
    if p = 1 ∧ q = 1 then 1 else 0
  else
    if p ≠ q then 1 else 0

theorem h11Form_canMonTuple_vecOfCode
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (a b : ℕ) (n : Fin m) (c₁ c₂ : Fin (2 * g)) :
    h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
      (vecOfCode u c₁) (vecOfCode u c₂) =
      if c₁.1 / 2 = c₂.1 / 2 then
        (monPairVal a b n.1 (c₁.1 % 2) (c₂.1 % 2) : ℂ)
      else 0 := by
  have hfh (p q : Fin 2) :
      factorHerm u (vecOfCode u c₁ p) (vecOfCode u c₂ q) =
        if c₁.1 / 2 = c₂.1 / 2 ∧ p.1 = c₁.1 % 2 ∧ q.1 = c₂.1 % 2 then 1 else 0 := by
    unfold vecOfCode
    let p₁ : Fin 2 := ⟨c₁.1 % 2, Nat.mod_lt _ (by decide)⟩
    let p₂ : Fin 2 := ⟨c₂.1 % 2, Nat.mod_lt _ (by decide)⟩
    change factorHerm u ((Pi.single p₁ (u ⟨c₁.1 / 2, _⟩) : Fin 2 → V) p)
      ((Pi.single p₂ (u ⟨c₂.1 / 2, _⟩) : Fin 2 → V) q) = _
    by_cases hp : p = p₁
    · subst hp
      by_cases hq : q = p₂
      · subst hq
        simp only [Pi.single_eq_same, factorHerm_basis]
        have hp1 : p₁.1 = c₁.1 % 2 := rfl
        have hp2 : p₂.1 = c₂.1 % 2 := rfl
        simp only [hp1, hp2, and_true]
        have hiff : (⟨c₁.1 / 2, by omega⟩ : Fin g) = ⟨c₂.1 / 2, by omega⟩ ↔
            c₁.1 / 2 = c₂.1 / 2 := by simp [Fin.ext_iff]
        by_cases hs : c₁.1 / 2 = c₂.1 / 2
        · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
        · rw [ite_eq_right (fun h => hs (hiff.mp h)), ite_eq_right hs]
      · have hq' : q.1 ≠ c₂.1 % 2 := fun h => hq (Fin.ext h)
        simp [factorHerm_zero_right, hq, hq']
    · have hp' : p.1 ≠ c₁.1 % 2 := fun h => hp (Fin.ext h)
      simp [factorHerm_zero_left, hp, hp']
  have h1 : c₁.1 % 2 = 0 ∨ c₁.1 % 2 = 1 := by omega
  have h2 : c₂.1 % 2 = 0 ∨ c₂.1 % 2 = 1 := by omega
  unfold canMonTuple
  by_cases hn1 : n.1 < a
  · rw [ite_eq_left hn1, h11Form_factorTheta L R u hu 2 0, hfh]
    by_cases hs : c₁.1 / 2 = c₂.1 / 2
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp [monPairVal, hn1, hs, h1, h2]
    · simp [hs]
  · rw [ite_eq_right hn1]
    by_cases hn2 : n.1 < a + b
    · rw [ite_eq_left hn2, h11Form_factorTheta L R u hu 2 1, hfh]
      by_cases hs : c₁.1 / 2 = c₂.1 / 2
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          simp [monPairVal, hn1, hn2, hs, h1, h2]
      · simp [hs]
    · rw [ite_eq_right hn2, h11Form_poincareCross L R u hu 2 0 1, hfh, hfh]
      by_cases hs : c₁.1 / 2 = c₂.1 / 2
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          simp [monPairVal, hn1, hn2, hs, h1, h2]
      · simp [hs]

/-- Occupancy `∈ {0, 1, 2}` of site `s : Fin g` in a code subset `X : Finset (Fin (2 * g))`. -/
def codeSiteCount (g : ℕ) (X : Finset (Fin (2 * g))) (s : Fin g) : ℕ :=
  (if (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ X then 1 else 0) +
    (if (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ X then 1 else 0)

def doubleSiteFinset (g : ℕ) (X : Finset (Fin (2 * g))) : Finset (Fin g) :=
  Finset.univ.filter fun s : Fin g =>
    (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ X ∧ (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ X

def n00SiteFinset (g : ℕ) (SA SB : Finset (Fin (2 * g))) : Finset (Fin g) :=
  Finset.univ.filter fun s : Fin g =>
    (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ SA ∧
    (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∉ SA ∧
    (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ SB

def n11SiteFinset (g : ℕ) (SA SB : Finset (Fin (2 * g))) : Finset (Fin g) :=
  Finset.univ.filter fun s : Fin g =>
    (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ SA ∧
    (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∉ SA ∧
    (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ SB

/-- Closed-form pairing value of `canMonomial L R m a b` on an aligned code pair with `d` double
sites, `n00` single `(0, 0)`-sites, and `n11` single `(1, 1)`-sites. -/
def fMon (m a b d n00 n11 : ℕ) : ℝ :=
  if n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d ∧
      a + b + 2 * (d - (a - n00)) ≤ m then
    ((-1 : ℝ) ^ (d - (a - n00))) * (Nat.choose d (a - n00) : ℝ) *
      (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (m - (a + b)) : ℝ)
  else 0

theorem fMon_zero_double {m a b n00 n11 : ℕ} (hab : a + b ≤ m) :
    fMon m a b 0 n00 n11 =
      if n00 = a ∧ n11 = b then
        (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (m - (a + b)) : ℝ)
      else 0 := by
  unfold fMon
  by_cases h : n00 = a ∧ n11 = b
  · rcases h with ⟨ha, hb⟩
    subst ha; subst hb
    have hc : n00 ≤ n00 ∧ n11 ≤ n11 ∧ n00 - n00 = n11 - n11 ∧ n00 - n00 ≤ 0 ∧
        n00 + n11 + 2 * (0 - (n00 - n00)) ≤ m :=
      ⟨le_refl n00, le_refl n11, by omega, by omega, by omega⟩
    rw [ite_eq_left hc, ite_eq_left ⟨rfl, rfl⟩]
    simp
  · have hnot : ¬(n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ 0 ∧
        a + b + 2 * (0 - (a - n00)) ≤ m) := by
      rintro ⟨h1, h2, h3, h4, _⟩
      exact h ⟨by omega, by omega⟩
    rw [ite_eq_right hnot, ite_eq_right h]

theorem fMon_succ_double {m a b d n00 n11 : ℕ} (hab : a + b ≤ m + 2)
    (hsz : 2 * (d + 1) + n00 + n11 ≤ m + 2) :
    (if 1 ≤ a ∧ 1 ≤ b then (a : ℝ) * (b : ℝ) * fMon m (a - 1) (b - 1) d n00 n11 else 0) -
      (if 2 ≤ m + 2 - (a + b) then
        ((m + 2 - (a + b) : ℕ) : ℝ) * ((m + 2 - (a + b) - 1 : ℕ) : ℝ) * fMon m a b d n00 n11
       else 0) =
      fMon (m + 2) a b (d + 1) n00 n11 := by
  let c := m + 2 - (a + b)
  change (if 1 ≤ a ∧ 1 ≤ b then (a : ℝ) * (b : ℝ) * fMon m (a - 1) (b - 1) d n00 n11 else 0) -
    (if 2 ≤ c then (c : ℝ) * ((c - 1 : ℕ) : ℝ) * fMon m a b d n00 n11 else 0) =
    fMon (m + 2) a b (d + 1) n00 n11
  by_cases hvalid : n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d + 1
  · obtain ⟨ha0, hb0, huv, hud1⟩ := hvalid
    let u := a - n00
    have ha_eq : a = n00 + u := by omega
    have hb_eq : b = n11 + u := by omega
    have hRHS_cond :
        n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d + 1 ∧
          a + b + 2 * (d + 1 - (a - n00)) ≤ m + 2 :=
      ⟨ha0, hb0, huv, hud1, by omega⟩
    have hRHS :
        fMon (m + 2) a b (d + 1) n00 n11 =
          ((-1 : ℝ) ^ (d + 1 - u)) * (Nat.choose (d + 1) u : ℝ) *
            (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial c : ℝ) := by
      unfold fMon
      rw [ite_eq_left hRHS_cond]
    rw [hRHS]
    by_cases hu0 : u = 0
    · have ha_n00 : a = n00 := by omega
      have hb_n11 : b = n11 := by omega
      have hterm1 :
          (if 1 ≤ a ∧ 1 ≤ b then (a : ℝ) * (b : ℝ) * fMon m (a - 1) (b - 1) d n00 n11 else 0) = 0 := by
        by_cases hab1 : 1 ≤ a ∧ 1 ≤ b
        · rw [ite_eq_left hab1]
          unfold fMon
          have hnot1 : ¬(n00 ≤ a - 1 ∧ n11 ≤ b - 1 ∧ a - 1 - n00 = b - 1 - n11 ∧
              a - 1 - n00 ≤ d ∧ a - 1 + (b - 1) + 2 * (d - (a - 1 - n00)) ≤ m) := by
            intro h; omega
          rw [ite_eq_right hnot1, mul_zero]
        · exact ite_eq_right hab1
      have hc2 : 2 ≤ c := by omega
      have hcond2 : n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d ∧
          a + b + 2 * (d - (a - n00)) ≤ m := ⟨ha0, hb0, huv, by omega, by omega⟩
      rw [hterm1, zero_sub, ite_eq_left hc2]
      unfold fMon
      rw [ite_eq_left hcond2]
      have hsub_c : m - (a + b) = c - 2 := by omega
      have hfac_c : (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (Nat.factorial (c - 2) : ℝ) =
          (Nat.factorial c : ℝ) := by
        obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c = c' + 2 := ⟨c - 2, by omega⟩
        rw [hc', show c' + 2 - 1 = c' + 1 from rfl, show c' + 2 - 2 = c' from rfl,
          Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hu_sub : a - n00 = 0 := hu0
      rw [hsub_c, hu_sub, hu0]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ]
      calc
        -((c : ℝ) * ((c - 1 : ℕ) : ℝ) *
            ((-1 : ℝ) ^ d * (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) *
              (Nat.factorial (c - 2) : ℝ))) =
          -((-1 : ℝ) ^ d) * (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) *
            ((c : ℝ) * ((c - 1 : ℕ) : ℝ) * (Nat.factorial (c - 2) : ℝ)) := by ring
        _ = (-1 : ℝ) ^ d * (-1 : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) *
              (Nat.factorial c : ℝ) := by rw [hfac_c]; ring
    · have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hu0
      have hab1 : 1 ≤ a ∧ 1 ≤ b := ⟨by omega, by omega⟩
      have hcond1 :
          n00 ≤ a - 1 ∧ n11 ≤ b - 1 ∧ a - 1 - n00 = b - 1 - n11 ∧
            a - 1 - n00 ≤ d ∧ a - 1 + (b - 1) + 2 * (d - (a - 1 - n00)) ≤ m :=
        ⟨by omega, by omega, by omega, by omega, by omega⟩
      have hsub1 : m - (a - 1 + (b - 1)) = c := by omega
      have hu1_eq : a - 1 - n00 = u - 1 := by omega
      have hd1_eq : d - (u - 1) = d + 1 - u := by omega
      have hfac_a : (a : ℝ) * (Nat.factorial (a - 1) : ℝ) = (Nat.factorial a : ℝ) := by
        obtain ⟨a', ha'⟩ : ∃ a' : ℕ, a = a' + 1 := ⟨a - 1, by omega⟩
        rw [ha', Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
      have hfac_b : (b : ℝ) * (Nat.factorial (b - 1) : ℝ) = (Nat.factorial b : ℝ) := by
        obtain ⟨b', hb'⟩ : ∃ b' : ℕ, b = b' + 1 := ⟨b - 1, by omega⟩
        rw [hb', Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
      have hterm1 :
          (if 1 ≤ a ∧ 1 ≤ b then (a : ℝ) * (b : ℝ) * fMon m (a - 1) (b - 1) d n00 n11 else 0) =
            ((-1 : ℝ) ^ (d + 1 - u)) * (Nat.choose d (u - 1) : ℝ) *
              (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial c : ℝ) := by
        rw [ite_eq_left hab1]
        unfold fMon
        rw [ite_eq_left hcond1, hsub1, hu1_eq, hd1_eq]
        calc
          (a : ℝ) * (b : ℝ) *
              ((-1 : ℝ) ^ (d + 1 - u) * (Nat.choose d (u - 1) : ℝ) *
                (Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ) *
                (Nat.factorial c : ℝ)) =
            ((-1 : ℝ) ^ (d + 1 - u)) * (Nat.choose d (u - 1) : ℝ) *
              ((a : ℝ) * (Nat.factorial (a - 1) : ℝ)) *
              ((b : ℝ) * (Nat.factorial (b - 1) : ℝ)) * (Nat.factorial c : ℝ) := by ring
          _ = _ := by rw [hfac_a, hfac_b]
      rw [hterm1]
      by_cases hud : u ≤ d
      · have hc2 : 2 ≤ c := by omega
        have hcond2 : n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d ∧
            a + b + 2 * (d - (a - n00)) ≤ m := ⟨ha0, hb0, huv, hud, by omega⟩
        have hsub_c : m - (a + b) = c - 2 := by omega
        have hfac_c : (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (Nat.factorial (c - 2) : ℝ) =
            (Nat.factorial c : ℝ) := by
          obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c = c' + 2 := ⟨c - 2, by omega⟩
          rw [hc', show c' + 2 - 1 = c' + 1 from rfl, show c' + 2 - 2 = c' from rfl,
            Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hpow : (-1 : ℝ) ^ (d + 1 - u) = -((-1 : ℝ) ^ (d - u)) := by
          rw [show d + 1 - u = (d - u) + 1 by omega, pow_succ]; ring
        have hchoose : (Nat.choose (d + 1) u : ℝ) =
            (Nat.choose d (u - 1) : ℝ) + (Nat.choose d u : ℝ) := by
          obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u = u' + 1 := ⟨u - 1, by omega⟩
          rw [hu', Nat.add_sub_cancel, Nat.choose_succ_succ]; push_cast; ring
        rw [ite_eq_left hc2]
        unfold fMon
        rw [ite_eq_left hcond2, hsub_c]
        change (-1 : ℝ) ^ (d + 1 - u) * (Nat.choose d (u - 1) : ℝ) *
            (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial c : ℝ) -
          (c : ℝ) * ((c - 1 : ℕ) : ℝ) *
            ((-1 : ℝ) ^ (d - u) * (Nat.choose d u : ℝ) *
              (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (c - 2) : ℝ)) = _
        have hmul_c :
            (c : ℝ) * ((c - 1 : ℕ) : ℝ) *
              ((-1 : ℝ) ^ (d - u) * (Nat.choose d u : ℝ) *
                (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (c - 2) : ℝ)) =
            (-1 : ℝ) ^ (d - u) * (Nat.choose d u : ℝ) *
              (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial c : ℝ) := by
          calc
            _ = (-1 : ℝ) ^ (d - u) * (Nat.choose d u : ℝ) *
                  (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) *
                  ((c : ℝ) * ((c - 1 : ℕ) : ℝ) * (Nat.factorial (c - 2) : ℝ)) := by ring
            _ = _ := by rw [hfac_c]
        rw [hmul_c, hchoose, hpow]
        ring
      · have hud_eq : u = d + 1 := by omega
        have hterm2 :
            (if 2 ≤ c then (c : ℝ) * ((c - 1 : ℕ) : ℝ) * fMon m a b d n00 n11 else 0) = 0 := by
          by_cases hc2 : 2 ≤ c
          · rw [ite_eq_left hc2]
            unfold fMon
            have hnot2 : ¬(n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d ∧
                a + b + 2 * (d - (a - n00)) ≤ m) := by
              intro h; exact hud h.2.2.2.1
            rw [ite_eq_right hnot2, mul_zero]
          · exact ite_eq_right hc2
        rw [hterm2, sub_zero, hud_eq, Nat.add_sub_cancel, Nat.sub_self,
          Nat.choose_self, Nat.choose_self]
  · have hnotR : ¬(n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d + 1 ∧
        a + b + 2 * (d + 1 - (a - n00)) ≤ m + 2) :=
      fun ⟨h1, h2, h3, h4, _⟩ => hvalid ⟨h1, h2, h3, h4⟩
    have hRHS0 : fMon (m + 2) a b (d + 1) n00 n11 = 0 := by
      unfold fMon; exact ite_eq_right hnotR
    have hterm1 :
        (if 1 ≤ a ∧ 1 ≤ b then (a : ℝ) * (b : ℝ) * fMon m (a - 1) (b - 1) d n00 n11 else 0) = 0 := by
      by_cases hab1 : 1 ≤ a ∧ 1 ≤ b
      · rw [ite_eq_left hab1]
        unfold fMon
        have hnot1 : ¬(n00 ≤ a - 1 ∧ n11 ≤ b - 1 ∧ a - 1 - n00 = b - 1 - n11 ∧
            a - 1 - n00 ≤ d ∧ a - 1 + (b - 1) + 2 * (d - (a - 1 - n00)) ≤ m) := by
          rintro ⟨h1, h2, h3, h4, _⟩
          exact hvalid ⟨by omega, by omega, by omega, by omega⟩
        rw [ite_eq_right hnot1, mul_zero]
      · exact ite_eq_right hab1
    have hterm2 :
        (if 2 ≤ c then (c : ℝ) * ((c - 1 : ℕ) : ℝ) * fMon m a b d n00 n11 else 0) = 0 := by
      by_cases hc2 : 2 ≤ c
      · rw [ite_eq_left hc2]
        unfold fMon
        have hnot2 : ¬(n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d ∧
            a + b + 2 * (d - (a - n00)) ≤ m) := by
          rintro ⟨h1, h2, h3, h4, _⟩
          exact hvalid ⟨h1, h2, h3, by omega⟩
        rw [ite_eq_right hnot2, mul_zero]
      · exact ite_eq_right hc2
    rw [hterm1, hterm2, sub_zero, hRHS0]

theorem fMon_pascal_diff {m a b d n00 n11 : ℕ} (hsz : 2 * (d + 1) + n00 + n11 ≤ m) :
    fMon m a b (d + 1) n00 n11 =
      fMon m a b d (n00 + 1) (n11 + 1) - fMon m a b d n00 n11 := by
  by_cases hvalid : n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d + 1
  · obtain ⟨ha0, hb0, huv, hud1⟩ := hvalid
    let u := a - n00
    have hL :
        fMon m a b (d + 1) n00 n11 =
          ((-1 : ℝ) ^ (d + 1 - u)) * (Nat.choose (d + 1) u : ℝ) *
            (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (m - (a + b)) : ℝ) := by
      unfold fMon
      exact ite_eq_left ⟨ha0, hb0, huv, hud1, by omega⟩
    rw [hL]
    by_cases hu0 : u = 0
    · have hnot1 : ¬(n00 + 1 ≤ a ∧ n11 + 1 ≤ b ∧ a - (n00 + 1) = b - (n11 + 1) ∧
          a - (n00 + 1) ≤ d ∧ a + b + 2 * (d - (a - (n00 + 1))) ≤ m) := by
        intro h; omega
      have h1 : fMon m a b d (n00 + 1) (n11 + 1) = 0 := by
        unfold fMon; exact ite_eq_right hnot1
      have h2 : fMon m a b d n00 n11 =
          ((-1 : ℝ) ^ d) * (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) *
            (Nat.factorial (m - (a + b)) : ℝ) := by
        unfold fMon
        rw [ite_eq_left ⟨ha0, hb0, huv, by omega, by omega⟩]
        have hu_sub : a - n00 = 0 := hu0
        rw [hu_sub]; simp
      rw [h1, h2, hu0, zero_sub]
      simp [pow_succ]
    · by_cases hud : u ≤ d
      · have h1 : fMon m a b d (n00 + 1) (n11 + 1) =
            ((-1 : ℝ) ^ (d + 1 - u)) * (Nat.choose d (u - 1) : ℝ) *
              (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) *
              (Nat.factorial (m - (a + b)) : ℝ) := by
          unfold fMon
          rw [ite_eq_left ⟨by omega, by omega, by omega, by omega, by omega⟩]
          have hsub1 : a - (n00 + 1) = u - 1 := by omega
          have hsub2 : d - (u - 1) = d + 1 - u := by omega
          rw [hsub1, hsub2]
        have h2 : fMon m a b d n00 n11 =
            ((-1 : ℝ) ^ (d - u)) * (Nat.choose d u : ℝ) *
              (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) *
              (Nat.factorial (m - (a + b)) : ℝ) := by
          unfold fMon
          rw [ite_eq_left ⟨ha0, hb0, huv, hud, by omega⟩]
        have hpow : (-1 : ℝ) ^ (d + 1 - u) = -((-1 : ℝ) ^ (d - u)) := by
          rw [show d + 1 - u = (d - u) + 1 by omega, pow_succ]; ring
        have hchoose : (Nat.choose (d + 1) u : ℝ) =
            (Nat.choose d (u - 1) : ℝ) + (Nat.choose d u : ℝ) := by
          obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u = u' + 1 := ⟨u - 1, by omega⟩
          rw [hu', Nat.add_sub_cancel, Nat.choose_succ_succ]; push_cast; ring
        rw [h1, h2, hchoose, hpow]; ring
      · have hud_eq : u = d + 1 := by omega
        have h1 : fMon m a b d (n00 + 1) (n11 + 1) =
            (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) *
              (Nat.factorial (m - (a + b)) : ℝ) := by
          unfold fMon
          rw [ite_eq_left ⟨by omega, by omega, by omega, by omega, by omega⟩]
          have hsub1 : a - (n00 + 1) = d := by omega
          rw [hsub1]; simp
        have hnot2 : ¬(n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d ∧
            a + b + 2 * (d - (a - n00)) ≤ m) := fun h => hud h.2.2.2.1
        have h2 : fMon m a b d n00 n11 = 0 := by
          unfold fMon; exact ite_eq_right hnot2
        rw [h1, h2, hud_eq, sub_zero, Nat.sub_self, Nat.choose_self]; simp
  · have hnotL : ¬(n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d + 1 ∧
        a + b + 2 * (d + 1 - (a - n00)) ≤ m) :=
      fun ⟨h1, h2, h3, h4, _⟩ => hvalid ⟨h1, h2, h3, h4⟩
    have hnot1 : ¬(n00 + 1 ≤ a ∧ n11 + 1 ≤ b ∧ a - (n00 + 1) = b - (n11 + 1) ∧
        a - (n00 + 1) ≤ d ∧ a + b + 2 * (d - (a - (n00 + 1))) ≤ m) :=
      fun ⟨h1, h2, h3, h4, _⟩ => hvalid ⟨by omega, by omega, by omega, by omega⟩
    have hnot2 : ¬(n00 ≤ a ∧ n11 ≤ b ∧ a - n00 = b - n11 ∧ a - n00 ≤ d ∧
        a + b + 2 * (d - (a - n00)) ≤ m) :=
      fun ⟨h1, h2, h3, h4, _⟩ => hvalid ⟨h1, h2, h3, by omega⟩
    unfold fMon
    rw [ite_eq_right hnotL, ite_eq_right hnot1, ite_eq_right hnot2, sub_zero]

/-! #### `d = 0` single-site permutation sum and inductive evaluation on aligned `orderEmbOfFin` -/

private theorem card_filter_swap_succ {m : ℕ} (r₀ : Fin (m + 1)) (P : Fin (m + 1) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun z : Fin m => P (Equiv.swap 0 r₀ z.succ)).card =
      if P r₀ then (Finset.univ.filter P).card - 1 else (Finset.univ.filter P).card := by
  let emb : Fin m → Fin (m + 1) := fun z => Equiv.swap 0 r₀ z.succ
  have hinj : Function.Injective emb :=
    (Equiv.swap 0 r₀).injective.comp (Fin.succ_injective m)
  have himg :
      (Finset.univ.filter fun z : Fin m => P (emb z)).image emb =
        (Finset.univ.filter P).erase r₀ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, emb]
    refine ⟨fun ⟨z, hzP, hzy⟩ => ?_, fun ⟨hy_ne, hyP⟩ => ?_⟩
    · refine ⟨?_, hzy ▸ hzP⟩
      intro hyr
      rw [hyr] at hzy
      have h0 : z.succ = 0 := (Equiv.swap 0 r₀).injective (by simpa using hzy)
      exact Fin.succ_ne_zero z h0
    · have hsw_ne0 : Equiv.swap 0 r₀ y ≠ 0 := by
        intro h0
        have := congrArg (Equiv.swap 0 r₀) h0
        simp at this
        exact hy_ne this
      refine ⟨(Equiv.swap 0 r₀ y).pred hsw_ne0, ?_, ?_⟩
      · simpa [Fin.succ_pred] using hyP
      · simp [Fin.succ_pred]
  have hcard := Finset.card_image_of_injective
    (Finset.univ.filter fun z : Fin m => P (emb z)) hinj
  rw [himg] at hcard
  rw [← hcard]
  by_cases hP : P r₀
  · rw [ite_eq_left hP]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hP⟩)
  · rw [ite_eq_right hP]
    rw [Finset.erase_eq_of_notMem fun h => hP (Finset.mem_filter.mp h).2]

private theorem sum_perm_monPairVal :
    ∀ (m a b : ℕ), a + b ≤ m → ∀ (pA pB : Fin m → Fin 2),
      (∑ σ : Equiv.Perm (Fin m),
        ∏ n : Fin m, monPairVal a b n.1 (pA (σ n)).1 (pB (σ n)).1) =
      if (Finset.univ.filter fun r : Fin m => (pA r).1 = 0 ∧ (pB r).1 = 0).card = a ∧
         (Finset.univ.filter fun r : Fin m => (pA r).1 = 1 ∧ (pB r).1 = 1).card = b then
        (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (m - (a + b)) : ℝ)
      else 0
  | 0, a, b, hab, pA, pB => by
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      simp
  | m + 1, a, b, hab, pA, pB => by
      rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
      let S00 := Finset.univ.filter fun r : Fin (m + 1) => (pA r).1 = 0 ∧ (pB r).1 = 0
      let S11 := Finset.univ.filter fun r : Fin (m + 1) => (pA r).1 = 1 ∧ (pB r).1 = 1
      change (∑ r₀ : Fin (m + 1), ∑ e : Equiv.Perm (Fin m),
        ∏ n : Fin (m + 1),
          monPairVal a b n.1 (pA (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1
            (pB (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1) =
        if S00.card = a ∧ S11.card = b then
          (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (m + 1 - (a + b)) : ℝ)
        else 0
      cases a with
      | zero =>
          cases b with
          | zero =>
              let Scross := Finset.univ.filter fun r : Fin (m + 1) => (pA r).1 ≠ (pB r).1
              have hpart : S00.card + S11.card + Scross.card = m + 1 := by
                have h1 := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin (m + 1))))
                  (fun r : Fin (m + 1) => (pA r).1 = (pB r).1)
                have h2 :
                    (Finset.univ.filter fun r : Fin (m + 1) => (pA r).1 = (pB r).1) =
                      S00 ∪ S11 := by
                  ext r
                  have ha2 : (pA r).1 = 0 ∨ (pA r).1 = 1 := by have := (pA r).2; omega
                  have hb2 : (pB r).1 = 0 ∨ (pB r).1 = 1 := by have := (pB r).2; omega
                  simp only [S00, S11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                    true_and]
                  rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;>
                    simp [ha2, hb2]
                have hdisj : Disjoint S00 S11 :=
                  Finset.disjoint_left.mpr fun r hr1 hr2 => by
                    have h0 := (Finset.mem_filter.mp hr1).2.1
                    have h1' := (Finset.mem_filter.mp hr2).2.1
                    omega
                rw [h2, Finset.card_union_of_disjoint hdisj] at h1
                simpa [Scross] using h1
              have hper_r (r₀ : Fin (m + 1)) :
                  (∑ e : Equiv.Perm (Fin m),
                    ∏ n : Fin (m + 1),
                      monPairVal 0 0 n.1 (pA (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1
                        (pB (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1) =
                  if r₀ ∈ Scross then
                    (if S00.card = 0 ∧ S11.card = 0 then (Nat.factorial m : ℝ) else 0)
                  else 0 := by
                have hsplit (e : Equiv.Perm (Fin m)) :
                    (∏ n : Fin (m + 1),
                      monPairVal 0 0 n.1 (pA (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1
                        (pB (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1) =
                    (if (pA r₀).1 ≠ (pB r₀).1 then (1 : ℝ) else 0) *
                      ∏ x : Fin m,
                        monPairVal 0 0 x.1 (pA (Equiv.swap 0 r₀ (e x).succ)).1
                          (pB (Equiv.swap 0 r₀ (e x).succ)).1 := by
                  rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
                  refine congrArg₂ (· * ·) ?_ ?_
                  · simp [monPairVal]
                  · refine Finset.prod_congr rfl fun x _ => ?_
                    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
                    simp [monPairVal]
                simp_rw [hsplit, ← Finset.mul_sum]
                by_cases hrc : r₀ ∈ Scross
                · have hne : (pA r₀).1 ≠ (pB r₀).1 := (Finset.mem_filter.mp hrc).2
                  rw [ite_eq_left hrc, ite_eq_left hne, one_mul]
                  let pA' : Fin m → Fin 2 := fun z => pA (Equiv.swap 0 r₀ z.succ)
                  let pB' : Fin m → Fin 2 := fun z => pB (Equiv.swap 0 r₀ z.succ)
                  have hih := sum_perm_monPairVal m 0 0 (Nat.zero_le m) pA' pB'
                  dsimp only [pA', pB'] at hih
                  rw [hih]
                  have hc00 := card_filter_swap_succ r₀
                    (fun r : Fin (m + 1) => (pA r).1 = 0 ∧ (pB r).1 = 0)
                  have hc11 := card_filter_swap_succ r₀
                    (fun r : Fin (m + 1) => (pA r).1 = 1 ∧ (pB r).1 = 1)
                  have hn00 : ¬((pA r₀).1 = 0 ∧ (pB r₀).1 = 0) := fun h => hne (h.1.trans h.2.symm)
                  have hn11 : ¬((pA r₀).1 = 1 ∧ (pB r₀).1 = 1) := fun h => hne (h.1.trans h.2.symm)
                  rw [ite_eq_right hn00] at hc00
                  rw [ite_eq_right hn11] at hc11
                  change (if (Finset.univ.filter fun z : Fin m =>
                        (pA (Equiv.swap 0 r₀ z.succ)).1 = 0 ∧
                          (pB (Equiv.swap 0 r₀ z.succ)).1 = 0).card = 0 ∧
                      (Finset.univ.filter fun z : Fin m =>
                        (pA (Equiv.swap 0 r₀ z.succ)).1 = 1 ∧
                          (pB (Equiv.swap 0 r₀ z.succ)).1 = 1).card = 0
                    then _ else 0) = _
                  rw [hc00, hc11]
                  simp [S00, S11]
                · have hnot : ¬((pA r₀).1 ≠ (pB r₀).1) := fun h =>
                    hrc (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, h⟩)
                  rw [ite_eq_right hrc, ite_eq_right hnot, zero_mul]
              simp_rw [hper_r, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
                nsmul_eq_mul]
              by_cases h00 : S00.card = 0 ∧ S11.card = 0
              · rw [ite_eq_left h00, ite_eq_left h00]
                have hSc : Scross.card = m + 1 := by omega
                rw [hSc]
                simp [Nat.factorial_succ]
              · rw [ite_eq_right h00, ite_eq_right h00, mul_zero]
          | succ b' =>
              have hper_r (r₀ : Fin (m + 1)) :
                  (∑ e : Equiv.Perm (Fin m),
                    ∏ n : Fin (m + 1),
                      monPairVal 0 (b' + 1) n.1 (pA (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1
                        (pB (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1) =
                  if r₀ ∈ S11 then
                    (if S00.card = 0 ∧ S11.card = b' + 1 then
                      (Nat.factorial b' : ℝ) * (Nat.factorial (m - b') : ℝ)
                     else 0)
                  else 0 := by
                have hsplit (e : Equiv.Perm (Fin m)) :
                    (∏ n : Fin (m + 1),
                      monPairVal 0 (b' + 1) n.1 (pA (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1
                        (pB (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1) =
                    (if (pA r₀).1 = 1 ∧ (pB r₀).1 = 1 then (1 : ℝ) else 0) *
                      ∏ x : Fin m,
                        monPairVal 0 b' x.1 (pA (Equiv.swap 0 r₀ (e x).succ)).1
                          (pB (Equiv.swap 0 r₀ (e x).succ)).1 := by
                  rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
                  refine congrArg₂ (· * ·) ?_ ?_
                  · simp [monPairVal]
                  · refine Finset.prod_congr rfl fun x _ => ?_
                    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
                    unfold monPairVal
                    simp only [Nat.not_lt_zero, ↓reduceIte, zero_add, Fin.val_succ,
                      add_lt_add_iff_right]
                simp_rw [hsplit, ← Finset.mul_sum]
                by_cases hr11 : r₀ ∈ S11
                · have h11 : (pA r₀).1 = 1 ∧ (pB r₀).1 = 1 := (Finset.mem_filter.mp hr11).2
                  rw [ite_eq_left hr11, ite_eq_left h11, one_mul]
                  let pA' : Fin m → Fin 2 := fun z => pA (Equiv.swap 0 r₀ z.succ)
                  let pB' : Fin m → Fin 2 := fun z => pB (Equiv.swap 0 r₀ z.succ)
                  have hih := sum_perm_monPairVal m 0 b' (by omega) pA' pB'
                  dsimp only [pA', pB'] at hih
                  rw [hih]
                  have hc00 := card_filter_swap_succ r₀
                    (fun r : Fin (m + 1) => (pA r).1 = 0 ∧ (pB r).1 = 0)
                  have hc11 := card_filter_swap_succ r₀
                    (fun r : Fin (m + 1) => (pA r).1 = 1 ∧ (pB r).1 = 1)
                  have hn00 : ¬((pA r₀).1 = 0 ∧ (pB r₀).1 = 0) := by omega
                  rw [ite_eq_right hn00] at hc00
                  rw [ite_eq_left h11] at hc11
                  have hpos11 : 1 ≤ S11.card := Finset.one_le_card.mpr ⟨r₀, hr11⟩
                  have hiff : (S00.card = 0 ∧ S11.card - 1 = b') ↔
                      (S00.card = 0 ∧ S11.card = b' + 1) := by omega
                  change (if (Finset.univ.filter fun z : Fin m =>
                        (pA (Equiv.swap 0 r₀ z.succ)).1 = 0 ∧
                          (pB (Equiv.swap 0 r₀ z.succ)).1 = 0).card = 0 ∧
                      (Finset.univ.filter fun z : Fin m =>
                        (pA (Equiv.swap 0 r₀ z.succ)).1 = 1 ∧
                          (pB (Equiv.swap 0 r₀ z.succ)).1 = 1).card = b'
                    then _ else 0) = _
                  rw [hc00, hc11]
                  change (if S00.card = 0 ∧ S11.card - 1 = b' then _ else 0) = _
                  by_cases hc : S00.card = 0 ∧ S11.card = b' + 1
                  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; simp
                  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
                · have hnot : ¬((pA r₀).1 = 1 ∧ (pB r₀).1 = 1) := fun h =>
                    hr11 (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, h⟩)
                  rw [ite_eq_right hr11, ite_eq_right hnot, zero_mul]
              simp_rw [hper_r, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
                nsmul_eq_mul]
              by_cases hc : S00.card = 0 ∧ S11.card = b' + 1
              · rw [ite_eq_left hc, ite_eq_left hc, hc.2, zero_add,
                  show m + 1 - (b' + 1) = m - b' by omega, Nat.factorial_succ]
                push_cast; simp; ring
              · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
      | succ a' =>
          have hper_r (r₀ : Fin (m + 1)) :
              (∑ e : Equiv.Perm (Fin m),
                ∏ n : Fin (m + 1),
                  monPairVal (a' + 1) b n.1 (pA (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1
                    (pB (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1) =
              if r₀ ∈ S00 then
                (if S00.card = a' + 1 ∧ S11.card = b then
                  (Nat.factorial a' : ℝ) * (Nat.factorial b : ℝ) *
                    (Nat.factorial (m - (a' + b)) : ℝ)
                 else 0)
              else 0 := by
            have hsplit (e : Equiv.Perm (Fin m)) :
                (∏ n : Fin (m + 1),
                  monPairVal (a' + 1) b n.1 (pA (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1
                    (pB (Equiv.Perm.decomposeFin.symm (r₀, e) n)).1) =
                (if (pA r₀).1 = 0 ∧ (pB r₀).1 = 0 then (1 : ℝ) else 0) *
                  ∏ x : Fin m,
                    monPairVal a' b x.1 (pA (Equiv.swap 0 r₀ (e x).succ)).1
                      (pB (Equiv.swap 0 r₀ (e x).succ)).1 := by
              rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
              refine congrArg₂ (· * ·) ?_ ?_
              · unfold monPairVal; simp
              · refine Finset.prod_congr rfl fun x _ => ?_
                rw [Equiv.Perm.decomposeFin_symm_apply_succ]
                unfold monPairVal
                have hadd : a' + 1 + b = (a' + b) + 1 := by omega
                simp only [Fin.val_succ, hadd, add_lt_add_iff_right]
            simp_rw [hsplit, ← Finset.mul_sum]
            by_cases hr00 : r₀ ∈ S00
            · have h00 : (pA r₀).1 = 0 ∧ (pB r₀).1 = 0 := (Finset.mem_filter.mp hr00).2
              rw [ite_eq_left hr00, ite_eq_left h00, one_mul]
              let pA' : Fin m → Fin 2 := fun z => pA (Equiv.swap 0 r₀ z.succ)
              let pB' : Fin m → Fin 2 := fun z => pB (Equiv.swap 0 r₀ z.succ)
              have hih := sum_perm_monPairVal m a' b (by omega) pA' pB'
              dsimp only [pA', pB'] at hih
              rw [hih]
              have hc00 := card_filter_swap_succ r₀
                (fun r : Fin (m + 1) => (pA r).1 = 0 ∧ (pB r).1 = 0)
              have hc11 := card_filter_swap_succ r₀
                (fun r : Fin (m + 1) => (pA r).1 = 1 ∧ (pB r).1 = 1)
              have hn11 : ¬((pA r₀).1 = 1 ∧ (pB r₀).1 = 1) := by omega
              rw [ite_eq_left h00] at hc00
              rw [ite_eq_right hn11] at hc11
              have hpos00 : 1 ≤ S00.card := Finset.one_le_card.mpr ⟨r₀, hr00⟩
              have hiff : (S00.card - 1 = a' ∧ S11.card = b) ↔
                  (S00.card = a' + 1 ∧ S11.card = b) := by omega
              change (if (Finset.univ.filter fun z : Fin m =>
                    (pA (Equiv.swap 0 r₀ z.succ)).1 = 0 ∧
                      (pB (Equiv.swap 0 r₀ z.succ)).1 = 0).card = a' ∧
                  (Finset.univ.filter fun z : Fin m =>
                    (pA (Equiv.swap 0 r₀ z.succ)).1 = 1 ∧
                      (pB (Equiv.swap 0 r₀ z.succ)).1 = 1).card = b
                then _ else 0) = _
              rw [hc00, hc11]
              change (if S00.card - 1 = a' ∧ S11.card = b then _ else 0) = _
              by_cases hc : S00.card = a' + 1 ∧ S11.card = b
              · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
              · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
            · have hnot : ¬((pA r₀).1 = 0 ∧ (pB r₀).1 = 0) := fun h =>
                hr00 (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, h⟩)
              rw [ite_eq_right hr00, ite_eq_right hnot, zero_mul]
          simp_rw [hper_r, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul]
          by_cases hc : S00.card = a' + 1 ∧ S11.card = b
          · rw [ite_eq_left hc, ite_eq_left hc, hc.1,
              show m + 1 - (a' + 1 + b) = m - (a' + b) by omega, Nat.factorial_succ]
            push_cast; ring
          · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]

/-! #### Site alignment of `orderEmbOfFin` and double-site reduction -/

private theorem card_filter_lt_two_mul_site {g : ℕ} (X : Finset (Fin (2 * g))) (t : ℕ) :
    (X.filter fun c : Fin (2 * g) => c.1 < 2 * t).card =
      ∑ s ∈ Finset.univ.filter (fun s : Fin g => s.1 < t), codeSiteCount g X s := by
  let siteOf (c : Fin (2 * g)) : Fin g := ⟨c.1 / 2, by omega⟩
  have hmaps :
      ∀ c ∈ X.filter (fun c : Fin (2 * g) => c.1 < 2 * t),
        siteOf c ∈ Finset.univ.filter (fun s : Fin g => s.1 < t) := by
    intro c hc
    have hlt : c.1 < 2 * t := (Finset.mem_filter.mp hc).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, siteOf]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hst : s.1 < t := (Finset.mem_filter.mp hs).2
  let c₀ : Fin (2 * g) := ⟨2 * s.1, by omega⟩
  let c₁ : Fin (2 * g) := ⟨2 * s.1 + 1, by omega⟩
  have hne01 : c₀ ≠ c₁ := Fin.ne_of_val_ne (by dsimp [c₀, c₁]; omega)
  have hfib :
      (X.filter (fun c : Fin (2 * g) => c.1 < 2 * t)).filter (fun c => siteOf c = s) =
        ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      siteOf, Fin.ext_iff, c₀, c₁]
    refine ⟨fun ⟨⟨hcX, _⟩, hdiv⟩ => ⟨by omega, hcX⟩, fun ⟨hor, hcX⟩ => ?_⟩
    rcases hor with h0 | h1 <;> exact ⟨⟨hcX, by omega⟩, by omega⟩
  rw [hfib]
  unfold codeSiteCount
  change (({c₀, c₁} : Finset (Fin (2 * g))) ∩ X).card =
    (if c₀ ∈ X then 1 else 0) + (if c₁ ∈ X then 1 else 0)
  by_cases h0 : c₀ ∈ X <;> by_cases h1 : c₁ ∈ X
  · have hEq' : ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X = {c₀, c₁} :=
      Finset.inter_eq_left.mpr fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact h0
        · rw [Finset.mem_singleton.mp hx1]; exact h1
    rw [hEq', Finset.card_pair hne01, ite_eq_left h0, ite_eq_left h1]
  · have hEq' : ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X = {c₀} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hor, hxX⟩ => ?_, fun h => ?_⟩
      · rcases hor with rfl | rfl
        · rfl
        · exact False.elim (h1 hxX)
      · subst h; exact ⟨Or.inl rfl, h0⟩
    rw [hEq', Finset.card_singleton, ite_eq_left h0, ite_eq_right h1]
  · have hEq' : ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X = {c₁} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hor, hxX⟩ => ?_, fun h => ?_⟩
      · rcases hor with rfl | rfl
        · exact False.elim (h0 hxX)
        · rfl
      · subst h; exact ⟨Or.inr rfl, h1⟩
    rw [hEq', Finset.card_singleton, ite_eq_right h0, ite_eq_left h1]
  · have hEq' : ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hxX⟩
      · exact h0 hxX
      · exact h1 hxX
    rw [hEq', Finset.card_empty, ite_eq_right h0, ite_eq_right h1]

private theorem orderEmbOfFin_lt_card {α : Type*} [LinearOrder α] (X : Finset α) {m : ℕ}
    (hX : X.card = m) (r : Fin m) :
    (X.filter fun c => c < X.orderEmbOfFin hX r).card = r.1 := by
  let emb : Fin r.1 → α := fun j => X.orderEmbOfFin hX ⟨j.1, Nat.lt_trans j.2 r.2⟩
  have hinj : Function.Injective emb := fun j₁ j₂ h =>
    Fin.ext (congrArg (Fin.val : Fin m → ℕ) ((X.orderEmbOfFin hX).injective h))
  have himg : (Finset.univ.image emb) = X.filter (fun c => c < X.orderEmbOfFin hX r) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨hcX, hlt⟩ => ?_⟩
    · rw [← hj]
      refine ⟨Finset.orderEmbOfFin_mem X hX _, ?_⟩
      exact (X.orderEmbOfFin hX).strictMono (Fin.mk_lt_mk.mpr j.2)
    · have hmem_range : c ∈ Set.range (X.orderEmbOfFin hX) := by
        rw [Finset.range_orderEmbOfFin]; exact hcX
      obtain ⟨k, rfl⟩ := hmem_range
      have hkr : k < r := (X.orderEmbOfFin hX).strictMono.lt_iff_lt.mp hlt
      exact ⟨⟨k.1, hkr⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem threshold_le_orderEmbOfFin_iff {g m : ℕ} (X : Finset (Fin (2 * g)))
    (hX : X.card = m) (r : Fin m) (T : ℕ) :
    T ≤ (X.orderEmbOfFin hX r).1 ↔ (X.filter fun c : Fin (2 * g) => c.1 < T).card ≤ r.1 := by
  refine ⟨fun hle => ?_, fun hcard => ?_⟩
  · rw [← orderEmbOfFin_lt_card X hX r]
    refine Finset.card_le_card fun c hc => ?_
    have ⟨hcX, hlt⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hcX, Fin.lt_def.mpr (Nat.lt_of_lt_of_le hlt hle)⟩
  · by_contra hnot
    have hltT : (X.orderEmbOfFin hX r).1 < T := by omega
    let emb : Fin (r.1 + 1) → Fin (2 * g) :=
      fun j => X.orderEmbOfFin hX ⟨j.1, by omega⟩
    have hinj : Function.Injective emb := fun j₁ j₂ h =>
      Fin.ext (congrArg (Fin.val : Fin m → ℕ) ((X.orderEmbOfFin hX).injective h))
    have hsub : Finset.univ.image emb ⊆ X.filter (fun c : Fin (2 * g) => c.1 < T) := by
      intro c hc
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem X hX _, ?_⟩
      have hj_le : (⟨j.1, by omega⟩ : Fin m) ≤ r := Fin.le_def.mpr (Nat.le_of_lt_succ j.2)
      have hval_le : (emb j).1 ≤ (X.orderEmbOfFin hX r).1 :=
        (X.orderEmbOfFin hX).monotone hj_le
      omega
    have hle_card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle_card
    omega

private theorem orderEmbOfFin_site_eq {g m : ℕ} (SA SB : Finset (Fin (2 * g)))
    (hSA : SA.card = m) (hSB : SB.card = m)
    (hsite : ∀ s : Fin g, codeSiteCount g SA s = codeSiteCount g SB s) (r : Fin m) :
    (SA.orderEmbOfFin hSA r).1 / 2 = (SB.orderEmbOfFin hSB r).1 / 2 := by
  have hle_iff (t : ℕ) : t ≤ (SA.orderEmbOfFin hSA r).1 / 2 ↔
      t ≤ (SB.orderEmbOfFin hSB r).1 / 2 := by
    have hdivA : t ≤ (SA.orderEmbOfFin hSA r).1 / 2 ↔ 2 * t ≤ (SA.orderEmbOfFin hSA r).1 := by
      omega
    have hdivB : t ≤ (SB.orderEmbOfFin hSB r).1 / 2 ↔ 2 * t ≤ (SB.orderEmbOfFin hSB r).1 := by
      omega
    rw [hdivA, hdivB, threshold_le_orderEmbOfFin_iff SA hSA r (2 * t),
      threshold_le_orderEmbOfFin_iff SB hSB r (2 * t),
      card_filter_lt_two_mul_site SA t, card_filter_lt_two_mul_site SB t]
    have hsum :
        (∑ s ∈ Finset.univ.filter (fun s : Fin g => s.1 < t), codeSiteCount g SA s) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin g => s.1 < t), codeSiteCount g SB s :=
      Finset.sum_congr rfl fun s _ => hsite s
    rw [hsum]
  have h1 := (hle_iff ((SA.orderEmbOfFin hSA r).1 / 2)).mp (le_refl _)
  have h2 := (hle_iff ((SB.orderEmbOfFin hSB r).1 / 2)).mpr (le_refl _)
  omega

private def skipTwoVal2 (nmin nmax r : ℕ) : ℕ :=
  if r < nmin then r
  else if r + 1 < nmax then r + 1
  else r + 2

private theorem ite_skipTwoVal2_ab {α : Type*} (x₀ x₁ x₂ : α)
    {a b n₀ n₁ : ℕ} (hn0 : n₀ < a) (hn1a : a ≤ n₁) (hn1b : n₁ < a + b) (r : ℕ) :
    (if skipTwoVal2 n₀ n₁ r < a then x₀
     else if skipTwoVal2 n₀ n₁ r < a + b then x₁ else x₂) =
    (if r < a - 1 then x₀ else if r < a - 1 + (b - 1) then x₁ else x₂) := by
  by_cases h1 : r < n₀
  · have hsk : skipTwoVal2 n₀ n₁ r = r := by unfold skipTwoVal2; exact ite_eq_left h1
    rw [hsk]
    have ha1 : r < a := Nat.lt_trans h1 hn0
    have ha2 : r < a - 1 := by omega
    rw [ite_eq_left ha1, ite_eq_left ha2]
  · by_cases h2 : r + 1 < n₁
    · have hsk : skipTwoVal2 n₀ n₁ r = r + 1 := by
        unfold skipTwoVal2; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hsk]
      by_cases ha : r + 1 < a
      · have ha' : r < a - 1 := by omega
        rw [ite_eq_left ha, ite_eq_left ha']
      · have ha' : ¬(r < a - 1) := by omega
        have hab1 : r + 1 < a + b := Nat.lt_trans h2 hn1b
        have hab2 : r < a - 1 + (b - 1) := by omega
        rw [ite_eq_right ha, ite_eq_left hab1, ite_eq_right ha', ite_eq_left hab2]
    · have hsk : skipTwoVal2 n₀ n₁ r = r + 2 := by
        unfold skipTwoVal2; rw [ite_eq_right h1, ite_eq_right h2]
      rw [hsk]
      have ha1 : ¬(r + 2 < a) := by omega
      have ha2 : ¬(r < a - 1) := by omega
      rw [ite_eq_right ha1, ite_eq_right ha2]
      by_cases hab1 : r + 2 < a + b
      · have hab2 : r < a - 1 + (b - 1) := by omega
        rw [ite_eq_left hab1, ite_eq_left hab2]
      · have hab2 : ¬(r < a - 1 + (b - 1)) := by omega
        rw [ite_eq_right hab1, ite_eq_right hab2]

private theorem ite_skipTwoVal2_cc {α : Type*} (x₀ x₁ x₂ : α)
    {a b nmin nmax : ℕ} (hge : a + b ≤ nmin) (r : ℕ) :
    (if skipTwoVal2 nmin nmax r < a then x₀
     else if skipTwoVal2 nmin nmax r < a + b then x₁ else x₂) =
    (if r < a then x₀ else if r < a + b then x₁ else x₂) := by
  by_cases h1 : r < nmin
  · have hsk : skipTwoVal2 nmin nmax r = r := by unfold skipTwoVal2; exact ite_eq_left h1
    rw [hsk]
  · have ha2 : ¬(r < a) := by omega
    have hab2 : ¬(r < a + b) := by omega
    rw [ite_eq_right ha2, ite_eq_right hab2]
    by_cases h2 : r + 1 < nmax
    · have hsk : skipTwoVal2 nmin nmax r = r + 1 := by
        unfold skipTwoVal2; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hsk]
      have ha1 : ¬(r + 1 < a) := by omega
      have hab1 : ¬(r + 1 < a + b) := by omega
      rw [ite_eq_right ha1, ite_eq_right hab1]
    · have hsk : skipTwoVal2 nmin nmax r = r + 2 := by
        unfold skipTwoVal2; rw [ite_eq_right h1, ite_eq_right h2]
      rw [hsk]
      have ha1 : ¬(r + 2 < a) := by omega
      have hab1 : ¬(r + 2 < a + b) := by omega
      rw [ite_eq_right ha1, ite_eq_right hab1]

private def skipTwo2 {m : ℕ} (nmin nmax : Fin (m + 2)) (_hlt : nmin.1 < nmax.1) (r : Fin m) :
    Fin (m + 2) :=
  ⟨skipTwoVal2 nmin.1 nmax.1 r.1, by dsimp [skipTwoVal2]; split_ifs <;> omega⟩

private theorem skipTwo2_strictMono {m : ℕ} {nmin nmax : Fin (m + 2)} (hlt : nmin.1 < nmax.1) :
    StrictMono (skipTwo2 nmin nmax hlt) := by
  intro r₁ r₂ hr
  have hr_val : r₁.1 < r₂.1 := hr
  change skipTwoVal2 nmin.1 nmax.1 r₁.1 < skipTwoVal2 nmin.1 nmax.1 r₂.1
  dsimp [skipTwoVal2]
  split_ifs <;> omega

private theorem skipTwo2_ne {m : ℕ} {nmin nmax : Fin (m + 2)} (hlt : nmin.1 < nmax.1)
    (r : Fin m) :
    skipTwo2 nmin nmax hlt r ≠ nmin ∧ skipTwo2 nmin nmax hlt r ≠ nmax := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv : skipTwoVal2 nmin.1 nmax.1 r.1 = nmin.1 := congrArg Fin.val h
    dsimp [skipTwoVal2] at hv; split_ifs at hv <;> omega
  · have hv : skipTwoVal2 nmin.1 nmax.1 r.1 = nmax.1 := congrArg Fin.val h
    dsimp [skipTwoVal2] at hv; split_ifs at hv <;> omega

private theorem exists_skipTwo2_of_ne {m : ℕ} {nmin nmax : Fin (m + 2)} (hlt : nmin.1 < nmax.1)
    {x : Fin (m + 2)} (hx1 : x ≠ nmin) (hx2 : x ≠ nmax) :
    ∃ r : Fin m, skipTwo2 nmin nmax hlt r = x := by
  have h1 : x.1 ≠ nmin.1 := fun h => hx1 (Fin.ext h)
  have h2 : x.1 ≠ nmax.1 := fun h => hx2 (Fin.ext h)
  by_cases hc1 : x.1 < nmin.1
  · refine ⟨⟨x.1, by omega⟩, Fin.ext ?_⟩
    change skipTwoVal2 nmin.1 nmax.1 x.1 = x.1
    dsimp [skipTwoVal2]; rw [ite_eq_left hc1]
  · by_cases hc2 : x.1 < nmax.1
    · refine ⟨⟨x.1 - 1, by omega⟩, Fin.ext ?_⟩
      change skipTwoVal2 nmin.1 nmax.1 (x.1 - 1) = x.1
      dsimp [skipTwoVal2]; split_ifs <;> omega
    · refine ⟨⟨x.1 - 2, by omega⟩, Fin.ext ?_⟩
      change skipTwoVal2 nmin.1 nmax.1 (x.1 - 2) = x.1
      dsimp [skipTwoVal2]; split_ifs <;> omega

private def movePairLast {m : ℕ} {r₀ r₁ : Fin (m + 2)} (hlt : r₀.1 < r₁.1) :
    Equiv.Perm (Fin (m + 2)) :=
  let f : Fin (m + 2) → Fin (m + 2) := fun x =>
    if hx : x.1 < m then skipTwo2 r₀ r₁ hlt ⟨x.1, hx⟩
    else if x.1 = m then r₀
    else r₁
  have hinj : Function.Injective f := by
    intro x y hEq
    dsimp only [f] at hEq
    by_cases hx : x.1 < m
    · rw [dite_eq_left hx] at hEq
      obtain ⟨hxmin, hxmax⟩ := skipTwo2_ne hlt ⟨x.1, hx⟩
      by_cases hy : y.1 < m
      · rw [dite_eq_left hy] at hEq
        have hinj_s := (skipTwo2_strictMono hlt).injective hEq
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hinj_s)
      · rw [dite_eq_right hy] at hEq
        by_cases hym : y.1 = m
        · rw [ite_eq_left hym] at hEq; exact False.elim (hxmin hEq)
        · rw [ite_eq_right hym] at hEq; exact False.elim (hxmax hEq)
    · rw [dite_eq_right hx] at hEq
      by_cases hy : y.1 < m
      · rw [dite_eq_left hy] at hEq
        obtain ⟨hymin, hymax⟩ := skipTwo2_ne hlt ⟨y.1, hy⟩
        by_cases hxm : x.1 = m
        · rw [ite_eq_left hxm] at hEq; exact False.elim (hymin hEq.symm)
        · rw [ite_eq_right hxm] at hEq; exact False.elim (hymax hEq.symm)
      · rw [dite_eq_right hy] at hEq
        by_cases hxm : x.1 = m <;> by_cases hym : y.1 = m
        · exact Fin.ext (hxm.trans hym.symm)
        · rw [ite_eq_left hxm, ite_eq_right hym] at hEq
          exact False.elim ((Nat.ne_of_lt hlt) (congrArg Fin.val hEq))
        · rw [ite_eq_right hxm, ite_eq_left hym] at hEq
          exact False.elim ((Nat.ne_of_lt hlt) (congrArg Fin.val hEq.symm))
        · have hx1 : x.1 = m + 1 := by have := x.2; omega
          have hy1 : y.1 = m + 1 := by have := y.2; omega
          exact Fin.ext (hx1.trans hy1.symm)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

private theorem movePairLast_lt {m : ℕ} {r₀ r₁ : Fin (m + 2)} (hlt : r₀.1 < r₁.1) (r : Fin m) :
    movePairLast hlt ⟨r.1, by omega⟩ = skipTwo2 r₀ r₁ hlt r := by
  change (if hx : r.1 < m then skipTwo2 r₀ r₁ hlt ⟨r.1, hx⟩ else _) = _
  exact dite_eq_left r.2

private theorem movePairLast_m {m : ℕ} {r₀ r₁ : Fin (m + 2)} (hlt : r₀.1 < r₁.1) :
    movePairLast hlt ⟨m, by omega⟩ = r₀ := by
  change (if hx : m < m then skipTwo2 r₀ r₁ hlt ⟨m, hx⟩ else if m = m then r₀ else r₁) = r₀
  simp

private theorem movePairLast_m_succ {m : ℕ} {r₀ r₁ : Fin (m + 2)} (hlt : r₀.1 < r₁.1) :
    movePairLast hlt ⟨m + 1, by omega⟩ = r₁ := by
  change (if hx : m + 1 < m then skipTwo2 r₀ r₁ hlt ⟨m + 1, hx⟩
    else if m + 1 = m then r₀ else r₁) = r₁
  have h1 : ¬(m + 1 < m) := by omega
  have h2 : ¬(m + 1 = m) := by omega
  rw [dite_eq_right h1, ite_eq_right h2]

private abbrev PairT2 (m' : ℕ) := {p : Fin (m' + 2) × Fin (m' + 2) // p.1 ≠ p.2}

private def invSkipVal2 (nmin nmax x : ℕ) : ℕ :=
  if x < nmin then x else if x < nmax then x - 1 else x - 2

private theorem invSkipVal2_lt {m' : ℕ} (p : PairT2 m') {x : Fin (m' + 2)}
    (hx0 : x ≠ p.1.1) (hx1 : x ≠ p.1.2) :
    invSkipVal2 (if p.1.1.1 < p.1.2.1 then p.1.1.1 else p.1.2.1)
      (if p.1.1.1 < p.1.2.1 then p.1.2.1 else p.1.1.1) x.1 < m' := by
  have hv0 : x.1 ≠ p.1.1.1 := fun h => hx0 (Fin.ext h)
  have hv1 : x.1 ≠ p.1.2.1 := fun h => hx1 (Fin.ext h)
  have h01 : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
  have hxlt := x.2
  dsimp [invSkipVal2]; split_ifs <;> omega

private def mkPermPairFun {m' : ℕ} (p : PairT2 m') (π : Equiv.Perm (Fin m'))
    (x : Fin (m' + 2)) : Fin (m' + 2) :=
  if hx0 : x = p.1.1 then ⟨m', by omega⟩
  else if hx1 : x = p.1.2 then ⟨m' + 1, by omega⟩
  else ⟨(π ⟨invSkipVal2 (if p.1.1.1 < p.1.2.1 then p.1.1.1 else p.1.2.1)
    (if p.1.1.1 < p.1.2.1 then p.1.2.1 else p.1.1.1) x.1,
    invSkipVal2_lt p hx0 hx1⟩).1, by omega⟩

private theorem mkPermPairFun_injective {m' : ℕ} (p : PairT2 m') (π : Equiv.Perm (Fin m')) :
    Function.Injective (mkPermPairFun p π) := by
  have hback (x : Fin (m' + 2)) (hx0 : x ≠ p.1.1) (hx1 : x ≠ p.1.2) :
      let nmin : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
      let nmax : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
      have hlt : nmin.1 < nmax.1 := by
        have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
        dsimp [nmin, nmax]; split_ifs <;> omega
      skipTwo2 nmin nmax hlt
        ⟨invSkipVal2 (if p.1.1.1 < p.1.2.1 then p.1.1.1 else p.1.2.1)
          (if p.1.1.1 < p.1.2.1 then p.1.2.1 else p.1.1.1) x.1,
          invSkipVal2_lt p hx0 hx1⟩ = x := by
    intro nmin nmax hlt
    have hv0 : x.1 ≠ p.1.1.1 := fun h => hx0 (Fin.ext h)
    have hv1 : x.1 ≠ p.1.2.1 := fun h => hx1 (Fin.ext h)
    have h01 : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
    apply Fin.ext
    change skipTwoVal2 nmin.1 nmax.1 (invSkipVal2 _ _ x.1) = x.1
    dsimp [skipTwoVal2, invSkipVal2, nmin, nmax]; split_ifs <;> omega
  intro x y hEq
  unfold mkPermPairFun at hEq
  by_cases hx0 : x = p.1.1
  · subst hx0; rw [dite_eq_left rfl] at hEq
    by_cases hy0 : y = p.1.1
    · exact hy0.symm
    · rw [dite_eq_right hy0] at hEq
      split_ifs at hEq <;> (have hv := congrArg Fin.val hEq; dsimp at hv; omega)
  · rw [dite_eq_right hx0] at hEq
    by_cases hx1 : x = p.1.2
    · subst hx1; rw [dite_eq_left rfl] at hEq
      by_cases hy0 : y = p.1.1
      · subst hy0; rw [dite_eq_left rfl] at hEq
        have hv := congrArg Fin.val hEq; dsimp at hv; omega
      · rw [dite_eq_right hy0] at hEq
        by_cases hy1 : y = p.1.2
        · exact hy1.symm
        · rw [dite_eq_right hy1] at hEq
          have hv := congrArg Fin.val hEq; dsimp at hv; omega
    · rw [dite_eq_right hx1] at hEq
      by_cases hy0 : y = p.1.1
      · subst hy0; rw [dite_eq_left rfl] at hEq
        have hv := congrArg Fin.val hEq; dsimp at hv; omega
      · rw [dite_eq_right hy0] at hEq
        by_cases hy1 : y = p.1.2
        · subst hy1; rw [dite_eq_left rfl] at hEq
          have hv := congrArg Fin.val hEq; dsimp at hv; omega
        · rw [dite_eq_right hy1] at hEq
          have hπ : π _ = π _ := Fin.ext (congrArg (Fin.val : Fin (m' + 2) → ℕ) hEq)
          have hidx := π.injective hπ
          let nmin : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
          let nmax : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
          have hlt : nmin.1 < nmax.1 := by
            have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
            dsimp [nmin, nmax]; split_ifs <;> omega
          have hsk := congrArg (skipTwo2 nmin nmax hlt) hidx
          have hb1 := hback x hx0 hx1
          have hb2 := hback y hy0 hy1
          dsimp only at hb1 hb2
          rw [hb1, hb2] at hsk
          exact hsk

private def mkPermPair2 {m' : ℕ} (p : PairT2 m') (π : Equiv.Perm (Fin m')) :
    Equiv.Perm (Fin (m' + 2)) :=
  Equiv.ofBijective (mkPermPairFun p π)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mkPermPairFun_injective p π, rfl⟩)

private theorem mkPermPair2_n0 {m' : ℕ} (p : PairT2 m') (π : Equiv.Perm (Fin m')) :
    mkPermPair2 p π p.1.1 = ⟨m', by omega⟩ := by
  change mkPermPairFun p π p.1.1 = _
  unfold mkPermPairFun
  exact dite_eq_left rfl

private theorem mkPermPair2_n1 {m' : ℕ} (p : PairT2 m') (π : Equiv.Perm (Fin m')) :
    mkPermPair2 p π p.1.2 = ⟨m' + 1, by omega⟩ := by
  change mkPermPairFun p π p.1.2 = _
  unfold mkPermPairFun
  rw [dite_eq_right p.2.symm, dite_eq_left rfl]

private theorem mkPermPair2_skip {m' : ℕ} (p : PairT2 m') (π : Equiv.Perm (Fin m'))
    (r : Fin m') :
    let nmin : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
    let nmax : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
    have hlt : nmin.1 < nmax.1 := by
      have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
      dsimp [nmin, nmax]; split_ifs <;> omega
    mkPermPair2 p π (skipTwo2 nmin nmax hlt r) = ⟨(π r).1, by omega⟩ := by
  intro nmin nmax hlt
  let x := skipTwo2 nmin nmax hlt r
  obtain ⟨hmin, hmax⟩ := skipTwo2_ne hlt r
  have hx0 : x ≠ p.1.1 := by
    intro h; dsimp [x] at h; rw [h] at hmin hmax; dsimp [nmin, nmax] at hmin hmax
    split_ifs at hmin hmax
    · exact hmin rfl
    · exact hmax rfl
  have hx1 : x ≠ p.1.2 := by
    intro h; dsimp [x] at h; rw [h] at hmin hmax; dsimp [nmin, nmax] at hmin hmax
    split_ifs at hmin hmax
    · exact hmax rfl
    · exact hmin rfl
  change mkPermPairFun p π x = _
  unfold mkPermPairFun
  rw [dite_eq_right hx0, dite_eq_right hx1]
  have harg : (⟨invSkipVal2 (if p.1.1.1 < p.1.2.1 then p.1.1.1 else p.1.2.1)
      (if p.1.1.1 < p.1.2.1 then p.1.2.1 else p.1.1.1) x.1,
      invSkipVal2_lt p hx0 hx1⟩ : Fin m') = r := by
    apply Fin.ext
    change invSkipVal2 _ _ (skipTwoVal2 nmin.1 nmax.1 r.1) = r.1
    have hne01 : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
    dsimp [invSkipVal2, skipTwoVal2, nmin, nmax]; split_ifs <;> omega
  exact Fin.ext (congrArg (Fin.val : Fin m' → ℕ) (congrArg π harg))

private def liftPermLast2 {m' : ℕ} (π : Equiv.Perm (Fin m')) : Equiv.Perm (Fin (m' + 2)) where
  toFun idx := if h : idx.1 < m' then ⟨(π ⟨idx.1, h⟩).1, by omega⟩ else idx
  invFun idx := if h : idx.1 < m' then ⟨(π.symm ⟨idx.1, h⟩).1, by omega⟩ else idx
  left_inv idx := by
    by_cases h : idx.1 < m'
    · have h' : (π ⟨idx.1, h⟩).1 < m' := (π ⟨idx.1, h⟩).2
      simp [h, h']
    · simp [h]
  right_inv idx := by
    by_cases h : idx.1 < m'
    · have h' : (π.symm ⟨idx.1, h⟩).1 < m' := (π.symm ⟨idx.1, h⟩).2
      simp [h, h']
    · simp [h]

private theorem liftPermLast2_apply {m' : ℕ} (π : Equiv.Perm (Fin m')) (idx : Fin (m' + 2)) :
    liftPermLast2 π idx =
      if h : idx.1 < m' then ⟨(π ⟨idx.1, h⟩).1, by omega⟩ else idx := rfl

private theorem mkPermPair2_sign_mul {m' : ℕ} (p : PairT2 m') (π₁ π₂ : Equiv.Perm (Fin m')) :
    (Equiv.Perm.sign (mkPermPair2 p π₁) : ℤ) * (Equiv.Perm.sign (mkPermPair2 p π₂) : ℤ) =
      (Equiv.Perm.sign π₁ : ℤ) * (Equiv.Perm.sign π₂ : ℤ) := by
  have hcomp (π : Equiv.Perm (Fin m')) :
      mkPermPair2 p π = liftPermLast2 π * mkPermPair2 p 1 := by
    let nmin : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
    let nmax : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
    have hlt : nmin.1 < nmax.1 := by
      have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
      dsimp [nmin, nmax]; split_ifs <;> omega
    ext x
    by_cases hx0 : x = p.1.1
    · subst hx0
      rw [Equiv.Perm.coe_mul, Function.comp_apply, mkPermPair2_n0, mkPermPair2_n0,
        liftPermLast2_apply]
      simp
    · by_cases hx1 : x = p.1.2
      · subst hx1
        rw [Equiv.Perm.coe_mul, Function.comp_apply, mkPermPair2_n1, mkPermPair2_n1,
          liftPermLast2_apply]
        simp
      · have hxmin : x ≠ nmin := by dsimp [nmin]; split_ifs <;> assumption
        have hxmax : x ≠ nmax := by dsimp [nmax]; split_ifs <;> assumption
        obtain ⟨r, rfl⟩ := exists_skipTwo2_of_ne hlt hxmin hxmax
        have hs1 := mkPermPair2_skip p π r
        have hs0 := mkPermPair2_skip p 1 r
        dsimp only at hs1 hs0
        rw [Equiv.Perm.coe_mul, Function.comp_apply, hs1, hs0, liftPermLast2_apply]
        have h1lt : ((1 : Equiv.Perm (Fin m')) r).1 < m' := r.2
        rw [dite_eq_left h1lt]
        rfl
  have hlift_hom (π_a π_b : Equiv.Perm (Fin m')) :
      liftPermLast2 (π_a * π_b) = liftPermLast2 π_a * liftPermLast2 π_b := by
    ext idx
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, liftPermLast2_apply]
    by_cases h : idx.1 < m'
    · have h2 : (π_b ⟨idx.1, h⟩).1 < m' := (π_b ⟨idx.1, h⟩).2
      rw [dite_eq_left h, dite_eq_left h, dite_eq_left h2]
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
  have hlift_sign (π : Equiv.Perm (Fin m')) :
      Equiv.Perm.sign (liftPermLast2 π) = Equiv.Perm.sign π := by
    refine Equiv.Perm.swap_induction_on π ?_ fun π₀ i j hij ih => ?_
    · have hid : liftPermLast2 (1 : Equiv.Perm (Fin m')) = 1 := by
        ext idx
        rw [liftPermLast2_apply]
        by_cases h : idx.1 < m'
        · rw [dite_eq_left h]; rfl
        · rw [dite_eq_right h]; rfl
      rw [hid, map_one, map_one]
    · have hsw : liftPermLast2 (Equiv.swap i j) =
          Equiv.swap (⟨i.1, by omega⟩ : Fin (m' + 2)) ⟨j.1, by omega⟩ := by
        refine Equiv.ext fun idx => Fin.ext ?_
        rw [liftPermLast2_apply]
        by_cases h : idx.1 < m'
        · rw [dite_eq_left h]
          change ((Equiv.swap i j) ⟨idx.1, h⟩).1 =
            ((Equiv.swap (⟨i.1, by omega⟩ : Fin (m' + 2)) ⟨j.1, by omega⟩) idx).1
          by_cases hi : (⟨idx.1, h⟩ : Fin m') = i
          · rw [hi, Equiv.swap_apply_left]
            have hi' : idx = ⟨i.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin m' → ℕ) hi)
            rw [hi', Equiv.swap_apply_left]
          · by_cases hj : (⟨idx.1, h⟩ : Fin m') = j
            · rw [hj, Equiv.swap_apply_right]
              have hj' : idx = ⟨j.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin m' → ℕ) hj)
              rw [hj', Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
              have hi' : idx ≠ ⟨i.1, by omega⟩ := fun hEq =>
                hi (Fin.ext (congrArg (Fin.val : Fin (m' + 2) → ℕ) hEq))
              have hj' : idx ≠ ⟨j.1, by omega⟩ := fun hEq =>
                hj (Fin.ext (congrArg (Fin.val : Fin (m' + 2) → ℕ) hEq))
              rw [Equiv.swap_apply_of_ne_of_ne hi' hj']
        · rw [dite_eq_right h]
          have hi' : idx ≠ ⟨i.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hj' : idx ≠ ⟨j.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hi' hj']
      have hij' : (⟨i.1, by omega⟩ : Fin (m' + 2)) ≠ ⟨j.1, by omega⟩ :=
        fun h => hij (Fin.ext (congrArg (Fin.val : Fin (m' + 2) → ℕ) h))
      rw [hlift_hom, map_mul, map_mul, hsw, Equiv.Perm.sign_swap hij,
        Equiv.Perm.sign_swap hij', ih]
  rw [hcomp π₁, hcomp π₂, map_mul, map_mul, hlift_sign, hlift_sign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (mkPermPair2 p 1)) with h | h <;> simp [h]

private theorem mkPermPair2_bijective (m' : ℕ) :
    Function.Bijective (fun w : PairT2 m' × Equiv.Perm (Fin m') => mkPermPair2 w.1 w.2) := by
  let t₀ : Fin (m' + 2) := ⟨m', by omega⟩
  let t₁ : Fin (m' + 2) := ⟨m' + 1, by omega⟩
  have ht01 : t₀ ≠ t₁ := Fin.ne_of_val_ne (by dsimp [t₀, t₁]; omega)
  refine ⟨?_, ?_⟩
  · rintro ⟨p₁, π₁⟩ ⟨p₂, π₂⟩ hEq
    dsimp only at hEq
    have hn0 : p₁.1.1 = p₂.1.1 := by
      have h1 := mkPermPair2_n0 p₁ π₁; have h2 := mkPermPair2_n0 p₂ π₂
      rw [hEq] at h1; exact (mkPermPair2 p₂ π₂).injective (h1.trans h2.symm)
    have hn1 : p₁.1.2 = p₂.1.2 := by
      have h1 := mkPermPair2_n1 p₁ π₁; have h2 := mkPermPair2_n1 p₂ π₂
      rw [hEq] at h1; exact (mkPermPair2 p₂ π₂).injective (h1.trans h2.symm)
    have hp : p₁ = p₂ := Subtype.ext (Prod.ext hn0 hn1)
    subst hp
    have hπ : π₁ = π₂ := by
      refine Equiv.ext fun r => Fin.ext ?_
      have h1 := mkPermPair2_skip p₁ π₁ r; have h2 := mkPermPair2_skip p₁ π₂ r
      dsimp only at h1 h2; rw [hEq] at h1
      exact congrArg (Fin.val : Fin (m' + 2) → ℕ) (h1.symm.trans h2)
    exact Prod.ext rfl hπ
  · intro σ
    let n₀ := σ.symm t₀
    let n₁ := σ.symm t₁
    have hne01 : n₀ ≠ n₁ := fun h => ht01 (by simpa [n₀, n₁] using congrArg σ h)
    let p : PairT2 m' := ⟨(n₀, n₁), hne01⟩
    let nmin : Fin (m' + 2) := if n₀.1 < n₁.1 then n₀ else n₁
    let nmax : Fin (m' + 2) := if n₀.1 < n₁.1 then n₁ else n₀
    have hlt : nmin.1 < nmax.1 := by
      have hne : n₀.1 ≠ n₁.1 := fun h => hne01 (Fin.ext h)
      dsimp [nmin, nmax]; split_ifs <;> omega
    have hlt_m (r : Fin m') : (σ (skipTwo2 nmin nmax hlt r)).1 < m' := by
      obtain ⟨hmin, hmax⟩ := skipTwo2_ne hlt r
      have hne_n0 : skipTwo2 nmin nmax hlt r ≠ n₀ := by
        intro h; rw [h] at hmin hmax; dsimp [nmin, nmax] at hmin hmax
        split_ifs at hmin hmax
        · exact hmin rfl
        · exact hmax rfl
      have hne_n1 : skipTwo2 nmin nmax hlt r ≠ n₁ := by
        intro h; rw [h] at hmin hmax; dsimp [nmin, nmax] at hmin hmax
        split_ifs at hmin hmax
        · exact hmax rfl
        · exact hmin rfl
      have hne_t0 : (σ (skipTwo2 nmin nmax hlt r)).1 ≠ m' := fun h =>
        hne_n0 (σ.injective (by
          change σ _ = σ (σ.symm t₀); rw [Equiv.apply_symm_apply]; exact Fin.ext h))
      have hne_t1 : (σ (skipTwo2 nmin nmax hlt r)).1 ≠ m' + 1 := fun h =>
        hne_n1 (σ.injective (by
          change σ _ = σ (σ.symm t₁); rw [Equiv.apply_symm_apply]; exact Fin.ext h))
      have := (σ (skipTwo2 nmin nmax hlt r)).2; omega
    let gSub : Fin m' → Fin m' := fun r => ⟨(σ (skipTwo2 nmin nmax hlt r)).1, hlt_m r⟩
    have hg_inj : Function.Injective gSub := fun r₁ r₂ h => by
      have hv : (σ (skipTwo2 nmin nmax hlt r₁)).1 = (σ (skipTwo2 nmin nmax hlt r₂)).1 :=
        congrArg (Fin.val : Fin m' → ℕ) h
      exact (skipTwo2_strictMono hlt).injective (σ.injective (Fin.ext hv))
    let π : Equiv.Perm (Fin m') :=
      Equiv.ofBijective gSub ((Fintype.bijective_iff_injective_and_card gSub).mpr ⟨hg_inj, rfl⟩)
    refine ⟨(p, π), Equiv.ext fun x => ?_⟩
    by_cases hx0 : x = n₀
    · subst hx0; rw [mkPermPair2_n0 p π]; simp [n₀, t₀]
    · by_cases hx1 : x = n₁
      · subst hx1; rw [mkPermPair2_n1 p π]; simp [n₁, t₁]
      · have hxmin : x ≠ nmin := by dsimp [nmin]; split_ifs <;> assumption
        have hxmax : x ≠ nmax := by dsimp [nmax]; split_ifs <;> assumption
        obtain ⟨r, rfl⟩ := exists_skipTwo2_of_ne hlt hxmin hxmax
        have hs := mkPermPair2_skip p π r; dsimp only at hs; rw [hs]
        apply Fin.ext
        change (gSub r).1 = (σ (skipTwo2 nmin nmax hlt r)).1
        rfl

private def mkPermPairEquiv (m' : ℕ) :
    PairT2 m' × Equiv.Perm (Fin m') ≃ Equiv.Perm (Fin (m' + 2)) :=
  Equiv.ofBijective (fun w => mkPermPair2 w.1 w.2) (mkPermPair2_bijective m')

private theorem mkPermPairEquiv_apply {m' : ℕ} (p : PairT2 m') (π : Equiv.Perm (Fin m')) :
    mkPermPairEquiv m' (p, π) = mkPermPair2 p π := rfl

private def swapPairT2 {m' : ℕ} (p : PairT2 m') : PairT2 m' :=
  ⟨(p.1.2, p.1.1), p.2.symm⟩

private theorem mkPermPair2_swap {m' : ℕ} (p : PairT2 m') (π : Equiv.Perm (Fin m')) :
    mkPermPair2 (swapPairT2 p) π =
      Equiv.swap (⟨m', by omega⟩ : Fin (m' + 2)) ⟨m' + 1, by omega⟩ * mkPermPair2 p π := by
  let t₀ : Fin (m' + 2) := ⟨m', by omega⟩
  let t₁ : Fin (m' + 2) := ⟨m' + 1, by omega⟩
  refine Equiv.ext fun x => ?_
  by_cases hx0 : x = p.1.1
  · subst hx0
    have h1 : mkPermPair2 (swapPairT2 p) π p.1.1 = t₁ := mkPermPair2_n1 (swapPairT2 p) π
    rw [h1, Equiv.Perm.coe_mul, Function.comp_apply, mkPermPair2_n0, Equiv.swap_apply_left]
  · by_cases hx1 : x = p.1.2
    · subst hx1
      have h1 : mkPermPair2 (swapPairT2 p) π p.1.2 = t₀ := mkPermPair2_n0 (swapPairT2 p) π
      rw [h1, Equiv.Perm.coe_mul, Function.comp_apply, mkPermPair2_n1, Equiv.swap_apply_right]
    · rw [Equiv.Perm.coe_mul, Function.comp_apply]
      have hEq_fun : mkPermPair2 (swapPairT2 p) π x = mkPermPair2 p π x := by
        change mkPermPairFun (swapPairT2 p) π x = mkPermPairFun p π x
        unfold mkPermPairFun
        have hx1' : x ≠ (swapPairT2 p).1.1 := hx1
        have hx0' : x ≠ (swapPairT2 p).1.2 := hx0
        rw [dite_eq_right hx1', dite_eq_right hx0', dite_eq_right hx0, dite_eq_right hx1]
        have hidx : (⟨invSkipVal2
            (if (swapPairT2 p).1.1.1 < (swapPairT2 p).1.2.1 then
              (swapPairT2 p).1.1.1 else (swapPairT2 p).1.2.1)
            (if (swapPairT2 p).1.1.1 < (swapPairT2 p).1.2.1 then
              (swapPairT2 p).1.2.1 else (swapPairT2 p).1.1.1) x.1,
            invSkipVal2_lt (swapPairT2 p) hx1' hx0'⟩ : Fin m') =
          ⟨invSkipVal2
            (if p.1.1.1 < p.1.2.1 then p.1.1.1 else p.1.2.1)
            (if p.1.1.1 < p.1.2.1 then p.1.2.1 else p.1.1.1) x.1,
            invSkipVal2_lt p hx0 hx1⟩ := by
          apply Fin.ext
          have hne01 : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
          change invSkipVal2
              (if p.1.2.1 < p.1.1.1 then p.1.2.1 else p.1.1.1)
              (if p.1.2.1 < p.1.1.1 then p.1.1.1 else p.1.2.1) x.1 =
            invSkipVal2
              (if p.1.1.1 < p.1.2.1 then p.1.1.1 else p.1.2.1)
              (if p.1.1.1 < p.1.2.1 then p.1.2.1 else p.1.1.1) x.1
          dsimp [invSkipVal2]; split_ifs <;> omega
        exact Fin.ext (congrArg (Fin.val : Fin m' → ℕ) (congrArg π hidx))
      have hlt_x : (mkPermPair2 p π x).1 < m' := by
        change (mkPermPairFun p π x).1 < m'
        unfold mkPermPairFun
        rw [dite_eq_right hx0, dite_eq_right hx1]
        exact (π _).2
      have hne_t0 : mkPermPair2 p π x ≠ t₀ := Fin.ne_of_val_ne (by dsimp [t₀]; omega)
      have hne_t1 : mkPermPair2 p π x ≠ t₁ := Fin.ne_of_val_ne (by dsimp [t₁]; omega)
      rw [hEq_fun, Equiv.swap_apply_of_ne_of_ne hne_t0 hne_t1]

theorem sum_codeSiteCount_eq_card {g : ℕ} (X : Finset (Fin (2 * g))) :
    (∑ s : Fin g, codeSiteCount g X s) = X.card := by
  have h := (card_filter_lt_two_mul_site X g).symm
  have hfiltU : Finset.univ.filter (fun s : Fin g => s.1 < g) = Finset.univ :=
    Finset.filter_true_of_mem fun s _ => s.2
  have hfiltX : X.filter (fun c : Fin (2 * g) => c.1 < 2 * g) = X :=
    Finset.filter_true_of_mem fun c _ => c.2
  rw [hfiltU, hfiltX] at h
  exact h

theorem two_mul_double_add_n00_add_n11_le_card {g : ℕ}
    (SA SB : Finset (Fin (2 * g))) :
    2 * (doubleSiteFinset g SA).card + (n00SiteFinset g SA SB).card +
      (n11SiteFinset g SA SB).card ≤ SA.card := by
  rw [← sum_codeSiteCount_eq_card SA]
  let D := doubleSiteFinset g SA
  let U0 := n00SiteFinset g SA SB
  let U1 := n11SiteFinset g SA SB
  have hper_s (s : Fin g) :
      (if s ∈ D then 2 else 0) + (if s ∈ U0 then 1 else 0) + (if s ∈ U1 then 1 else 0) ≤
        codeSiteCount g SA s := by
    dsimp [D, U0, U1, doubleSiteFinset, n00SiteFinset, n11SiteFinset, codeSiteCount]
    by_cases h0 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ SA <;>
      by_cases h1 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ SA <;>
      by_cases b0 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ SB <;>
      by_cases b1 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ SB <;>
      simp [h0, h1, b0, b1]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin g))) fun s _ => hper_s s
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  dsimp [D, U0, U1] at hsum
  omega

theorem iterPairContraction_canMonomial_aligned
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    ∀ (d m a b : ℕ) (_hab : a + b ≤ m)
      (SA SB : Finset (Fin (2 * g))) (hSA : SA.card = m) (hSB : SB.card = m)
      (_hsite : ∀ s : Fin g, codeSiteCount g SA s = codeSiteCount g SB s)
      (_hd : (doubleSiteFinset g SA).card = d),
      iterPairContraction m
        (fun r => vecOfCode u (SA.orderEmbOfFin hSA r))
        (fun r => vecOfCode u (SB.orderEmbOfFin hSB r))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) =
      (fMon m a b d (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ)
  | 0, m, a, b, hab, SA, SB, hSA, hSB, hsite, hd0 => by
      let eA := SA.orderEmbOfFin hSA
      let eB := SB.orderEmbOfFin hSB
      have hspan (n : Fin m) : canMonTuple L R (k := m) a b n ∈ elem11Span (powerLattice L 2) :=
        canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
      have hsite_strict : StrictMono (fun r : Fin m => (eA r).1 / 2) := by
        intro r₁ r₂ hr
        have hlt_code : (eA r₁).1 < (eA r₂).1 := eA.strictMono hr
        have hle_site : (eA r₁).1 / 2 ≤ (eA r₂).1 / 2 := by omega
        rcases Nat.lt_or_eq_of_le hle_site with hlt_s | heq_site
        · exact hlt_s
        exfalso
        let s : Fin g := ⟨(eA r₁).1 / 2, by omega⟩
        have hc0 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) = eA r₁ := by
          apply Fin.ext; dsimp [s]; omega
        have hc1 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) = eA r₂ := by
          apply Fin.ext; dsimp [s]; omega
        have hmemD : s ∈ doubleSiteFinset g SA := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_, ?_⟩
          · rw [hc0]; exact Finset.orderEmbOfFin_mem SA hSA r₁
          · rw [hc1]; exact Finset.orderEmbOfFin_mem SA hSA r₂
        have hpos : 1 ≤ (doubleSiteFinset g SA).card := Finset.one_le_card.mpr ⟨s, hmemD⟩
        omega
      have halign (r : Fin m) : (eA r).1 / 2 = (eB r).1 / 2 :=
        orderEmbOfFin_site_eq SA SB hSA hSB hsite r
      unfold canMonomial
      rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m _ hspan]
      have hinner (σ : Equiv.Perm (Fin m)) :
          (∑ τ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
              ∏ n : Fin m,
                h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
                  (vecOfCode u (eA (σ n))) (vecOfCode u (eB (τ n)))) =
          ((∏ n : Fin m, monPairVal a b n.1 ((eA (σ n)).1 % 2) ((eB (σ n)).1 % 2) : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single σ]
        · have hsign : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [smul_smul, hsign, one_smul]
          push_cast
          refine Finset.prod_congr rfl fun n _ => ?_
          rw [h11Form_canMonTuple_vecOfCode L R u hu a b n, ite_eq_left (halign (σ n))]
        · intro τ _ hne
          have hex : ∃ n : Fin m, (eA (σ n)).1 / 2 ≠ (eB (τ n)).1 / 2 := by
            by_contra hall
            push Not at hall
            apply hne
            refine Equiv.ext fun n => ?_
            have h1 : (eA (σ n)).1 / 2 = (eA (τ n)).1 / 2 :=
              (hall n).trans (halign (τ n)).symm
            exact (hsite_strict.injective h1).symm
          obtain ⟨n₀, hn₀⟩ := hex
          have hz :
              (∏ n : Fin m,
                h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
                  (vecOfCode u (eA (σ n))) (vecOfCode u (eB (τ n)))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ n₀)
              (by rw [h11Form_canMonTuple_vecOfCode L R u hu a b n₀, ite_eq_right hn₀])
          rw [hz, smul_zero, smul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ σ))
      rw [Finset.sum_congr rfl fun σ _ => hinner σ, ← Complex.ofReal_sum]
      congr 1
      let pA : Fin m → Fin 2 := fun r => ⟨(eA r).1 % 2, Nat.mod_lt _ (by decide)⟩
      let pB : Fin m → Fin 2 := fun r => ⟨(eB r).1 % 2, Nat.mod_lt _ (by decide)⟩
      have hsum_val := sum_perm_monPairVal m a b hab pA pB
      dsimp only [pA, pB] at hsum_val
      rw [hsum_val, fMon_zero_double hab]
      have hcard00 :
          (Finset.univ.filter fun r : Fin m => (eA r).1 % 2 = 0 ∧ (eB r).1 % 2 = 0).card =
            (n00SiteFinset g SA SB).card := by
        let siteEmb : Fin m → Fin g := fun r => ⟨(eA r).1 / 2, by omega⟩
        have hinj : Function.Injective siteEmb := fun r₁ r₂ h =>
          hsite_strict.injective (congrArg Fin.val h)
        have himg :
            (Finset.univ.filter fun r : Fin m =>
              (eA r).1 % 2 = 0 ∧ (eB r).1 % 2 = 0).image siteEmb =
            n00SiteFinset g SA SB := by
          ext s
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            n00SiteFinset, siteEmb]
          refine ⟨fun ⟨r, ⟨hmA, hmB⟩, hrs⟩ => ?_, fun ⟨hc0A, hc1A, hc0B⟩ => ?_⟩
          · have hs_eq : (eA r).1 / 2 = s.1 := congrArg Fin.val hrs
            have hsB_eq : (eB r).1 / 2 = s.1 := (halign r).symm.trans hs_eq
            have heA : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) = eA r := by
              apply Fin.ext; dsimp; omega
            have heB : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) = eB r := by
              apply Fin.ext; dsimp; omega
            refine ⟨heA ▸ Finset.orderEmbOfFin_mem SA hSA r, fun hc1 => ?_,
              heB ▸ Finset.orderEmbOfFin_mem SB hSB r⟩
            have hmemD : s ∈ doubleSiteFinset g SA :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ s,
                heA ▸ Finset.orderEmbOfFin_mem SA hSA r, hc1⟩
            have hpos : 1 ≤ (doubleSiteFinset g SA).card := Finset.one_le_card.mpr ⟨s, hmemD⟩
            omega
          · have hmem_rangeA : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ Set.range eA := by
              rw [Finset.range_orderEmbOfFin]; exact hc0A
            obtain ⟨r, hrA⟩ := hmem_rangeA
            have hrs : (⟨(eA r).1 / 2, by omega⟩ : Fin g) = s := by
              apply Fin.ext; dsimp only; rw [hrA]; dsimp; omega
            have hmA : (eA r).1 % 2 = 0 := by rw [hrA]; dsimp; omega
            have hsB : (eB r).1 / 2 = s.1 := (halign r).symm.trans (congrArg Fin.val hrs)
            have hmB : (eB r).1 % 2 = 0 := by
              by_contra hne0
              have hm1 : (eB r).1 % 2 = 1 := by omega
              have heB1 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) = eB r := by
                apply Fin.ext; dsimp; omega
              have hc1B : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ SB :=
                heB1 ▸ Finset.orderEmbOfFin_mem SB hSB r
              have hcntB : codeSiteCount g SB s = 2 := by
                unfold codeSiteCount; rw [ite_eq_left hc0B, ite_eq_left hc1B]
              have hcntA : codeSiteCount g SA s = 1 := by
                unfold codeSiteCount; rw [ite_eq_left hc0A, ite_eq_right hc1A]
              have := hsite s; omega
            exact ⟨r, ⟨hmA, hmB⟩, hrs⟩
        rw [← himg, Finset.card_image_of_injective _ hinj]
      have hcard11 :
          (Finset.univ.filter fun r : Fin m => (eA r).1 % 2 = 1 ∧ (eB r).1 % 2 = 1).card =
            (n11SiteFinset g SA SB).card := by
        let siteEmb : Fin m → Fin g := fun r => ⟨(eA r).1 / 2, by omega⟩
        have hinj : Function.Injective siteEmb := fun r₁ r₂ h =>
          hsite_strict.injective (congrArg Fin.val h)
        have himg :
            (Finset.univ.filter fun r : Fin m =>
              (eA r).1 % 2 = 1 ∧ (eB r).1 % 2 = 1).image siteEmb =
            n11SiteFinset g SA SB := by
          ext s
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            n11SiteFinset, siteEmb]
          refine ⟨fun ⟨r, ⟨hmA, hmB⟩, hrs⟩ => ?_, fun ⟨hc1A, hc0A, hc1B⟩ => ?_⟩
          · have hs_eq : (eA r).1 / 2 = s.1 := congrArg Fin.val hrs
            have hsB_eq : (eB r).1 / 2 = s.1 := (halign r).symm.trans hs_eq
            have heA : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) = eA r := by
              apply Fin.ext; dsimp; omega
            have heB : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) = eB r := by
              apply Fin.ext; dsimp; omega
            refine ⟨heA ▸ Finset.orderEmbOfFin_mem SA hSA r, fun hc0 => ?_,
              heB ▸ Finset.orderEmbOfFin_mem SB hSB r⟩
            have hmemD : s ∈ doubleSiteFinset g SA :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ s, hc0,
                heA ▸ Finset.orderEmbOfFin_mem SA hSA r⟩
            have hpos : 1 ≤ (doubleSiteFinset g SA).card := Finset.one_le_card.mpr ⟨s, hmemD⟩
            omega
          · have hmem_rangeA : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ Set.range eA := by
              rw [Finset.range_orderEmbOfFin]; exact hc1A
            obtain ⟨r, hrA⟩ := hmem_rangeA
            have hrs : (⟨(eA r).1 / 2, by omega⟩ : Fin g) = s := by
              apply Fin.ext; dsimp only; rw [hrA]; dsimp; omega
            have hmA : (eA r).1 % 2 = 1 := by rw [hrA]; dsimp; omega
            have hsB : (eB r).1 / 2 = s.1 := (halign r).symm.trans (congrArg Fin.val hrs)
            have hmB : (eB r).1 % 2 = 1 := by
              by_contra hne1
              have hm0 : (eB r).1 % 2 = 0 := by omega
              have heB0 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) = eB r := by
                apply Fin.ext; dsimp; omega
              have hc0B : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ SB :=
                heB0 ▸ Finset.orderEmbOfFin_mem SB hSB r
              have hcntB : codeSiteCount g SB s = 2 := by
                unfold codeSiteCount; rw [ite_eq_left hc0B, ite_eq_left hc1B]
              have hcntA : codeSiteCount g SA s = 1 := by
                unfold codeSiteCount; rw [ite_eq_right hc0A, ite_eq_left hc1A]
              have := hsite s; omega
            exact ⟨r, ⟨hmA, hmB⟩, hrs⟩
        rw [← himg, Finset.card_image_of_injective _ hinj]
      rw [hcard00, hcard11]
  | d + 1, m, a, b, hab, SA, SB, hSA, hSB, hsite, hd_succ => by
      have hnonemptyD : (doubleSiteFinset g SA).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨s₀, hs₀D⟩ := hnonemptyD
      obtain ⟨hc0A, hc1A⟩ := (Finset.mem_filter.mp hs₀D).2
      let c₀ : Fin (2 * g) := ⟨2 * s₀.1, by omega⟩
      let c₁ : Fin (2 * g) := ⟨2 * s₀.1 + 1, by omega⟩
      have hc01_lt : c₀ < c₁ := Fin.lt_def.mpr (by dsimp [c₀, c₁]; omega)
      have hc01_ne : c₀ ≠ c₁ := ne_of_lt hc01_lt
      have hm_ge2 : 2 ≤ m := by
        have hsub : ({c₀, c₁} : Finset (Fin (2 * g))) ⊆ SA := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hc0A
          · rw [Finset.mem_singleton.mp hx1]; exact hc1A
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hc01_ne, hSA] at hle
        exact hle
      obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 2 := ⟨m - 2, by omega⟩
      have hcntB2 : codeSiteCount g SB s₀ = 2 := by
        rw [← hsite s₀]; unfold codeSiteCount
        change (if c₀ ∈ SA then 1 else 0) + (if c₁ ∈ SA then 1 else 0) = 2
        rw [ite_eq_left hc0A, ite_eq_left hc1A]
      have hc0B : c₀ ∈ SB := by
        unfold codeSiteCount at hcntB2
        change (if c₀ ∈ SB then 1 else 0) + (if c₁ ∈ SB then 1 else 0) = 2 at hcntB2
        by_contra hnot; rw [ite_eq_right hnot] at hcntB2; split_ifs at hcntB2 <;> omega
      have hc1B : c₁ ∈ SB := by
        unfold codeSiteCount at hcntB2
        change (if c₀ ∈ SB then 1 else 0) + (if c₁ ∈ SB then 1 else 0) = 2 at hcntB2
        by_contra hnot; rw [ite_eq_left hc0B, ite_eq_right hnot] at hcntB2; omega
      let eA := SA.orderEmbOfFin hSA
      let eB := SB.orderEmbOfFin hSB
      have halign (r : Fin (m' + 2)) : (eA r).1 / 2 = (eB r).1 / 2 :=
        orderEmbOfFin_site_eq SA SB hSA hSB hsite r
      obtain ⟨r₀, hr₀A⟩ : ∃ r₀ : Fin (m' + 2), eA r₀ = c₀ := by
        have hm_r : c₀ ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin]; exact hc0A
        exact hm_r
      obtain ⟨r₁, hr₁A⟩ : ∃ r₁ : Fin (m' + 2), eA r₁ = c₁ := by
        have hm_r : c₁ ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin]; exact hc1A
        exact hm_r
      have hr01_lt : r₀.1 < r₁.1 := by
        have hlt_r : r₀ < r₁ := eA.strictMono.lt_iff_lt.mp (by rw [hr₀A, hr₁A]; exact hc01_lt)
        exact hlt_r
      have hr₀B_site : (eB r₀).1 / 2 = s₀.1 := by
        rw [← halign r₀, hr₀A]; dsimp [c₀]; omega
      have hr₁B_site : (eB r₁).1 / 2 = s₀.1 := by
        rw [← halign r₁, hr₁A]; dsimp [c₁]; omega
      have heB_lt : (eB r₀).1 < (eB r₁).1 := eB.strictMono hr01_lt
      have hr₀B : eB r₀ = c₀ := by apply Fin.ext; dsimp [c₀]; omega
      have hr₁B : eB r₁ = c₁ := by apply Fin.ext; dsimp [c₁]; omega
      let SA' : Finset (Fin (2 * g)) := (SA.erase c₀).erase c₁
      let SB' : Finset (Fin (2 * g)) := (SB.erase c₀).erase c₁
      have hc1_mem_erA : c₁ ∈ SA.erase c₀ := Finset.mem_erase.mpr ⟨hc01_ne.symm, hc1A⟩
      have hc1_mem_erB : c₁ ∈ SB.erase c₀ := Finset.mem_erase.mpr ⟨hc01_ne.symm, hc1B⟩
      have hSA' : SA'.card = m' := by
        dsimp [SA']
        rw [Finset.card_erase_of_mem hc1_mem_erA, Finset.card_erase_of_mem hc0A, hSA]
        omega
      have hSB' : SB'.card = m' := by
        dsimp [SB']
        rw [Finset.card_erase_of_mem hc1_mem_erB, Finset.card_erase_of_mem hc0B, hSB]
        omega
      have hsite' (s : Fin g) : codeSiteCount g SA' s = codeSiteCount g SB' s := by
        by_cases hs : s = s₀
        · subst hs
          unfold codeSiteCount
          have h0A' : c₀ ∉ SA' := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          have h1A' : c₁ ∉ SA' := fun h => (Finset.mem_erase.mp h).1 rfl
          have h0B' : c₀ ∉ SB' := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          have h1B' : c₁ ∉ SB' := fun h => (Finset.mem_erase.mp h).1 rfl
          change (if c₀ ∈ SA' then 1 else 0) + (if c₁ ∈ SA' then 1 else 0) =
            (if c₀ ∈ SB' then 1 else 0) + (if c₁ ∈ SB' then 1 else 0)
          rw [ite_eq_right h0A', ite_eq_right h1A', ite_eq_right h0B', ite_eq_right h1B']
        · have hne00 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ≠ c₀ :=
            Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [c₀]; omega)
          have hne01 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ≠ c₁ :=
            Fin.ne_of_val_ne (by dsimp [c₁]; omega)
          have hne10 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ≠ c₀ :=
            Fin.ne_of_val_ne (by dsimp [c₀]; omega)
          have hne11 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ≠ c₁ :=
            Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [c₁]; omega)
          have hEqA : codeSiteCount g SA' s = codeSiteCount g SA s := by
            unfold codeSiteCount
            simp [SA', Finset.mem_erase, hne00, hne01, hne10, hne11]
          have hEqB : codeSiteCount g SB' s = codeSiteCount g SB s := by
            unfold codeSiteCount
            simp [SB', Finset.mem_erase, hne00, hne01, hne10, hne11]
          rw [hEqA, hEqB, hsite s]
      have hD' : doubleSiteFinset g SA' = (doubleSiteFinset g SA).erase s₀ := by
        ext s
        simp only [doubleSiteFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, SA']
        by_cases hs : s = s₀
        · subst hs; simp [c₀, c₁]
        · have hne00 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ≠ c₀ :=
            Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [c₀]; omega)
          have hne01 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ≠ c₁ :=
            Fin.ne_of_val_ne (by dsimp [c₁]; omega)
          have hne10 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ≠ c₀ :=
            Fin.ne_of_val_ne (by dsimp [c₀]; omega)
          have hne11 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ≠ c₁ :=
            Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [c₁]; omega)
          simp [hs, hne00, hne01, hne10, hne11]
      have hd' : (doubleSiteFinset g SA').card = d := by
        rw [hD', Finset.card_erase_of_mem hs₀D, hd_succ]; omega
      have hn00' : n00SiteFinset g SA' SB' = n00SiteFinset g SA SB := by
        ext s
        by_cases hs : s = s₀
        · rw [hs]
          have hL : s₀ ∉ n00SiteFinset g SA' SB' := by
            intro h
            have hc0_in : c₀ ∈ SA' := (Finset.mem_filter.mp h).2.1
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp hc0_in).2).1 rfl
          have hR : s₀ ∉ n00SiteFinset g SA SB := by
            intro h; exact (Finset.mem_filter.mp h).2.2.1 hc1A
          exact ⟨fun h => False.elim (hL h), fun h => False.elim (hR h)⟩
        · have hne00 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ≠ c₀ :=
            Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [c₀]; omega)
          have hne01 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ≠ c₁ :=
            Fin.ne_of_val_ne (by dsimp [c₁]; omega)
          have hne10 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ≠ c₀ :=
            Fin.ne_of_val_ne (by dsimp [c₀]; omega)
          have hne11 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ≠ c₁ :=
            Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [c₁]; omega)
          simp [n00SiteFinset, SA', SB', Finset.mem_erase, hne00, hne01, hne10, hne11]
      have hn11' : n11SiteFinset g SA' SB' = n11SiteFinset g SA SB := by
        ext s
        by_cases hs : s = s₀
        · rw [hs]
          have hL : s₀ ∉ n11SiteFinset g SA' SB' := by
            intro h
            have hc1_not : c₁ ∉ SA' := Finset.notMem_erase c₁ _
            exact hc1_not ((Finset.mem_filter.mp h).2.1)
          have hR : s₀ ∉ n11SiteFinset g SA SB := by
            intro h; exact (Finset.mem_filter.mp h).2.2.1 hc0A
          exact ⟨fun h => False.elim (hL h), fun h => False.elim (hR h)⟩
        · have hne00 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ≠ c₀ :=
            Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [c₀]; omega)
          have hne01 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ≠ c₁ :=
            Fin.ne_of_val_ne (by dsimp [c₁]; omega)
          have hne10 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ≠ c₀ :=
            Fin.ne_of_val_ne (by dsimp [c₀]; omega)
          have hne11 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ≠ c₁ :=
            Fin.ne_of_val_ne (by have := fun h => hs (Fin.ext h); dsimp [c₁]; omega)
          simp [n11SiteFinset, SA', SB', Finset.mem_erase, hne00, hne01, hne10, hne11]
      have heA_skip : (fun r : Fin m' => eA (skipTwo2 r₀ r₁ hr01_lt r)) =
          fun r => SA'.orderEmbOfFin hSA' r := by
        refine Finset.orderEmbOfFin_unique hSA' (fun r => ?_)
          (eA.strictMono.comp (skipTwo2_strictMono hr01_lt))
        obtain ⟨hne0, hne1⟩ := skipTwo2_ne hr01_lt r
        have hnec0 : eA (skipTwo2 r₀ r₁ hr01_lt r) ≠ c₀ := fun h =>
          hne0 (eA.injective (h.trans hr₀A.symm))
        have hnec1 : eA (skipTwo2 r₀ r₁ hr01_lt r) ≠ c₁ := fun h =>
          hne1 (eA.injective (h.trans hr₁A.symm))
        exact Finset.mem_erase.mpr ⟨hnec1, Finset.mem_erase.mpr ⟨hnec0,
          Finset.orderEmbOfFin_mem SA hSA _⟩⟩
      have heB_skip : (fun r : Fin m' => eB (skipTwo2 r₀ r₁ hr01_lt r)) =
          fun r => SB'.orderEmbOfFin hSB' r := by
        refine Finset.orderEmbOfFin_unique hSB' (fun r => ?_)
          (eB.strictMono.comp (skipTwo2_strictMono hr01_lt))
        obtain ⟨hne0, hne1⟩ := skipTwo2_ne hr01_lt r
        have hnec0 : eB (skipTwo2 r₀ r₁ hr01_lt r) ≠ c₀ := fun h =>
          hne0 (eB.injective (h.trans hr₀B.symm))
        have hnec1 : eB (skipTwo2 r₀ r₁ hr01_lt r) ≠ c₁ := fun h =>
          hne1 (eB.injective (h.trans hr₁B.symm))
        exact Finset.mem_erase.mpr ⟨hnec1, Finset.mem_erase.mpr ⟨hnec0,
          Finset.orderEmbOfFin_mem SB hSB _⟩⟩
      let ρ := movePairLast hr01_lt
      let fA : Fin (m' + 2) → Fin (2 * g) := fun idx => eA (ρ idx)
      let fB : Fin (m' + 2) → Fin (2 * g) := fun idx => eB (ρ idx)
      have hfA_lt (r : Fin m') : fA ⟨r.1, by omega⟩ = SA'.orderEmbOfFin hSA' r := by
        dsimp [fA, ρ]; rw [movePairLast_lt hr01_lt r]; exact congrFun heA_skip r
      have hfB_lt (r : Fin m') : fB ⟨r.1, by omega⟩ = SB'.orderEmbOfFin hSB' r := by
        dsimp [fB, ρ]; rw [movePairLast_lt hr01_lt r]; exact congrFun heB_skip r
      have hfA_m0 : fA ⟨m', by omega⟩ = c₀ := by
        dsimp [fA, ρ]; rw [movePairLast_m hr01_lt, hr₀A]
      have hfB_m0 : fB ⟨m', by omega⟩ = c₀ := by
        dsimp [fB, ρ]; rw [movePairLast_m hr01_lt, hr₀B]
      have hfA_m1 : fA ⟨m' + 1, by omega⟩ = c₁ := by
        dsimp [fA, ρ]; rw [movePairLast_m_succ hr01_lt, hr₁A]
      have hfB_m1 : fB ⟨m' + 1, by omega⟩ = c₁ := by
        dsimp [fB, ρ]; rw [movePairLast_m_succ hr01_lt, hr₁B]
      have hfA_site_ne (idx : Fin (m' + 2)) (hidx : idx.1 < m') :
          (fA idx).1 / 2 ≠ s₀.1 := by
        have hEq := hfA_lt ⟨idx.1, hidx⟩
        have hmem : SA'.orderEmbOfFin hSA' ⟨idx.1, hidx⟩ ∈ SA' :=
          Finset.orderEmbOfFin_mem SA' hSA' _
        intro hs
        have h0or1 : (SA'.orderEmbOfFin hSA' ⟨idx.1, hidx⟩) = c₀ ∨
            (SA'.orderEmbOfFin hSA' ⟨idx.1, hidx⟩) = c₁ := by
          have hv : (SA'.orderEmbOfFin hSA' ⟨idx.1, hidx⟩).1 / 2 = s₀.1 := by
            rw [← hEq]; exact hs
          by_cases hm2 : (SA'.orderEmbOfFin hSA' ⟨idx.1, hidx⟩).1 % 2 = 0
          · left; apply Fin.ext; dsimp [c₀]; omega
          · right; apply Fin.ext; dsimp [c₁]; omega
        rcases h0or1 with h0 | h1
        · rw [h0] at hmem
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
        · rw [h1] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
      have hf_site_eq (idx : Fin (m' + 2)) : (fA idx).1 / 2 = (fB idx).1 / 2 :=
        halign (ρ idx)

      have hspan (n : Fin (m' + 2)) :
          canMonTuple L R (k := m' + 2) a b n ∈ elem11Span (powerLattice L 2) :=
        canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
      have hspan' (a' b' : ℕ) (n : Fin m') :
          canMonTuple L R (k := m') a' b' n ∈ elem11Span (powerLattice L 2) :=
        canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a' b' n)
      -- Reindex `(eA, eB)` by `ρ` on both sides (`sign(ρ) * sign(ρ) = 1`)
      have hreidx :
          iterPairContraction (m' + 2)
            (fun r => vecOfCode u (eA r)) (fun r => vecOfCode u (eB r))
            ((torusDeRhamEquiv (powerLattice L 2) (2 * (m' + 2))).symm
              (canMonomial L R (m' + 2) a b)) =
          iterPairContraction (m' + 2)
            (fun r => vecOfCode u (fA r)) (fun r => vecOfCode u (fB r))
            ((torusDeRhamEquiv (powerLattice L 2) (2 * (m' + 2))).symm
              (canMonomial L R (m' + 2) a b)) := by
        unfold canMonomial
        rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) (m' + 2) _ hspan,
          iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) (m' + 2) _ hspan]
        let mulρ : Equiv.Perm (Fin (m' + 2)) ≃ Equiv.Perm (Fin (m' + 2)) :=
          Equiv.mulLeft ρ
        rw [← mulρ.sum_comp]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← mulρ.sum_comp]
        refine Finset.sum_congr rfl fun τ _ => ?_
        dsimp [mulρ, fA, fB]
        have hsign : (Equiv.Perm.sign (ρ * σ) : ℤ) * (Equiv.Perm.sign (ρ * τ) : ℤ) =
            (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) := by
          rw [map_mul, map_mul]
          rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
        rw [smul_smul, smul_smul, hsign]
      rw [hreidx]
      -- Pull off the double site at `{m', m' + 1}` via `(p : ordered distinct pair) × Equiv.Perm (Fin m')`
      let t₀ : Fin (m' + 2) := ⟨m', by omega⟩
      let t₁ : Fin (m' + 2) := ⟨m' + 1, by omega⟩
      have ht01 : t₀ ≠ t₁ := Fin.ne_of_val_ne (by dsimp [t₀, t₁]; omega)
      -- Decompose `σ : Perm (Fin (m' + 2))` and `τ : Perm (Fin (m' + 2))` independently via
      -- `(n₀, n₁, σ')` (`n₀ = σ⁻¹ t₀`, `n₁ = σ⁻¹ t₁`)?WAIT:
      -- Even simpler! Notice `τ` MUST satisfy `(fB (τ n₀)).1 / 2 = s₀.1` and `(fB (τ n₁)).1 / 2 = s₀.1`!
      -- Since ONLY `t₀` and `t₁` in `Fin (m' + 2)` have `(fB idx).1 / 2 = s₀.1`,
      -- `{τ n₀, τ n₁} = {t₀, t₁}`, so either `(τ n₀ = t₀ ∧ τ n₁ = t₁)` (same pair as `σ`, relative sign
      -- on `{t₀, t₁}` is `+1`!) OR `(τ n₀ = t₁ ∧ τ n₁ = t₀)` (swapped pair `sw * τ` vs `σ`, relative sign `-1`!)!!
      -- Look how clean THAT is: `τ` doesn't have to equal `σ` on `Fin m'` (since `SA'` can STILL have `d`
      -- other double sites!), instead `τ = sw^ε * τ_aligned` where `τ_aligned n₀ = t₀` and `τ_aligned n₁ = t₁`,
      -- i.e. `σ = permFromPair2 p σ'` AND `τ = permFromPair2 p τ'` OR `sw * permFromPair2 p τ'` FOR THE **SAME**
      -- PAIR `p = (n₀, n₁)`!!
      let PairT := PairT2 m'
      let mkPerm : PairT → Equiv.Perm (Fin m') → Equiv.Perm (Fin (m' + 2)) := mkPermPair2
      have hmk_n0 (p : PairT) (π : Equiv.Perm (Fin m')) : mkPerm p π p.1.1 = t₀ :=
        mkPermPair2_n0 p π
      have hmk_n1 (p : PairT) (π : Equiv.Perm (Fin m')) : mkPerm p π p.1.2 = t₁ :=
        mkPermPair2_n1 p π
      have hmk_skip := @mkPermPair2_skip m'
      have hmk_sign_mul := @mkPermPair2_sign_mul m'
      let eqvPerm : PairT × Equiv.Perm (Fin m') ≃ Equiv.Perm (Fin (m' + 2)) :=
        mkPermPairEquiv m'
      unfold canMonomial
      rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) (m' + 2) _ hspan]
      rw [← eqvPerm.sum_comp, Fintype.sum_prod_type]
      conv_lhs =>
        arg 2; ext p; arg 2; ext π₁
        rw [← eqvPerm.sum_comp, Fintype.sum_prod_type]
      let sw : Equiv.Perm (Fin (m' + 2)) := Equiv.swap t₀ t₁
      have hsite_fB_iff (idx : Fin (m' + 2)) :
          (fB idx).1 / 2 = s₀.1 ↔ (idx = t₀ ∨ idx = t₁) := by
        rw [← hf_site_eq idx]
        by_cases hlt_m : idx.1 < m'
        · have hne := hfA_site_ne idx hlt_m
          have h1 : idx ≠ t₀ := Fin.ne_of_val_ne (by dsimp [t₀]; omega)
          have h2 : idx ≠ t₁ := Fin.ne_of_val_ne (by dsimp [t₁]; omega)
          simp [hne, h1, h2]
        · have hor : idx = t₀ ∨ idx = t₁ := by
            by_cases hm : idx.1 = m'
            · exact Or.inl (Fin.ext hm)
            · exact Or.inr (Fin.ext (by have := idx.2; dsimp [t₁]; omega))
          rcases hor with rfl | rfl
          · dsimp only [t₀]; rw [hfA_m0]; simp only [true_or, iff_true]; dsimp [c₀]; omega
          · dsimp only [t₁]; rw [hfA_m1]; simp only [or_true, iff_true]; dsimp [c₁]; omega
      let swapPair : PairT → PairT := swapPairT2
      have hswap_ne (p : PairT) : p ≠ swapPair p := fun h =>
        p.2 (congrArg (fun q : PairT => q.1.1) h)
      have hmk_swapPair (p : PairT) (π : Equiv.Perm (Fin m')) :
          mkPerm (swapPair p) π = sw * mkPerm p π := mkPermPair2_swap p π
      -- Evaluate inner sum over `q : PairT` for fixed `p, π₁`:
      let pairSetAB : Finset PairT :=
        Finset.univ.filter fun p => p.1.1.1 < a ∧ a ≤ p.1.2.1 ∧ p.1.2.1 < a + b
      let pairSetCC : Finset PairT :=
        Finset.univ.filter fun p => a + b ≤ p.1.1.1 ∧ a + b ≤ p.1.2.1
      have hper_p (p : PairT) :
          (∑ π₁ : Equiv.Perm (Fin m'), ∑ q : PairT, ∑ π₂ : Equiv.Perm (Fin m'),
            (Equiv.Perm.sign (eqvPerm (p, π₁)) : ℤ) •
              (Equiv.Perm.sign (eqvPerm (q, π₂)) : ℤ) •
              ∏ n : Fin (m' + 2),
                h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b n)
                  (vecOfCode u (fA (eqvPerm (p, π₁) n)))
                  (vecOfCode u (fB (eqvPerm (q, π₂) n)))) =
          if p ∈ pairSetAB then
            (fMon m' (a - 1) (b - 1) d
              (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ)
          else if p ∈ pairSetCC then
            -(fMon m' a b d
              (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ)
          else 0 := by
        have hq_vanish (π₁ : Equiv.Perm (Fin m')) (q : PairT)
            (hq1 : q ≠ p) (hq2 : q ≠ swapPair p) (π₂ : Equiv.Perm (Fin m')) :
            (∏ n : Fin (m' + 2),
              h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b n)
                (vecOfCode u (fA (eqvPerm (p, π₁) n)))
                (vecOfCode u (fB (eqvPerm (q, π₂) n)))) = 0 := by
          have heqv_p : eqvPerm (p, π₁) = mkPerm p π₁ := rfl
          have heqv_q : eqvPerm (q, π₂) = mkPerm q π₂ := rfl
          rw [heqv_p, heqv_q]
          by_cases hnot0 : (fB (mkPerm q π₂ p.1.1)).1 / 2 ≠ s₀.1
          · refine Finset.prod_eq_zero (Finset.mem_univ p.1.1) ?_
            rw [h11Form_canMonTuple_vecOfCode L R u hu a b p.1.1, hmk_n0, hfA_m0]
            have hc0_s : c₀.1 / 2 = s₀.1 := by dsimp [c₀]; omega
            rw [hc0_s, ite_eq_right hnot0.symm]
          · push Not at hnot0
            by_cases hnot1 : (fB (mkPerm q π₂ p.1.2)).1 / 2 ≠ s₀.1
            · refine Finset.prod_eq_zero (Finset.mem_univ p.1.2) ?_
              rw [h11Form_canMonTuple_vecOfCode L R u hu a b p.1.2, hmk_n1, hfA_m1]
              have hc1_s : c₁.1 / 2 = s₀.1 := by dsimp [c₁]; omega
              rw [hc1_s, ite_eq_right hnot1.symm]
            · push Not at hnot1
              have hor0 := (hsite_fB_iff _).mp hnot0
              have hor1 := (hsite_fB_iff _).mp hnot1
              rcases hor0 with h0t0 | h0t1 <;> rcases hor1 with h1t0 | h1t1
              · exact False.elim (p.2 ((mkPerm q π₂).injective (h0t0.trans h1t0.symm)))
              · have hpq1 : q.1.1 = p.1.1 :=
                  (mkPerm q π₂).injective ((hmk_n0 q π₂).trans h0t0.symm)
                have hpq2 : q.1.2 = p.1.2 :=
                  (mkPerm q π₂).injective ((hmk_n1 q π₂).trans h1t1.symm)
                exact False.elim (hq1 (Subtype.ext (Prod.ext hpq1 hpq2)))
              · have hpq1 : q.1.1 = p.1.2 :=
                  (mkPerm q π₂).injective ((hmk_n0 q π₂).trans h1t0.symm)
                have hpq2 : q.1.2 = p.1.1 :=
                  (mkPerm q π₂).injective ((hmk_n1 q π₂).trans h0t1.symm)
                exact False.elim (hq2 (Subtype.ext (Prod.ext hpq1 hpq2)))
              · exact False.elim (p.2 ((mkPerm q π₂).injective (h0t1.trans h1t1.symm)))
        let nmin : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
        let nmax : Fin (m' + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
        have hlt : nmin.1 < nmax.1 := by
          have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
          dsimp [nmin, nmax]; split_ifs <;> omega
        have hset_eq :
            ((Finset.univ.erase p.1.1).erase p.1.2 : Finset (Fin (m' + 2))) =
              Finset.univ.image (skipTwo2 nmin nmax hlt) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
          refine ⟨fun ⟨hx2, hx1⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
          · have hxmin : x ≠ nmin := by dsimp [nmin]; split_ifs <;> assumption
            have hxmax : x ≠ nmax := by dsimp [nmax]; split_ifs <;> assumption
            exact exists_skipTwo2_of_ne hlt hxmin hxmax
          · rw [← hr]
            obtain ⟨hmin, hmax⟩ := skipTwo2_ne hlt r
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rw [h] at hmin hmax; dsimp [nmin, nmax] at hmin hmax; split_ifs at hmin hmax
              · exact hmax rfl
              · exact hmin rfl
            · rw [h] at hmin hmax; dsimp [nmin, nmax] at hmin hmax; split_ifs at hmin hmax
              · exact hmin rfl
              · exact hmax rfl
        have hCollapse (π₁ : Equiv.Perm (Fin m')) :
            (∑ q : PairT, ∑ π₂ : Equiv.Perm (Fin m'),
              (Equiv.Perm.sign (eqvPerm (p, π₁)) : ℤ) •
                (Equiv.Perm.sign (eqvPerm (q, π₂)) : ℤ) •
                ∏ n : Fin (m' + 2),
                  h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b n)
                    (vecOfCode u (fA (eqvPerm (p, π₁) n)))
                    (vecOfCode u (fB (eqvPerm (q, π₂) n)))) =
            ((if p ∈ pairSetAB then (1 : ℂ) else if p ∈ pairSetCC then (-1 : ℂ) else 0) *
              ∑ π₂ : Equiv.Perm (Fin m'),
                (Equiv.Perm.sign π₁ : ℤ) • (Equiv.Perm.sign π₂ : ℤ) •
                  ∏ r : Fin m',
                    h11Form (powerLattice L 2)
                      (canMonTuple L R (k := m' + 2) a b (skipTwo2 nmin nmax hlt r))
                      (vecOfCode u (SA'.orderEmbOfFin hSA' (π₁ r)))
                      (vecOfCode u (SB'.orderEmbOfFin hSB' (π₂ r)))) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
          have hmem_sw : swapPair p ∈ (Finset.univ.erase p : Finset PairT) :=
            Finset.mem_erase.mpr ⟨(hswap_ne p).symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem_sw]
          have hrest0 :
              (∑ q ∈ (Finset.univ.erase p).erase (swapPair p),
                ∑ π₂ : Equiv.Perm (Fin m'),
                  (Equiv.Perm.sign (eqvPerm (p, π₁)) : ℤ) •
                    (Equiv.Perm.sign (eqvPerm (q, π₂)) : ℤ) •
                    ∏ n : Fin (m' + 2),
                      h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b n)
                        (vecOfCode u (fA (eqvPerm (p, π₁) n)))
                        (vecOfCode u (fB (eqvPerm (q, π₂) n)))) = 0 := by
            refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun π₂ _ => ?_
            have hq2 : q ≠ swapPair p := (Finset.mem_erase.mp hq).1
            have hq1 : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
            rw [hq_vanish π₁ q hq1 hq2 π₂, smul_zero, smul_zero]
          rw [hrest0, add_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π₂ _ => ?_
          have heqv_p1 : eqvPerm (p, π₁) = mkPerm p π₁ := rfl
          have heqv_p2 : eqvPerm (p, π₂) = mkPerm p π₂ := rfl
          have heqv_sw : eqvPerm (swapPair p, π₂) = mkPerm (swapPair p) π₂ := rfl
          rw [heqv_p1, heqv_p2, heqv_sw, smul_smul, smul_smul, smul_smul]
          have hsign_same := hmk_sign_mul p π₁ π₂
          have hsign_sw :
              (Equiv.Perm.sign (mkPerm p π₁) : ℤ) *
                (Equiv.Perm.sign (mkPerm (swapPair p) π₂) : ℤ) =
              -((Equiv.Perm.sign π₁ : ℤ) * (Equiv.Perm.sign π₂ : ℤ)) := by
            rw [hmk_swapPair, map_mul, Equiv.Perm.sign_swap ht01]
            simp only [Units.val_mul, Units.val_neg, Units.val_one]
            linarith [hmk_sign_mul p π₁ π₂]
          rw [hsign_same, hsign_sw]
          have hn1_er : p.1.2 ∈ (Finset.univ.erase p.1.1 : Finset (Fin (m' + 2))) :=
            Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩
          have hsplit_prod (τ_perm : Equiv.Perm (Fin (m' + 2))) :
              (∏ n : Fin (m' + 2),
                h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b n)
                  (vecOfCode u (fA (mkPerm p π₁ n)))
                  (vecOfCode u (fB (τ_perm n)))) =
              h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b p.1.1)
                  (vecOfCode u (fA (mkPerm p π₁ p.1.1))) (vecOfCode u (fB (τ_perm p.1.1))) *
                h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b p.1.2)
                  (vecOfCode u (fA (mkPerm p π₁ p.1.2))) (vecOfCode u (fB (τ_perm p.1.2))) *
                ∏ n ∈ (Finset.univ.erase p.1.1).erase p.1.2,
                  h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b n)
                    (vecOfCode u (fA (mkPerm p π₁ n)))
                    (vecOfCode u (fB (τ_perm n))) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1.1),
              ← Finset.mul_prod_erase _ _ hn1_er, mul_assoc]
          rw [hsplit_prod (mkPerm p π₂), hsplit_prod (mkPerm (swapPair p) π₂)]
          have htail_eq :
              (∏ n ∈ (Finset.univ.erase p.1.1).erase p.1.2,
                h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b n)
                  (vecOfCode u (fA (mkPerm p π₁ n)))
                  (vecOfCode u (fB (mkPerm (swapPair p) π₂ n)))) =
              ∏ r : Fin m',
                h11Form (powerLattice L 2)
                  (canMonTuple L R (k := m' + 2) a b (skipTwo2 nmin nmax hlt r))
                  (vecOfCode u (SA'.orderEmbOfFin hSA' (π₁ r)))
                  (vecOfCode u (SB'.orderEmbOfFin hSB' (π₂ r))) := by
            rw [hset_eq, Finset.prod_image
              (fun r₁ _ r₂ _ h => (skipTwo2_strictMono hlt).injective h)]
            refine Finset.prod_congr rfl fun r _ => ?_
            have hs1 := hmk_skip p π₁ r
            have hs2 := hmk_skip p π₂ r
            dsimp only at hs1 hs2
            rw [hmk_swapPair, Equiv.Perm.coe_mul, Function.comp_apply, hs1, hs2]
            have hne_t0 : (⟨(π₂ r).1, by omega⟩ : Fin (m' + 2)) ≠ t₀ :=
              Fin.ne_of_val_ne (by dsimp [t₀]; omega)
            have hne_t1 : (⟨(π₂ r).1, by omega⟩ : Fin (m' + 2)) ≠ t₁ :=
              Fin.ne_of_val_ne (by dsimp [t₁]; omega)
            have hsw_r : sw ⟨(π₂ r).1, by omega⟩ = ⟨(π₂ r).1, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne hne_t0 hne_t1
            rw [hsw_r, hfA_lt (π₁ r), hfB_lt (π₂ r)]
          have htail_same :
              (∏ n ∈ (Finset.univ.erase p.1.1).erase p.1.2,
                h11Form (powerLattice L 2) (canMonTuple L R (k := m' + 2) a b n)
                  (vecOfCode u (fA (mkPerm p π₁ n)))
                  (vecOfCode u (fB (mkPerm p π₂ n)))) =
              ∏ r : Fin m',
                h11Form (powerLattice L 2)
                  (canMonTuple L R (k := m' + 2) a b (skipTwo2 nmin nmax hlt r))
                  (vecOfCode u (SA'.orderEmbOfFin hSA' (π₁ r)))
                  (vecOfCode u (SB'.orderEmbOfFin hSB' (π₂ r))) := by
            rw [hset_eq, Finset.prod_image
              (fun r₁ _ r₂ _ h => (skipTwo2_strictMono hlt).injective h)]
            refine Finset.prod_congr rfl fun r _ => ?_
            have hs1 := hmk_skip p π₁ r
            have hs2 := hmk_skip p π₂ r
            dsimp only at hs1 hs2
            rw [hs1, hs2, hfA_lt (π₁ r), hfB_lt (π₂ r)]
          rw [htail_same, htail_eq]
          have hsw_n0 : mkPerm (swapPair p) π₂ p.1.1 = t₁ :=
            mkPermPair2_n1 (swapPairT2 p) π₂
          have hsw_n1 : mkPerm (swapPair p) π₂ p.1.2 = t₀ :=
            mkPermPair2_n0 (swapPairT2 p) π₂
          rw [hmk_n0 p π₁, hmk_n0 p π₂, hmk_n1 p π₁, hmk_n1 p π₂,
            hsw_n0, hsw_n1]
          dsimp only [t₀, t₁]
          rw [hfA_m0, hfA_m1, hfB_m0, hfB_m1]
          rw [h11Form_canMonTuple_vecOfCode L R u hu a b p.1.1,
            h11Form_canMonTuple_vecOfCode L R u hu a b p.1.2,
            h11Form_canMonTuple_vecOfCode L R u hu a b p.1.1,
            h11Form_canMonTuple_vecOfCode L R u hu a b p.1.2]
          have hc0_div : c₀.1 / 2 = s₀.1 := by dsimp [c₀]; omega
          have hc1_div : c₁.1 / 2 = s₀.1 := by dsimp [c₁]; omega
          have hc0_mod : c₀.1 % 2 = 0 := by dsimp [c₀]; omega
          have hc1_mod : c₁.1 % 2 = 1 := by dsimp [c₁]; omega
          simp only [hc0_div, hc1_div, hc0_mod, hc1_mod, ↓reduceIte,
            zsmul_eq_mul, Int.cast_mul, Int.cast_neg]
          -- Evaluate `monPairVal a b p.1.1.1 0 0 * monPairVal a b p.1.2.1 1 1 -
          --           monPairVal a b p.1.1.1 0 1 * monPairVal a b p.1.2.1 1 0`
          have hdet_val :
              ((monPairVal a b p.1.1.1 0 0 : ℂ) * (monPairVal a b p.1.2.1 1 1 : ℂ) -
                (monPairVal a b p.1.1.1 0 1 : ℂ) * (monPairVal a b p.1.2.1 1 0 : ℂ)) =
              if p ∈ pairSetAB then 1 else if p ∈ pairSetCC then -1 else 0 := by
            have hreal :
                monPairVal a b p.1.1.1 0 0 * monPairVal a b p.1.2.1 1 1 -
                  monPairVal a b p.1.1.1 0 1 * monPairVal a b p.1.2.1 1 0 =
                if p.1.1.1 < a ∧ a ≤ p.1.2.1 ∧ p.1.2.1 < a + b then (1 : ℝ)
                else if a + b ≤ p.1.1.1 ∧ a + b ≤ p.1.2.1 then (-1 : ℝ)
                else 0 := by
              unfold monPairVal
              by_cases h0a : p.1.1.1 < a
              · have h0ab : p.1.1.1 < a + b := by omega
                have hn0ge : ¬(a + b ≤ p.1.1.1) := by omega
                by_cases h1a : p.1.2.1 < a
                · have hn1ge : ¬(a ≤ p.1.2.1) := by omega
                  simp [h0a, h1a, hn1ge, hn0ge]
                · by_cases h1ab : p.1.2.1 < a + b
                  · have h1ge : a ≤ p.1.2.1 := by omega
                    simp [h0a, h1a, h1ab, h1ge]
                  · simp [h0a, h1a, h1ab, hn0ge]
              · by_cases h0ab : p.1.1.1 < a + b
                · have hn0ge : ¬(a + b ≤ p.1.1.1) := by omega
                  by_cases h1a : p.1.2.1 < a <;> by_cases h1ab : p.1.2.1 < a + b <;>
                    simp [h0a, h0ab, h1a, h1ab, hn0ge]
                · have h0ge : a + b ≤ p.1.1.1 := by omega
                  by_cases h1a : p.1.2.1 < a
                  · have h1ab : p.1.2.1 < a + b := by omega
                    have hn1ge : ¬(a + b ≤ p.1.2.1) := by omega
                    simp [h0a, h0ab, h1a, hn1ge]
                  · by_cases h1ab : p.1.2.1 < a + b
                    · have hn1ge : ¬(a + b ≤ p.1.2.1) := by omega
                      simp [h0a, h0ab, h1a, h1ab, hn1ge]
                    · have h1ge : a + b ≤ p.1.2.1 := by omega
                      simp [h0a, h0ab, h1a, h1ab, h0ge, h1ge]
            have hcast := congrArg Complex.ofReal hreal
            push_cast at hcast
            rw [hcast]
            simp only [pairSetAB, pairSetCC, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> simp
          linear_combination
            (((Equiv.Perm.sign π₁ : ℤ) : ℂ) * ((Equiv.Perm.sign π₂ : ℤ) : ℂ) *
              ∏ r : Fin m',
                h11Form (powerLattice L 2)
                  (canMonTuple L R (k := m' + 2) a b (skipTwo2 nmin nmax hlt r))
                  (vecOfCode u (SA'.orderEmbOfFin hSA' (π₁ r)))
                  (vecOfCode u (SB'.orderEmbOfFin hSB' (π₂ r)))) * hdet_val
        simp_rw [hCollapse, ← Finset.mul_sum]
        by_cases hpAB : p ∈ pairSetAB
        · simp only [hpAB, ↓reduceIte, one_mul]
          obtain ⟨hn0, hn1a, hn1b⟩ := (Finset.mem_filter.mp hpAB).2
          have hab_sub : (a - 1) + (b - 1) ≤ m' := by omega
          have htuple_eq (r : Fin m') :
              canMonTuple L R (k := m' + 2) a b (skipTwo2 nmin nmax hlt r) =
                canMonTuple L R (k := m') (a - 1) (b - 1) r := by
            have hlt01 : p.1.1.1 < p.1.2.1 := Nat.lt_of_lt_of_le hn0 hn1a
            have hval : (skipTwo2 nmin nmax hlt r).1 = skipTwoVal2 p.1.1.1 p.1.2.1 r.1 := by
              change skipTwoVal2 nmin.1 nmax.1 r.1 = _
              dsimp [nmin, nmax]; simp [hlt01]
            unfold canMonTuple
            rw [hval]
            exact ite_skipTwoVal2_ab _ _ _ hn0 hn1a hn1b r.1
          have hsum_tu :
              (∑ π₁ : Equiv.Perm (Fin m'), ∑ π₂ : Equiv.Perm (Fin m'),
                (Equiv.Perm.sign π₁ : ℤ) • (Equiv.Perm.sign π₂ : ℤ) •
                  ∏ r : Fin m',
                    h11Form (powerLattice L 2)
                      (canMonTuple L R (k := m' + 2) a b (skipTwo2 nmin nmax hlt r))
                      (vecOfCode u (SA'.orderEmbOfFin hSA' (π₁ r)))
                      (vecOfCode u (SB'.orderEmbOfFin hSB' (π₂ r)))) =
              (∑ π₁ : Equiv.Perm (Fin m'), ∑ π₂ : Equiv.Perm (Fin m'),
                (Equiv.Perm.sign π₁ : ℤ) • (Equiv.Perm.sign π₂ : ℤ) •
                  ∏ r : Fin m',
                    h11Form (powerLattice L 2)
                      (canMonTuple L R (k := m') (a - 1) (b - 1) r)
                      (vecOfCode u (SA'.orderEmbOfFin hSA' (π₁ r)))
                      (vecOfCode u (SB'.orderEmbOfFin hSB' (π₂ r)))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              congrArg _ (congrArg _ (Finset.prod_congr rfl fun r _ => by rw [htuple_eq r]))
          rw [hsum_tu]
          have hcup := iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m'
            (canMonTuple L R (k := m') (a - 1) (b - 1)) (hspan' (a - 1) (b - 1))
            (fun z => vecOfCode u (SA'.orderEmbOfFin hSA' z))
            (fun z => vecOfCode u (SB'.orderEmbOfFin hSB' z))
          rw [← hcup]
          change iterPairContraction m' _ _
              ((torusDeRhamEquiv (powerLattice L 2) (2 * m')).symm
                (canMonomial L R m' (a - 1) (b - 1))) = _
          rw [iterPairContraction_canMonomial_aligned L R hB u hu d m' (a - 1) (b - 1)
            hab_sub SA' SB' hSA' hSB' hsite' hd', hn00', hn11']
        · simp only [hpAB, ↓reduceIte]
          by_cases hpCC : p ∈ pairSetCC
          · simp only [hpCC, ↓reduceIte, neg_one_mul]
            obtain ⟨hc0_ge, hc1_ge⟩ := (Finset.mem_filter.mp hpCC).2
            have hab_m' : a + b ≤ m' := by
              have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
              have := p.1.1.2; have := p.1.2.2; omega
            have htuple_eq (r : Fin m') :
                canMonTuple L R (k := m' + 2) a b (skipTwo2 nmin nmax hlt r) =
                  canMonTuple L R (k := m') a b r := by
              have hmin_ge : a + b ≤ nmin.1 := by dsimp [nmin]; split_ifs <;> assumption
              unfold canMonTuple
              exact ite_skipTwoVal2_cc _ _ _ hmin_ge r.1
            have hsum_tu :
                (∑ π₁ : Equiv.Perm (Fin m'), ∑ π₂ : Equiv.Perm (Fin m'),
                  (Equiv.Perm.sign π₁ : ℤ) • (Equiv.Perm.sign π₂ : ℤ) •
                    ∏ r : Fin m',
                      h11Form (powerLattice L 2)
                        (canMonTuple L R (k := m' + 2) a b (skipTwo2 nmin nmax hlt r))
                        (vecOfCode u (SA'.orderEmbOfFin hSA' (π₁ r)))
                        (vecOfCode u (SB'.orderEmbOfFin hSB' (π₂ r)))) =
                (∑ π₁ : Equiv.Perm (Fin m'), ∑ π₂ : Equiv.Perm (Fin m'),
                  (Equiv.Perm.sign π₁ : ℤ) • (Equiv.Perm.sign π₂ : ℤ) •
                    ∏ r : Fin m',
                      h11Form (powerLattice L 2)
                        (canMonTuple L R (k := m') a b r)
                        (vecOfCode u (SA'.orderEmbOfFin hSA' (π₁ r)))
                        (vecOfCode u (SB'.orderEmbOfFin hSB' (π₂ r)))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                congrArg _ (congrArg _ (Finset.prod_congr rfl fun r _ => by rw [htuple_eq r]))
            rw [hsum_tu]
            have hcup := iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m'
              (canMonTuple L R (k := m') a b) (hspan' a b)
              (fun z => vecOfCode u (SA'.orderEmbOfFin hSA' z))
              (fun z => vecOfCode u (SB'.orderEmbOfFin hSB' z))
            rw [← hcup]
            change -iterPairContraction m' _ _
                ((torusDeRhamEquiv (powerLattice L 2) (2 * m')).symm
                  (canMonomial L R m' a b)) = _
            rw [iterPairContraction_canMonomial_aligned L R hB u hu d m' a b
              hab_m' SA' SB' hSA' hSB' hsite' hd', hn00', hn11']
          · simp only [hpCC, ↓reduceIte, zero_mul]
      simp_rw [hper_p]
      have hdisj : Disjoint pairSetAB pairSetCC :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
          have hp1 := (Finset.mem_filter.mp h1).2
          have hp2 := (Finset.mem_filter.mp h2).2
          omega
      have hrew_ite (p : PairT) :
          (if p ∈ pairSetAB then
            (fMon m' (a - 1) (b - 1) d
              (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ)
           else if p ∈ pairSetCC then
            -(fMon m' a b d
              (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ)
           else 0) =
          (if p ∈ pairSetAB then
            (fMon m' (a - 1) (b - 1) d
              (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ)
           else 0) -
          (if p ∈ pairSetCC then
            (fMon m' a b d
              (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ)
           else 0) := by
        by_cases h1 : p ∈ pairSetAB
        · have h2 : p ∉ pairSetCC := Finset.disjoint_left.mp hdisj h1
          simp [h1, h2]
        · by_cases h2 : p ∈ pairSetCC <;> simp [h1, h2]
      simp_rw [hrew_ite, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      let c := m' + 2 - (a + b)
      have hcardAB : pairSetAB.card = a * b := by
        let embAB : Fin a × Fin b → PairT :=
          fun q => ⟨(⟨q.1.1, by omega⟩, ⟨a + q.2.1, by omega⟩),
            Fin.ne_of_val_ne (by dsimp; omega)⟩
        have hinjAB : Function.Injective embAB := by
          rintro ⟨q1a, q1b⟩ ⟨q2a, q2b⟩ h
          have hv1 : q1a.1 = q2a.1 := congrArg (fun z => z.1.1.1) h
          have hv2 : a + q1b.1 = a + q2b.1 := congrArg (fun z => z.1.2.1) h
          exact Prod.ext (Fin.ext hv1) (Fin.ext (Nat.add_left_cancel hv2))
        have himgAB : pairSetAB = Finset.univ.image embAB := by
          ext p
          simp only [pairSetAB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun ⟨h0, _, _⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
          · refine ⟨(⟨p.1.1.1, h0⟩, ⟨p.1.2.1 - a, by omega⟩), ?_⟩
            exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [embAB]; omega)))
          · rw [← hq]; dsimp [embAB]; refine ⟨q.1.2, by omega, by omega⟩
        rw [himgAB, Finset.card_image_of_injective _ hinjAB, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hcardCC : pairSetCC.card = c * (c - 1) := by
        let S_c : Finset (Fin c × Fin c) := Finset.univ.filter fun q : Fin c × Fin c => q.1 ≠ q.2
        let embCC : {q : Fin c × Fin c // q ∈ S_c} → PairT :=
          fun q =>
            have hne : q.1.1 ≠ q.1.2 := (Finset.mem_filter.mp q.2).2
            ⟨(⟨a + b + q.1.1.1, by omega⟩, ⟨a + b + q.1.2.1, by omega⟩),
              Fin.ne_of_val_ne (by
                have : q.1.1.1 ≠ q.1.2.1 := fun h => hne (Fin.ext h)
                dsimp; omega)⟩
        have hinjCC : Function.Injective embCC := by
          rintro ⟨⟨q1a, q1b⟩, _⟩ ⟨⟨q2a, q2b⟩, _⟩ h
          have hv1 : a + b + q1a.1 = a + b + q2a.1 := congrArg (fun z => z.1.1.1) h
          have hv2 : a + b + q1b.1 = a + b + q2b.1 := congrArg (fun z => z.1.2.1) h
          exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel hv1))
            (Fin.ext (Nat.add_left_cancel hv2)))
        have himgCC : pairSetCC = Finset.univ.image embCC := by
          ext p
          simp only [pairSetCC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun ⟨_, _⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
          · have hlt0 : p.1.1.1 - (a + b) < c := by have := p.1.1.2; omega
            have hlt1 : p.1.2.1 - (a + b) < c := by have := p.1.2.2; omega
            have hne_c : (⟨p.1.1.1 - (a + b), hlt0⟩ : Fin c) ≠ ⟨p.1.2.1 - (a + b), hlt1⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp only at hv
              exact p.2 (Fin.ext (by omega))
            refine ⟨⟨(⟨p.1.1.1 - (a + b), hlt0⟩, ⟨p.1.2.1 - (a + b), hlt1⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_c⟩⟩, ?_⟩
            exact Subtype.ext (Prod.ext (Fin.ext (by dsimp [embCC]; omega))
              (Fin.ext (by dsimp [embCC]; omega)))
          · rw [← hq]; dsimp [embCC]; omega
        have hSc_card : S_c.card = c * (c - 1) := by
          have hdiag : (Finset.univ.filter fun q : Fin c × Fin c => q.1 = q.2).card = c := by
            let diagEmb : Fin c → Fin c × Fin c := fun x => (x, x)
            have hEq : (Finset.univ.filter fun q : Fin c × Fin c => q.1 = q.2) =
                Finset.univ.image diagEmb := by
              ext ⟨x, y⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, diagEmb,
                Prod.mk.injEq]
              exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨z, hz1, hz2⟩ => hz1.symm.trans hz2⟩
            rw [hEq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
              Finset.card_univ, Fintype.card_fin]
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin c × Fin c))) (fun q : Fin c × Fin c => q.1 = q.2)
          rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
          have hSc_eq : S_c.card = c * c - c := by dsimp [S_c]; omega
          rw [hSc_eq]
          cases c with
          | zero => rfl
          | succ c' =>
              change (c' + 1) * (c' + 1) - (c' + 1) = (c' + 1) * c'
              have : (c' + 1) * (c' + 1) = (c' + 1) * c' + (c' + 1) := by ring
              omega
        rw [himgCC, Finset.card_image_of_injective _ hinjCC, Finset.card_univ,
          Fintype.card_coe, hSc_card]
      have hsz : 2 * (d + 1) + (n00SiteFinset g SA SB).card +
          (n11SiteFinset g SA SB).card ≤ m' + 2 := by
        have h := two_mul_double_add_n00_add_n11_le_card SA SB
        rw [hd_succ, hSA] at h; exact h
      rw [hcardAB, hcardCC, ← fMon_succ_double hab hsz, Complex.ofReal_sub]
      refine congrArg₂ (· - ·) ?_ ?_
      · by_cases hab1 : 1 ≤ a ∧ 1 ≤ b
        · rw [ite_eq_left hab1]; push_cast; ring
        · rw [ite_eq_right hab1]
          have h0 : a = 0 ∨ b = 0 := by omega
          rcases h0 with rfl | rfl <;> simp
      · by_cases hc2 : 2 ≤ m' + 2 - (a + b)
        · rw [ite_eq_left hc2]; dsimp [c]; push_cast; ring
        · rw [ite_eq_right hc2, Complex.ofReal_zero]
          have hle1 : c = 0 ∨ c = 1 := by dsimp [c]; omega
          have hprod0 : c * (c - 1) = 0 := by
            rcases hle1 with h0 | h1
            · rw [h0]
            · rw [h1]
          rw [hprod0, Nat.cast_zero, zero_mul]

/-! #### General `C_A, C_B : Fin m → Fin (2 * g)` evaluation and `topSymTupleForSubset` -/

theorem iterPairContraction_canMonomial_of_not_injective_left
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (a b : ℕ)
    (CA CB : Fin m → Fin (2 * g)) (hnot : ¬Function.Injective CA) :
    iterPairContraction m (fun r => vecOfCode u (CA r)) (fun r => vecOfCode u (CB r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) = 0 := by
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨r₁, r₂, hr_eq, hr_ne⟩ := hnot
  have hspan (n : Fin m) : canMonTuple L R (k := m) a b n ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
  unfold canMonomial
  rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m _ hspan]
  let S := ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
    (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
      ∏ n : Fin m,
        h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
          (vecOfCode u (CA (σ n))) (vecOfCode u (CB (τ n)))
  change S = 0
  have hneg : S = -S := by
    let sw : Equiv.Perm (Fin m) := Equiv.swap r₁ r₂
    let mulSw : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) := Equiv.mulLeft sw
    conv_lhs => dsimp [S]; rw [← mulSw.sum_comp]
    dsimp [S, mulSw]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hprod_eq :
        (∏ n : Fin m,
          h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
            (vecOfCode u (CA ((sw * σ) n))) (vecOfCode u (CB (τ n)))) =
        (∏ n : Fin m,
          h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
            (vecOfCode u (CA (σ n))) (vecOfCode u (CB (τ n)))) := by
      refine Finset.prod_congr rfl fun n _ => ?_
      have hCA : CA ((sw * σ) n) = CA (σ n) := by
        change CA (Equiv.swap r₁ r₂ (σ n)) = CA (σ n)
        by_cases h1 : σ n = r₁
        · rw [h1, Equiv.swap_apply_left, hr_eq]
        · by_cases h2 : σ n = r₂
          · rw [h2, Equiv.swap_apply_right, hr_eq]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hCA]
    change (Equiv.Perm.sign (sw * σ) : ℤ) • (Equiv.Perm.sign τ : ℤ) •
        (∏ n : Fin m,
          h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
            (vecOfCode u (CA ((sw * σ) n))) (vecOfCode u (CB (τ n)))) = _
    rw [hprod_eq]
    have hsign : (Equiv.Perm.sign (sw * σ) : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
      rw [map_mul, Equiv.Perm.sign_swap hr_ne]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> rfl
    rw [hsign, neg_smul]
  linear_combination (1 / 2 : ℂ) * hneg

theorem iterPairContraction_canMonomial_of_not_injective_right
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (a b : ℕ)
    (CA CB : Fin m → Fin (2 * g)) (hnot : ¬Function.Injective CB) :
    iterPairContraction m (fun r => vecOfCode u (CA r)) (fun r => vecOfCode u (CB r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) = 0 := by
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨r₁, r₂, hr_eq, hr_ne⟩ := hnot
  have hspan (n : Fin m) : canMonTuple L R (k := m) a b n ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
  unfold canMonomial
  rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m _ hspan]
  refine Finset.sum_eq_zero fun σ _ => ?_
  let S := ∑ τ : Equiv.Perm (Fin m),
    (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
      ∏ n : Fin m,
        h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
          (vecOfCode u (CA (σ n))) (vecOfCode u (CB (τ n)))
  change S = 0
  have hneg : S = -S := by
    let sw : Equiv.Perm (Fin m) := Equiv.swap r₁ r₂
    let mulSw : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) := Equiv.mulLeft sw
    conv_lhs => dsimp [S]; rw [← mulSw.sum_comp]
    dsimp [S, mulSw]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hprod_eq :
        (∏ n : Fin m,
          h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
            (vecOfCode u (CA (σ n))) (vecOfCode u (CB ((sw * τ) n)))) =
        (∏ n : Fin m,
          h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
            (vecOfCode u (CA (σ n))) (vecOfCode u (CB (τ n)))) := by
      refine Finset.prod_congr rfl fun n _ => ?_
      have hCB : CB ((sw * τ) n) = CB (τ n) := by
        change CB (Equiv.swap r₁ r₂ (τ n)) = CB (τ n)
        by_cases h1 : τ n = r₁
        · rw [h1, Equiv.swap_apply_left, hr_eq]
        · by_cases h2 : τ n = r₂
          · rw [h2, Equiv.swap_apply_right, hr_eq]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hCB]
    change (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign (sw * τ) : ℤ) •
        (∏ n : Fin m,
          h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
            (vecOfCode u (CA (σ n))) (vecOfCode u (CB ((sw * τ) n)))) = _
    rw [hprod_eq]
    have hsign : (Equiv.Perm.sign (sw * τ) : ℤ) = -(Equiv.Perm.sign τ : ℤ) := by
      rw [map_mul, Equiv.Perm.sign_swap hr_ne]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> rfl
    rw [hsign, neg_smul, smul_neg]
  linear_combination (1 / 2 : ℂ) * hneg

theorem iterPairContraction_canMonomial_of_siteCount_ne
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) (a b : ℕ)
    (SA SB : Finset (Fin (2 * g))) (hSA : SA.card = m) (hSB : SB.card = m)
    (hne : ∃ s : Fin g, codeSiteCount g SA s ≠ codeSiteCount g SB s) :
    iterPairContraction m
      (fun r => vecOfCode u (SA.orderEmbOfFin hSA r))
      (fun r => vecOfCode u (SB.orderEmbOfFin hSB r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hspan (n : Fin m) : canMonTuple L R (k := m) a b n ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
  unfold canMonomial
  rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m _ hspan]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
  have hex : ∃ n : Fin m,
      (SA.orderEmbOfFin hSA (σ n)).1 / 2 ≠ (SB.orderEmbOfFin hSB (τ n)).1 / 2 := by
    by_contra hall
    push Not at hall
    have hcount_eq (X : Finset (Fin (2 * g))) (hX : X.card = m) (π : Equiv.Perm (Fin m)) :
        (Finset.univ.filter fun n : Fin m =>
          (X.orderEmbOfFin hX (π n)).1 / 2 = s₀.1).card = codeSiteCount g X s₀ := by
      let emb : Fin m → Fin (2 * g) := fun n => X.orderEmbOfFin hX (π n)
      have hinj : Function.Injective emb := (X.orderEmbOfFin hX).injective.comp π.injective
      let c₀ : Fin (2 * g) := ⟨2 * s₀.1, by omega⟩
      let c₁ : Fin (2 * g) := ⟨2 * s₀.1 + 1, by omega⟩
      have hne01 : c₀ ≠ c₁ := Fin.ne_of_val_ne (by dsimp [c₀, c₁]; omega)
      have himg :
          (Finset.univ.filter fun n : Fin m => (emb n).1 / 2 = s₀.1).image emb =
            ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X := by
        ext c
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨n, hdiv, hcn⟩ => ?_, fun ⟨hor, hcX⟩ => ?_⟩
        · rw [← hcn]
          refine ⟨?_, Finset.orderEmbOfFin_mem X hX (π n)⟩
          by_cases hm2 : (emb n).1 % 2 = 0
          · left; apply Fin.ext; dsimp [c₀]; omega
          · right; apply Fin.ext; dsimp [c₁]; omega
        · have hmem_r : c ∈ Set.range (X.orderEmbOfFin hX) := by
            rw [Finset.range_orderEmbOfFin]; exact hcX
          obtain ⟨r, hr⟩ := hmem_r
          refine ⟨π.symm r, ?_, by simp [emb, hr]⟩
          simp only [emb, Equiv.apply_symm_apply, hr]
          rcases hor with rfl | rfl <;> (dsimp [c₀, c₁]; omega)
      rw [← Finset.card_image_of_injective _ hinj, himg]
      unfold codeSiteCount
      change (({c₀, c₁} : Finset (Fin (2 * g))) ∩ X).card =
        (if c₀ ∈ X then 1 else 0) + (if c₁ ∈ X then 1 else 0)
      by_cases h0 : c₀ ∈ X <;> by_cases h1 : c₁ ∈ X
      · have hEq' : ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X = {c₀, c₁} :=
          Finset.inter_eq_left.mpr fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact h0
            · rw [Finset.mem_singleton.mp hx1]; exact h1
        rw [hEq', Finset.card_pair hne01, ite_eq_left h0, ite_eq_left h1]
      · have hEq' : ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X = {c₀} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨hor, hxX⟩ => ?_, fun h => ?_⟩
          · rcases hor with rfl | rfl
            · rfl
            · exact False.elim (h1 hxX)
          · subst h; exact ⟨Or.inl rfl, h0⟩
        rw [hEq', Finset.card_singleton, ite_eq_left h0, ite_eq_right h1]
      · have hEq' : ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X = {c₁} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨hor, hxX⟩ => ?_, fun h => ?_⟩
          · rcases hor with rfl | rfl
            · exact False.elim (h0 hxX)
            · rfl
          · subst h; exact ⟨Or.inr rfl, h1⟩
        rw [hEq', Finset.card_singleton, ite_eq_right h0, ite_eq_left h1]
      · have hEq' : ({c₀, c₁} : Finset (Fin (2 * g))) ∩ X = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hxX⟩
          · exact h0 hxX
          · exact h1 hxX
        rw [hEq', Finset.card_empty, ite_eq_right h0, ite_eq_right h1]
    have hfilt_eq :
        (Finset.univ.filter fun n : Fin m =>
          (SA.orderEmbOfFin hSA (σ n)).1 / 2 = s₀.1) =
        (Finset.univ.filter fun n : Fin m =>
          (SB.orderEmbOfFin hSB (τ n)).1 / 2 = s₀.1) := by
      ext n; simp [hall n]
    have := (hcount_eq SA hSA σ).symm.trans (congrArg Finset.card hfilt_eq |>.trans
      (hcount_eq SB hSB τ))
    exact hs₀ this
  obtain ⟨n₀, hn₀⟩ := hex
  have hz :
      (∏ n : Fin m,
        h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
          (vecOfCode u (SA.orderEmbOfFin hSA (σ n)))
          (vecOfCode u (SB.orderEmbOfFin hSB (τ n)))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ n₀)
      (by rw [h11Form_canMonTuple_vecOfCode L R u hu a b n₀, ite_eq_right hn₀])
  rw [hz, smul_zero, smul_zero]

def permToOrderEmb {α : Type*} [LinearOrder α] {m : ℕ}
    (C : Fin m → α) (hC : Function.Injective C) :
    Equiv.Perm (Fin m) :=
  let S : Finset α := Finset.univ.image C
  have hS : S.card = m := by
    rw [Finset.card_image_of_injective _ hC, Finset.card_univ, Fintype.card_fin]
  let eC : Fin m ≃ S := Equiv.ofBijective
    (fun r => ⟨C r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩)
    ⟨fun r₁ r₂ h => hC (congrArg Subtype.val h), fun y => by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp y.2
      exact ⟨r, Subtype.ext hr⟩⟩
  let eOrd : Fin m ≃ S := (S.orderIsoOfFin hS).toEquiv
  eC.trans eOrd.symm

theorem orderEmbOfFin_comp_permToOrderEmb {α : Type*} [LinearOrder α] {m : ℕ}
    (C : Fin m → α) (hC : Function.Injective C) (r : Fin m) :
    (Finset.univ.image C).orderEmbOfFin
      (by rw [Finset.card_image_of_injective _ hC, Finset.card_univ, Fintype.card_fin])
      (permToOrderEmb C hC r) = C r := by
  let S : Finset α := Finset.univ.image C
  have hS : S.card = m := by
    rw [Finset.card_image_of_injective _ hC, Finset.card_univ, Fintype.card_fin]
  change (S.orderIsoOfFin hS ((S.orderIsoOfFin hS).symm ⟨C r, _⟩)).1 = C r
  simp

theorem iterPairContraction_canMonomial_perm_code
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (a b : ℕ)
    (eA eB : Fin m → Fin (2 * g)) (πA πB : Equiv.Perm (Fin m)) :
    iterPairContraction m
      (fun r => vecOfCode u (eA (πA r))) (fun r => vecOfCode u (eB (πB r)))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) =
    ((Equiv.Perm.sign πA : ℤ) : ℂ) * ((Equiv.Perm.sign πB : ℤ) : ℂ) *
      iterPairContraction m
        (fun r => vecOfCode u (eA r)) (fun r => vecOfCode u (eB r))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) := by
  have hspan (n : Fin m) : canMonTuple L R (k := m) a b n ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
  unfold canMonomial
  rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m _ hspan,
    iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m _ hspan,
    Finset.mul_sum]
  let mulA : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) := Equiv.mulLeft πA.symm
  let mulB : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) := Equiv.mulLeft πB.symm
  rw [← mulA.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mulB.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp [mulA, mulB]
  have hsA : Equiv.Perm.sign πA.symm = Equiv.Perm.sign πA := Equiv.Perm.sign_inv πA
  have hsB : Equiv.Perm.sign πB.symm = Equiv.Perm.sign πB := Equiv.Perm.sign_inv πB
  simp only [Equiv.apply_symm_apply, zsmul_eq_mul, map_mul, hsA, hsB,
    Units.val_mul, Int.cast_mul]
  ring

/-- Strictly increasing code map `Fin (2 * g - k) → Fin (2 * g)` for `topSymTupleForSubset`. -/
def topSymCode {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) (idx : Fin (2 * g - k)) :
    Fin (2 * g) :=
  if h : idx.1 < k then
    ⟨2 * idx.1 + (if (⟨idx.1, h⟩ : Fin k) ∈ S then 0 else 1), by split_ifs <;> omega⟩
  else
    ⟨k + idx.1, by omega⟩

theorem topSymCode_strictMono {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) :
    StrictMono (topSymCode hkg S) := by
  intro i₁ i₂ hlt
  have hv : i₁.1 < i₂.1 := hlt
  unfold topSymCode
  by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k
  · simp only [h1, h2, ↓reduceDIte, Fin.lt_def]
    split_ifs <;> omega
  · simp only [h1, h2, ↓reduceDIte, Fin.lt_def]
    split_ifs <;> omega
  · exfalso; omega
  · simp only [h1, h2, ↓reduceDIte, Fin.lt_def]; omega

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem vecOfCode_topSymCode {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (S : Finset (Fin k)) (idx : Fin (2 * g - k)) :
    vecOfCode u (topSymCode hkg S idx) = topSymTupleForSubset hkg u S idx := by
  unfold vecOfCode topSymCode topSymTupleForSubset
  by_cases h : idx.1 < k
  · simp only [h, ↓reduceDIte]
    by_cases hS : (⟨idx.1, h⟩ : Fin k) ∈ S
    · simp only [hS, ↓reduceIte, add_zero]
      have hm : (⟨(2 * idx.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := by
        apply Fin.ext; dsimp; omega
      have hd : (⟨(2 * idx.1) / 2, by omega⟩ : Fin g) = ⟨idx.1, Nat.lt_of_lt_of_le h hkg⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hm, hd]
    · simp only [hS, ↓reduceIte]
      have hm : (⟨(2 * idx.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := by
        apply Fin.ext; dsimp; omega
      have hd : (⟨(2 * idx.1 + 1) / 2, by omega⟩ : Fin g) = ⟨idx.1, Nat.lt_of_lt_of_le h hkg⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hm, hd]
  · simp only [h, ↓reduceDIte]
    have hmod_eq : (k + idx.1) % 2 = (idx.1 - k) % 2 := by omega
    have hdiv_eq : (k + idx.1) / 2 = k + (idx.1 - k) / 2 := by omega
    by_cases hm : (idx.1 - k) % 2 = 0
    · rw [ite_eq_left hm]
      have hp : (⟨(k + idx.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := by
        apply Fin.ext; dsimp; omega
      have hs : (⟨(k + idx.1) / 2, by omega⟩ : Fin g) = ⟨k + (idx.1 - k) / 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hp, hs]
    · rw [ite_eq_right hm]
      have hp : (⟨(k + idx.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := by
        apply Fin.ext; dsimp; omega
      have hs : (⟨(k + idx.1) / 2, by omega⟩ : Fin g) = ⟨k + (idx.1 - k) / 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hp, hs]

def topSymFinset {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) : Finset (Fin (2 * g)) :=
  Finset.univ.image (topSymCode hkg S)

theorem topSymFinset_card {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) :
    (topSymFinset hkg S).card = 2 * g - k := by
  unfold topSymFinset
  rw [Finset.card_image_of_injective _ (topSymCode_strictMono hkg S).injective,
    Finset.card_univ, Fintype.card_fin]

theorem topSymFinset_orderEmbOfFin {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k)) :
    (fun r => (topSymFinset hkg S).orderEmbOfFin (topSymFinset_card hkg S) r) =
      topSymCode hkg S :=
  (Finset.orderEmbOfFin_unique (topSymFinset_card hkg S)
    (fun r => Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    (topSymCode_strictMono hkg S)).symm

private theorem mem_topSymFinset_iff {g k : ℕ} (hkg : k ≤ g) (S : Finset (Fin k))
    (c : Fin (2 * g)) :
    c ∈ topSymFinset hkg S ↔
      (if h : c.1 / 2 < k then
        c.1 % 2 = (if (⟨c.1 / 2, h⟩ : Fin k) ∈ S then 0 else 1)
       else True) := by
  unfold topSymFinset
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨idx, hEq⟩ => ?_, fun hcond => ?_⟩
  · rw [← hEq]
    unfold topSymCode
    by_cases h : idx.1 < k
    · simp only [h, ↓reduceDIte]
      by_cases hS : (⟨idx.1, h⟩ : Fin k) ∈ S
      · simp [hS, h]
      · have hd : (2 * idx.1 + 1) / 2 = idx.1 := by omega
        have hm : (2 * idx.1 + 1) % 2 = 1 := by omega
        simp [hS, hd, hm, h]
    · simp only [h, ↓reduceDIte]
      have hd : ¬((k + idx.1) / 2 < k) := by omega
      simp [hd]
  · by_cases h : c.1 / 2 < k
    · rw [dite_eq_left h] at hcond
      refine ⟨⟨c.1 / 2, by omega⟩, ?_⟩
      unfold topSymCode
      rw [dite_eq_left h]
      apply Fin.ext; dsimp
      rw [← hcond]; omega
    · refine ⟨⟨c.1 - k, by omega⟩, ?_⟩
      unfold topSymCode
      have hnot : ¬(c.1 - k < k) := by omega
      rw [dite_eq_right hnot]
      apply Fin.ext; dsimp; omega

private theorem topSymFinset_counts {g k : ℕ} (hkg : k ≤ g) (S T : Finset (Fin k)) :
    (∀ s : Fin g, codeSiteCount g (topSymFinset hkg S) s =
      codeSiteCount g (topSymFinset hkg T) s) ∧
    (doubleSiteFinset g (topSymFinset hkg S)).card = g - k ∧
    (n00SiteFinset g (topSymFinset hkg S) (topSymFinset hkg T)).card = (S ∩ T).card ∧
    (n11SiteFinset g (topSymFinset hkg S) (topSymFinset hkg T)).card = k - (S ∪ T).card := by
  have hmem0 (X : Finset (Fin k)) (s : Fin g) :
      (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ topSymFinset hkg X ↔
        (if h : s.1 < k then (⟨s.1, h⟩ : Fin k) ∈ X else True) := by
    rw [mem_topSymFinset_iff]
    have hd : (2 * s.1) / 2 = s.1 := by omega
    have hm : (2 * s.1) % 2 = 0 := by omega
    simp only [hd, hm]
    by_cases h : s.1 < k
    · rw [dite_eq_left h, dite_eq_left h]
      by_cases hX : (⟨s.1, h⟩ : Fin k) ∈ X <;> simp [hX]
    · simp [h]
  have hmem1 (X : Finset (Fin k)) (s : Fin g) :
      (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ topSymFinset hkg X ↔
        (if h : s.1 < k then (⟨s.1, h⟩ : Fin k) ∉ X else True) := by
    rw [mem_topSymFinset_iff]
    have hd : (2 * s.1 + 1) / 2 = s.1 := by omega
    have hm : (2 * s.1 + 1) % 2 = 1 := by omega
    simp only [hd, hm]
    by_cases h : s.1 < k
    · rw [dite_eq_left h, dite_eq_left h]
      by_cases hX : (⟨s.1, h⟩ : Fin k) ∈ X <;> simp [hX]
    · simp [h]
  refine ⟨fun s => ?_, ?_, ?_, ?_⟩
  · unfold codeSiteCount
    by_cases h : s.1 < k
    · by_cases hS : (⟨s.1, h⟩ : Fin k) ∈ S <;> by_cases hT : (⟨s.1, h⟩ : Fin k) ∈ T <;>
        simp [hmem0, hmem1, h, hS, hT]
    · simp [hmem0, hmem1, h]
  · let embD : Fin (g - k) → Fin g := fun j => ⟨k + j.1, by omega⟩
    have hinjD : Function.Injective embD := fun j₁ j₂ h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    have himgD : doubleSiteFinset g (topSymFinset hkg S) = Finset.univ.image embD := by
      ext s
      simp only [doubleSiteFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, embD, hmem0, hmem1]
      by_cases h : s.1 < k
      · simp only [h, ↓reduceDIte, and_not_self, false_iff]
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj; dsimp only at hv; omega
      · simp only [h, ↓reduceDIte, and_self, true_iff]
        exact ⟨⟨s.1 - k, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [himgD, Finset.card_image_of_injective _ hinjD, Finset.card_univ, Fintype.card_fin]
  · let embK : Fin k → Fin g := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 hkg⟩
    have hinjK : Function.Injective embK := fun r₁ r₂ h =>
      Fin.ext (congrArg (Fin.val : Fin g → ℕ) h)
    have himg00 : n00SiteFinset g (topSymFinset hkg S) (topSymFinset hkg T) =
        (S ∩ T).image embK := by
      ext s
      simp only [n00SiteFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_inter, embK, hmem0, hmem1]
      by_cases h : s.1 < k
      · simp only [h, ↓reduceDIte]
        refine ⟨fun ⟨hS, _, hT⟩ => ⟨⟨s.1, h⟩, ⟨hS, hT⟩, Fin.ext rfl⟩,
          fun ⟨r, ⟨hS, hT⟩, hrs⟩ => ?_⟩
        have hr_eq : (⟨s.1, h⟩ : Fin k) = r := Fin.ext (congrArg Fin.val hrs).symm
        rw [hr_eq]; exact ⟨hS, not_not.mpr hS, hT⟩
      · simp only [h, ↓reduceDIte, not_true_eq_false, false_and, and_false, false_iff]
        rintro ⟨r, _, hrs⟩
        have hv := congrArg Fin.val hrs; dsimp only at hv; omega
    rw [himg00, Finset.card_image_of_injective _ hinjK]
  · let embK : Fin k → Fin g := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 hkg⟩
    have hinjK : Function.Injective embK := fun r₁ r₂ h =>
      Fin.ext (congrArg (Fin.val : Fin g → ℕ) h)
    have himg11 : n11SiteFinset g (topSymFinset hkg S) (topSymFinset hkg T) =
        (Finset.univ \ (S ∪ T)).image embK := by
      ext s
      simp only [n11SiteFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, embK, hmem0, hmem1]
      by_cases h : s.1 < k
      · simp only [h, ↓reduceDIte]
        refine ⟨fun ⟨hnS, _, hnT⟩ => ⟨⟨s.1, h⟩, ?_, Fin.ext rfl⟩,
          fun ⟨r, hnot, hrs⟩ => ?_⟩
        · simp [hnS, hnT]
        · have hr_eq : (⟨s.1, h⟩ : Fin k) = r := Fin.ext (congrArg Fin.val hrs).symm
          rw [hr_eq]
          simp only [not_or] at hnot
          exact ⟨hnot.1, hnot.1, hnot.2⟩
      · simp only [h, ↓reduceDIte, not_true_eq_false, false_and, and_false, false_iff]
        rintro ⟨r, _, hrs⟩
        have hv := congrArg Fin.val hrs; dsimp only at hv; omega
    rw [himg11, Finset.card_image_of_injective _ hinjK,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

theorem iterPairContraction_topSym_canMonomial
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {a b : ℕ} (hab : a + b ≤ 2 * g - k) (S T : Finset (Fin k)) :
    iterPairContraction (2 * g - k)
      (topSymTupleForSubset hkg u S) (topSymTupleForSubset hkg u T)
      ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm
        (canMonomial L R (2 * g - k) a b)) =
    (fMon (2 * g - k) a b (g - k) (S ∩ T).card (k - (S ∪ T).card) : ℂ) := by
  have hS : topSymTupleForSubset hkg u S =
      fun r => vecOfCode u ((topSymFinset hkg S).orderEmbOfFin (topSymFinset_card hkg S) r) := by
    funext r
    rw [congrFun (topSymFinset_orderEmbOfFin hkg S) r, vecOfCode_topSymCode]
  have hT : topSymTupleForSubset hkg u T =
      fun r => vecOfCode u ((topSymFinset hkg T).orderEmbOfFin (topSymFinset_card hkg T) r) := by
    funext r
    rw [congrFun (topSymFinset_orderEmbOfFin hkg T) r, vecOfCode_topSymCode]
  obtain ⟨hsite, hd, hn00, hn11⟩ := topSymFinset_counts hkg S T
  rw [hS, hT, iterPairContraction_canMonomial_aligned L R hB u hu (g - k) (2 * g - k) a b hab
    (topSymFinset hkg S) (topSymFinset hkg T)
    (topSymFinset_card hkg S) (topSymFinset_card hkg T) hsite hd, hn00, hn11]

theorem hermiteTopSymBlock_canMonomial
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {a b : ℕ} (hab : a + b ≤ 2 * g - k) (i j : Fin (k + 1)) :
    hermiteTopSymBlock L hkg u (canMonomial L R (2 * g - k) a b) i j =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
        fMon (2 * g - k) a b (g - k) (S ∩ T).card (k - (S ∪ T).card) := by
  unfold hermiteTopSymBlock
  simp_rw [iterPairContraction_topSym_canMonomial L R hkg hB u hu hab,
    ← Complex.ofReal_sum, Complex.ofReal_re]

theorem hermiteTopSymBlock_symm_on_canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))}
    (hα : α ∈ CanonicalCycleSpace L R 2 (2 * g - k)) (i j : Fin (k + 1)) :
    hermiteTopSymBlock L hkg u α i j = hermiteTopSymBlock L hkg u α j i := by
  obtain ⟨μ, rfl⟩ := canonicalCycle_eq_sum_canMonomial L R hB (2 * g - k) hα
  rw [hermiteTopSymBlock_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hab : p.1.1 + p.2.1 ≤ 2 * g - k := (Finset.mem_filter.mp hp).2
  rw [hermiteTopSymBlock_real_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    hermiteTopSymBlock_canMonomial L R hkg hB u hu hab i j,
    hermiteTopSymBlock_canMonomial L R hkg hB u hu hab j i]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.inter_comm S T, Finset.union_comm S T]

private theorem eq_zero_of_subset_pair_sums_zero {k : ℕ} (f : ℕ → ℕ → ℝ)
    (hsum : ∀ i j : Fin (k + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
       ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
         f (S ∩ T).card (k - (S ∪ T).card)) = 0) :
    ∀ a b : ℕ, a + b ≤ k → f a b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
      intro b hab
      have h0 := hsum ⟨a, by omega⟩ ⟨k - b, by omega⟩
      dsimp only at h0
      let PSet : Finset (Finset (Fin k) × Finset (Fin k)) :=
        (Finset.univ.filter (fun S : Finset (Fin k) => S.card = a)) ×ˢ
          (Finset.univ.filter (fun T : Finset (Fin k) => T.card = k - b))
      rw [← Finset.sum_product'] at h0
      change (∑ q ∈ PSet, f (q.1 ∩ q.2).card (k - (q.1 ∪ q.2).card)) = 0 at h0
      rw [← Finset.sum_filter_add_sum_filter_not PSet
        (fun q => (q.1 ∩ q.2).card = a)] at h0
      have hlt_zero :
          (∑ q ∈ PSet.filter (fun q => ¬((q.1 ∩ q.2).card = a)),
            f (q.1 ∩ q.2).card (k - (q.1 ∪ q.2).card)) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        obtain ⟨hqP, hne_a⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqP
        have hSc : q.1.card = a := (Finset.mem_filter.mp hq1).2
        have hTc : q.2.card = k - b := (Finset.mem_filter.mp hq2).2
        have hs_le : (q.1 ∩ q.2).card ≤ a := hSc ▸ Finset.card_le_card Finset.inter_subset_left
        have hs_lt : (q.1 ∩ q.2).card < a := Nat.lt_of_le_of_ne hs_le hne_a
        have hu_card := Finset.card_union_add_card_inter q.1 q.2
        have hu_le : (q.1 ∪ q.2).card ≤ k := by
          simpa using (q.1 ∪ q.2).card_le_univ
        have hsum_st : (q.1 ∩ q.2).card + (k - (q.1 ∪ q.2).card) ≤ k := by omega
        exact ih (q.1 ∩ q.2).card hs_lt (k - (q.1 ∪ q.2).card) hsum_st
      rw [hlt_zero, add_zero] at h0
      have heq_const :
          (∑ q ∈ PSet.filter (fun q => (q.1 ∩ q.2).card = a),
            f (q.1 ∩ q.2).card (k - (q.1 ∪ q.2).card)) =
          ((PSet.filter (fun q => (q.1 ∩ q.2).card = a)).card : ℝ) * f a b := by
        have hcongr :
            ∀ q ∈ PSet.filter (fun q => (q.1 ∩ q.2).card = a),
              f (q.1 ∩ q.2).card (k - (q.1 ∪ q.2).card) = f a b := by
          intro q hq
          obtain ⟨hqP, hsa⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqP
          have hSc : q.1.card = a := (Finset.mem_filter.mp hq1).2
          have hTc : q.2.card = k - b := (Finset.mem_filter.mp hq2).2
          have hu_card := Finset.card_union_add_card_inter q.1 q.2
          have htb : k - (q.1 ∪ q.2).card = b := by omega
          rw [hsa, htb]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [heq_const] at h0
      let prefEmb (n : ℕ) (hn : n ≤ k) (j : Fin n) : Fin k := ⟨j.1, by omega⟩
      let prefSet (n : ℕ) (hn : n ≤ k) : Finset (Fin k) :=
        (Finset.univ : Finset (Fin n)).image (prefEmb n hn)
      have hpref_card (n : ℕ) (hn : n ≤ k) : (prefSet n hn).card = n := by
        have hinj_p : Function.Injective (prefEmb n hn) :=
          fun j₁ j₂ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
        change ((Finset.univ : Finset (Fin n)).image (prefEmb n hn)).card = n
        rw [Finset.card_image_of_injective Finset.univ hinj_p, Finset.card_univ, Fintype.card_fin]
      let S₀ := prefSet a (by omega)
      let T₀ := prefSet (k - b) (by omega)
      have hsubST : S₀ ⊆ T₀ := by
        intro r hr
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
      have hmem0 : (S₀, T₀) ∈ PSet.filter (fun q => (q.1 ∩ q.2).card = a) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hpref_card a (by omega)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, hpref_card (k - b) (by omega)⟩
        · rw [Finset.inter_eq_left.mpr hsubST, hpref_card a (by omega)]
      have hcard_pos : 0 < ((PSet.filter (fun q => (q.1 ∩ q.2).card = a)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(S₀, T₀), hmem0⟩)
      exact (mul_eq_zero.mp h0).resolve_left hcard_pos.ne'

/-- **Injectivity of `hermiteTopSymBlock` on `CanonicalCycleSpace L R 2 (2 * g - k)`**:
For every `1 ≤ k ≤ g` (in fact all `k ≤ g`), `hermiteTopSymBlock L hkg u α = 0 ↔ α = 0` on
`CanonicalCycleSpace L R 2 (2 * g - k)`. -/
theorem hermiteTopSymBlock_eq_zero_iff_on_canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))}
    (hα : α ∈ CanonicalCycleSpace L R 2 (2 * g - k)) :
    hermiteTopSymBlock L hkg u α = 0 ↔ α = 0 := by
  refine ⟨fun hzero => ?_, fun h0 => by rw [h0, hermiteTopSymBlock_zero]⟩
  obtain ⟨μ, rfl⟩ := canonicalCycle_eq_sum_canMonomial L R hB (2 * g - k) hα
  let Fα (d n00 n11 : ℕ) : ℝ :=
    ∑ p ∈ canMonIndexSet (2 * g - k), μ p * fMon (2 * g - k) p.1.1 p.2.1 d n00 n11
  have hF_base : ∀ a b : ℕ, a + b ≤ k → Fα (g - k) a b = 0 := by
    refine eq_zero_of_subset_pair_sums_zero (Fα (g - k)) fun i j => ?_
    have hentry : hermiteTopSymBlock L hkg u
        (∑ p ∈ canMonIndexSet (2 * g - k),
          (μ p : ℂ) • canMonomial L R (2 * g - k) p.1.1 p.2.1) i j = 0 := by
      rw [hzero]; rfl
    rw [hermiteTopSymBlock_sum, Matrix.sum_apply] at hentry
    have hentry' :
        (∑ p ∈ canMonIndexSet (2 * g - k),
          μ p * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
                 ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
                   fMon (2 * g - k) p.1.1 p.2.1 (g - k) (S ∩ T).card (k - (S ∪ T).card))) = 0 := by
      rw [← hentry]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hab : p.1.1 + p.2.1 ≤ 2 * g - k := (Finset.mem_filter.mp hp).2
      rw [hermiteTopSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
        hermiteTopSymBlock_canMonomial L R hkg hB u hu hab i j]
    rw [← hentry']
    dsimp only [Fα]
    conv_lhs =>
      arg 2; ext S
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
  have hF_all :
      ∀ (t : ℕ) (n00 n11 : ℕ), 2 * (g - k + t) + n00 + n11 ≤ 2 * g - k →
        Fα (g - k + t) n00 n11 = 0 := by
    intro t
    induction t with
    | zero =>
        intro n00 n11 hsz
        rw [Nat.add_zero]
        exact hF_base n00 n11 (by omega)
    | succ t ih =>
        intro n00 n11 hsz
        have hstep : Fα (g - k + t + 1) n00 n11 =
            Fα (g - k + t) (n00 + 1) (n11 + 1) - Fα (g - k + t) n00 n11 := by
          dsimp [Fα]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← mul_sub, ← fMon_pascal_diff (by omega : 2 * (g - k + t + 1) + n00 + n11 ≤ 2 * g - k)]
        rw [show g - k + (t + 1) = g - k + t + 1 by omega, hstep,
          ih (n00 + 1) (n11 + 1) (by omega), ih n00 n11 (by omega), sub_self]
  refine cohom_eq_of_iterPairContraction_basis_eq L u
    (canonicalCycleSpace_subset_biWedgeSpan L R hB 2 (2 * g - k) hα)
    (biWedgeSpan (powerLattice L 2) (2 * g - k)).zero_mem fun A B => ?_
  rw [map_zero, iterPairContraction_zero]
  let CA : Fin (2 * g - k) → Fin (2 * g) := fun r => sitePairEquiv g (A r)
  let CB : Fin (2 * g - k) → Fin (2 * g) := fun r => sitePairEquiv g (B r)
  have hvecA : (fun r => powerBasisVec u (A r)) = fun r => vecOfCode u (CA r) :=
    funext fun r => (vecOfCode_sitePairEquiv u (A r)).symm
  have hvecB : (fun r => powerBasisVec u (B r)) = fun r => vecOfCode u (CB r) :=
    funext fun r => (vecOfCode_sitePairEquiv u (B r)).symm
  rw [hvecA, hvecB, map_sum, iterPairContraction_sum]
  simp_rw [LinearEquiv.map_smul, iterPairContraction_csmul]
  by_cases hinjA : Function.Injective CA
  · by_cases hinjB : Function.Injective CB
    · let SA := Finset.univ.image CA
      let SB := Finset.univ.image CB
      have hSA : SA.card = 2 * g - k := by
        rw [Finset.card_image_of_injective _ hinjA, Finset.card_univ, Fintype.card_fin]
      have hSB : SB.card = 2 * g - k := by
        rw [Finset.card_image_of_injective _ hinjB, Finset.card_univ, Fintype.card_fin]
      let πA := permToOrderEmb CA hinjA
      let πB := permToOrderEmb CB hinjB
      have hCA_eq : CA = fun r => SA.orderEmbOfFin hSA (πA r) :=
        funext fun r => (orderEmbOfFin_comp_permToOrderEmb CA hinjA r).symm
      have hCB_eq : CB = fun r => SB.orderEmbOfFin hSB (πB r) :=
        funext fun r => (orderEmbOfFin_comp_permToOrderEmb CB hinjB r).symm
      rw [hCA_eq, hCB_eq]
      by_cases hsite : ∀ s : Fin g, codeSiteCount g SA s = codeSiteCount g SB s
      · have hterm (p : Fin (2 * g - k + 1) × Fin (2 * g - k + 1))
            (hp : p ∈ canMonIndexSet (2 * g - k)) :
            (μ p : ℂ) * iterPairContraction (2 * g - k)
              (fun r => vecOfCode u (SA.orderEmbOfFin hSA (πA r)))
              (fun r => vecOfCode u (SB.orderEmbOfFin hSB (πB r)))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm
                (canMonomial L R (2 * g - k) p.1.1 p.2.1)) =
            (((Equiv.Perm.sign πA : ℤ) : ℂ) * ((Equiv.Perm.sign πB : ℤ) : ℂ)) *
              ((μ p * fMon (2 * g - k) p.1.1 p.2.1 (doubleSiteFinset g SA).card
                (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℝ) : ℂ) := by
          have hab : p.1.1 + p.2.1 ≤ 2 * g - k := (Finset.mem_filter.mp hp).2
          rw [iterPairContraction_canMonomial_perm_code L R hB u p.1.1 p.2.1,
            iterPairContraction_canMonomial_aligned L R hB u hu (doubleSiteFinset g SA).card
              (2 * g - k) p.1.1 p.2.1 hab SA SB hSA hSB hsite rfl]
          push_cast; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
        have hd_ge : g - k ≤ (doubleSiteFinset g SA).card := by
          have hsum_c := sum_codeSiteCount_eq_card SA
          rw [hSA] at hsum_c
          have hle_s (s : Fin g) :
              codeSiteCount g SA s ≤ 1 + (if s ∈ doubleSiteFinset g SA then 1 else 0) := by
            unfold codeSiteCount doubleSiteFinset
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h0 : (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∈ SA <;>
              by_cases h1 : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ SA <;>
              simp [h0, h1]
          have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin g)))
            fun s _ => hle_s s
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.univ_inter] at hsum_le
          omega
        obtain ⟨t, ht⟩ : ∃ t : ℕ, (doubleSiteFinset g SA).card = g - k + t :=
          ⟨(doubleSiteFinset g SA).card - (g - k), by omega⟩
        have hsz_t : 2 * (g - k + t) + (n00SiteFinset g SA SB).card +
            (n11SiteFinset g SA SB).card ≤ 2 * g - k := by
          have h := two_mul_double_add_n00_add_n11_le_card SA SB
          rw [ht, hSA] at h; exact h
        change _ * (Fα (doubleSiteFinset g SA).card
          (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ) = 0
        rw [ht, hF_all t _ _ hsz_t, Complex.ofReal_zero, mul_zero]
      · push Not at hsite
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [iterPairContraction_canMonomial_perm_code L R hB u p.1.1 p.2.1,
          iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu p.1.1 p.2.1
            SA SB hSA hSB hsite, mul_zero, mul_zero]
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [iterPairContraction_canMonomial_of_not_injective_right L R hB u p.1.1 p.2.1
        CA CB hinjB, mul_zero]
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [iterPairContraction_canMonomial_of_not_injective_left L R hB u p.1.1 p.2.1
      CA CB hinjA, mul_zero]

theorem hermiteTopSymBlock_injective_on_canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α β : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))}
    (hα : α ∈ CanonicalCycleSpace L R 2 (2 * g - k))
    (hβ : β ∈ CanonicalCycleSpace L R 2 (2 * g - k))
    (heq : hermiteTopSymBlock L hkg u α = hermiteTopSymBlock L hkg u β) :
    α = β := by
  have hsub0 : hermiteTopSymBlock L hkg u (α - β) = 0 := by
    rw [hermiteTopSymBlock_sub, heq, sub_self]
  have hmem : α - β ∈ CanonicalCycleSpace L R 2 (2 * g - k) :=
    canonicalCycleSpace_sub L R 2 (2 * g - k) hα hβ
  exact sub_eq_zero.mp
    ((hermiteTopSymBlock_eq_zero_iff_on_canonical L R hkg hB u hu hmem).mp hsub0)

end BasisPairingAndInjectivity

end TruthMines.Results.AbelianCyclePositivityCones
