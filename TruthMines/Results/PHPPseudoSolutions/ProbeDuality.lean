module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Equal-Fiber Surjective Pushforwards and Finite-Field Linear-Probe Duality

Proves two reusable algebraic counting pillars over arbitrary finite fields `Fq`:
1. **Equal-Fiber & Subgroup-Invariant Surjective Pushforward (`card_filter_comp_surjective_mul`,
   `card_filter_closed_under_surjective_subgroup`)**: Double-counting `(x, k) ∈ F × K` shows without
   coset quotienting that whenever a finite set `F` is invariant under translation by an additive
   subgroup `K` and `π` maps `F` into `W` and `K` surjectively onto `W`, the pushforward of the
   uniform distribution on `F` under `π` is strictly uniform on `W`.
2. **Zero-Sum Hyperplane Probe Duality and Probabilistic-Method Matrix Existence
   (`exists_probe_matrix_zeroSum_ker_bound`)**: For any finite family `S : Idx → Finset α` of
   subsets of size `m + 1`, there exists a deterministic probe matrix `A : Fin t → α → Fq` such that
   `(∑ idx, |ker Φ_{A, S idx}|) * |Fq|^t ≤ |Idx| * (|Fq|^m + |Fq|^t)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PHPPseudoSolutions

open scoped BigOperators Classical

/-- Every fiber of an additive homomorphism `f : G →+ H` over its image has cardinality `|ker f|`. -/
theorem card_fiber_eq_card_ker {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] (f : G →+ H) {y : H} (hy : ∃ x : G, f x = y) :
    (Finset.univ.filter (fun x : G => f x = y)).card =
      (Finset.univ.filter (fun x : G => f x = 0)).card := by
  rcases hy with ⟨x₀, rfl⟩
  refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
  · intro x hx
    have hfx : f x = f x₀ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_sub, hfx, sub_self]
  · intro x₁ _ x₂ _ h
    exact sub_left_injective h
  · intro z hz
    have hfz : f z = 0 := (Finset.mem_filter.mp hz).2
    refine ⟨z + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right z x₀⟩
    rw [map_add, hfz, zero_add]

/-- Every fiber of a surjective additive homomorphism `f : G →+ H` satisfies `|f⁻¹(y)| * |H| = |G|`. -/
theorem card_fiber_mul_eq_card {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    (Finset.univ.filter (fun x : G => f x = y)).card * Fintype.card H = Fintype.card G := by
  have hpart : (Finset.univ : Finset G).card =
      ∑ y' ∈ (Finset.univ : Finset H), (Finset.univ.filter (fun x : G => f x = y')).card :=
    Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset H)) (f := f)
      (fun _ _ => Finset.mem_univ _)
  have heq : ∀ y' : H,
      (Finset.univ.filter (fun x : G => f x = y')).card =
        (Finset.univ.filter (fun x : G => f x = 0)).card :=
    fun y' => card_fiber_eq_card_ker f (hf y')
  rw [← Finset.card_univ (α := G), hpart]
  simp_rw [heq]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Pushforward counting identity for any surjective additive homomorphism `f : G →+ H`:
`|{x : G | P (f x)}| * |H| = |{y : H | P y}| * |G|`. -/
theorem card_filter_comp_surjective_mul {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f)
    (P : H → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : G => P (f x))).card * Fintype.card H =
      (Finset.univ.filter P).card * Fintype.card G := by
  let sG := Finset.univ.filter (fun x : G => P (f x))
  let tH := Finset.univ.filter P
  have hfib : sG.card = ∑ y ∈ tH, (sG.filter (fun x : G => f x = y)).card :=
    Finset.card_eq_sum_card_fiberwise (s := sG) (t := tH) (f := f) (fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  have hsimp : ∀ y ∈ tH,
      (sG.filter (fun x : G => f x = y)) = Finset.univ.filter (fun x : G => f x = y) := by
    intro y hy
    have hPy : P y := (Finset.mem_filter.mp hy).2
    ext x
    simp only [sG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hPy, h⟩⟩
  change sG.card * Fintype.card H = tH.card * Fintype.card G
  rw [hfib, Finset.sum_congr rfl (fun y hy => by rw [hsimp y hy]), Finset.sum_mul]
  have hterm : ∀ y ∈ tH,
      (Finset.univ.filter (fun x : G => f x = y)).card * Fintype.card H = Fintype.card G :=
    fun y _ => card_fiber_mul_eq_card f hf y
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Subgroup-invariant pushforward identity via `(x, k) ∈ F × K` double-counting:
if `F : Finset α` is closed under `+ k` for all `k ∈ K`, `π : α →+ H` sends `F` into `W` and
maps `K` surjectively onto `W`, then `|{x ∈ F | P (π x)}| * |W| = |{w : W | P w.1}| * |F|`. -/
theorem card_filter_closed_under_surjective_subgroup {α H : Type}
    [AddCommGroup α] [AddCommGroup H] [Fintype H]
    (F : Finset α) (K : AddSubgroup α) [Fintype K]
    (W : AddSubgroup H) [Fintype W]
    (hclosed : ∀ x ∈ F, ∀ k : K, x + k.1 ∈ F)
    (π : α →+ H)
    (hFW : ∀ x ∈ F, π x ∈ W)
    (hKW : ∀ k : K, π k.1 ∈ W)
    (hsurj : Function.Surjective (fun k : K => (⟨π k.1, hKW k⟩ : W)))
    (P : H → Prop) [DecidablePred P] :
    (F.filter (fun x => P (π x))).card * Fintype.card W =
      (Finset.univ.filter (fun w : W => P w.1)).card * F.card := by
  let πK : K →+ W :=
    { toFun := fun k => ⟨π k.1, hKW k⟩
      map_zero' := Subtype.ext π.map_zero
      map_add' := fun a b => Subtype.ext (π.map_add a.1 b.1) }
  have hcol : ∀ k : K,
      (F.filter (fun x => P (π (x + k.1)))).card = (F.filter (fun x => P (π x))).card := by
    intro k
    refine Finset.card_bij (fun x _ => x + k.1) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxF, hPx⟩
      exact Finset.mem_filter.mpr ⟨hclosed x hxF k, hPx⟩
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyF, hPy⟩
      refine ⟨y + (-k : K).1, Finset.mem_filter.mpr ⟨hclosed y hyF (-k), ?_⟩, ?_⟩
      · change P (π (y + (-k.1) + k.1))
        rw [neg_add_cancel_right]
        exact hPy
      · change y + (-k.1) + k.1 = y
        exact neg_add_cancel_right y k.1
  have hrow : ∀ x ∈ F,
      (Finset.univ.filter (fun k : K => P (π (x + k.1)))).card * Fintype.card W =
        (Finset.univ.filter (fun w : W => P w.1)).card * Fintype.card K := by
    intro x hxF
    let w₀ : W := ⟨π x, hFW x hxF⟩
    let Q : W → Prop := fun w => P (w₀.1 + w.1)
    have h1 : (Finset.univ.filter (fun k : K => P (π (x + k.1)))) =
        Finset.univ.filter (fun k : K => Q (πK k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, πK, w₀, map_add,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [h1, card_filter_comp_surjective_mul πK hsurj Q]
    congr 1
    refine Finset.card_bij (fun w _ => w₀ + w) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ h
      exact add_left_cancel h
    · intro u hu
      refine ⟨u - w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel w₀ u⟩
      show P (w₀.1 + (u - w₀).1)
      have hadd : w₀ + (u - w₀) = u := add_sub_cancel w₀ u
      have hval : w₀.1 + (u - w₀).1 = u.1 := congrArg Subtype.val hadd
      rw [hval]
      exact (Finset.mem_filter.mp hu).2
  have hsum_eq :
      (∑ x ∈ F, (Finset.univ.filter (fun k : K => P (π (x + k.1)))).card) =
        ∑ k : K, (F.filter (fun x => P (π (x + k.1)))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hmul :
      Fintype.card K * ((F.filter (fun x => P (π x))).card * Fintype.card W) =
        Fintype.card K * ((Finset.univ.filter (fun w : W => P w.1)).card * F.card) := by
    have lhs_eq :
        (∑ k : K, (F.filter (fun x => P (π (x + k.1)))).card) * Fintype.card W =
          Fintype.card K * ((F.filter (fun x => P (π x))).card * Fintype.card W) := by
      simp_rw [hcol]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
    have rhs_eq :
        (∑ x ∈ F, (Finset.univ.filter (fun k : K => P (π (x + k.1)))).card) * Fintype.card W =
          Fintype.card K * ((Finset.univ.filter (fun w : W => P w.1)).card * F.card) := by
      rw [Finset.sum_mul, Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
      ring
    rw [← lhs_eq, ← hsum_eq, rhs_eq]
  have hKpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  exact Nat.eq_of_mul_eq_mul_left hKpos hmul

/-- Zero-sum hyperplane `{ x : S → Fq | ∑ i, x i = 0 }` over `S : Finset (Fin N)`. -/
def zeroSumSubmodule (Fq : Type) [Field Fq] {N : ℕ} (S : Finset (Fin N)) :
    Submodule Fq ({ i : Fin N // i ∈ S } → Fq) where
  carrier := { x | ∑ i : { i : Fin N // i ∈ S }, x i = 0 }
  add_mem' {a b} ha hb := by
    change (∑ i, (a i + b i)) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change (∑ i, c * a i) = 0
    rw [← Finset.mul_sum, ha, mul_zero]

/-- Linear probe evaluation map `x ↦ (∑ i ∈ S, A r i * x i)_r` on `zeroSumSubmodule Fq S`. -/
def probeEvalMap (Fq : Type) [Field Fq] {N t : ℕ}
    (A : Fin t → Fin N → Fq) (S : Finset (Fin N)) :
    zeroSumSubmodule Fq S →ₗ[Fq] (Fin t → Fq) where
  toFun x r := ∑ i : { i : Fin N // i ∈ S }, A r i.1 * x.1 i
  map_add' x y := by
    funext r
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext r
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

private lemma card_finDim_eq_pow_finrank (Fq : Type) [Field Fq] [Fintype Fq]
    (U : Type) [AddCommGroup U] [Module Fq U] [Fintype U] [Module.Finite Fq U] :
    Fintype.card U = (Fintype.card Fq) ^ (Module.finrank Fq U) := by
  rw [Fintype.card_congr (Module.finBasis Fq U).equivFun.toEquiv]
  simp

/-- Explicit cardinality `|zeroSumSubmodule Fq S| = |Fq|^m` when `S.card = m + 1`. -/
theorem card_zeroSumSubmodule (Fq : Type) [Field Fq] [Fintype Fq] {N : ℕ}
    (S : Finset (Fin N)) {m : ℕ} (hS : S.card = m + 1) :
    Fintype.card (zeroSumSubmodule Fq S) = (Fintype.card Fq) ^ m := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨i₀, hi₀⟩
  let p₀ : { i : Fin N // i ∈ S } := ⟨i₀, hi₀⟩
  let Rest := { p : { i : Fin N // i ∈ S } // p ≠ p₀ }
  let e : zeroSumSubmodule Fq S ≃ (Rest → Fq) :=
    { toFun := fun x p => x.1 p.1
      invFun := fun y =>
        ⟨fun p => if h : p = p₀ then - ∑ q : Rest, y q else y ⟨p, h⟩, by
          show (∑ p : { i : Fin N // i ∈ S },
            (if h : p = p₀ then - ∑ q : Rest, y q else y ⟨p, h⟩)) = 0
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p₀)]
          simp only [↓reduceDIte]
          have herase :
              (∑ p ∈ (Finset.univ : Finset { i : Fin N // i ∈ S }).erase p₀,
                (if h : p = p₀ then - ∑ q : Rest, y q else y ⟨p, h⟩)) =
              ∑ q : Rest, y q := by
            refine Finset.sum_bij
              (fun p hp => (⟨p, (Finset.mem_erase.mp hp).1⟩ : Rest))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => congrArg Subtype.val h)
              (fun q _ => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ q.1⟩, Subtype.ext rfl⟩)
              (fun p hp => by
                have hne' : p ≠ p₀ := (Finset.mem_erase.mp hp).1
                simp [hne'])
          rw [herase, add_neg_cancel]⟩
      left_inv := fun x => by
        ext p
        by_cases hp : p = p₀
        · subst hp
          simp only [↓reduceDIte]
          have hx0 : (∑ q : { i : Fin N // i ∈ S }, x.1 q) = 0 := x.2
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p₀)] at hx0
          have herase :
              (∑ q ∈ (Finset.univ : Finset { i : Fin N // i ∈ S }).erase p₀, x.1 q) =
              ∑ q : Rest, x.1 q.1 := by
            refine Finset.sum_bij
              (fun q hq => (⟨q, (Finset.mem_erase.mp hq).1⟩ : Rest))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => congrArg Subtype.val h)
              (fun q _ => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ q.1⟩, Subtype.ext rfl⟩)
              (fun _ _ => rfl)
          rw [herase] at hx0
          exact eq_neg_of_add_eq_zero_right hx0 |>.symm
        · simp [hp]
      right_inv := fun y => by
        funext q
        simp [q.2] }
  rw [Fintype.card_congr e]
  have hcardS : Fintype.card { i : Fin N // i ∈ S } = m + 1 := by
    rw [Fintype.card_coe, hS]
  have hcardRest : Fintype.card Rest = m := by
    have hc := Fintype.card_subtype_compl (fun p : { i : Fin N // i ∈ S } => p = p₀)
    have h1 : Fintype.card { p : { i : Fin N // i ∈ S } // p = p₀ } = 1 := Fintype.card_unique
    rw [h1, hcardS] at hc
    change Fintype.card Rest = (m + 1) - 1 at hc
    omega
  simp [hcardRest]

/-- Predicate that the row combination `uᵀ A` is constant across `S : Finset α`. -/
def IsConstRowCombOn {Fq α : Type} [Semiring Fq] {t : ℕ}
    (A : Fin t → α → Fq) (S : Finset α) (u : Fin t → Fq) : Prop :=
  ∀ i₁ ∈ S, ∀ i₂ ∈ S, (∑ r : Fin t, u r * A r i₁) = ∑ r : Fin t, u r * A r i₂

/-- Exact finite-field rank-duality identity:
`|ker(probeEvalMap Fq A S)| * |Fq|^t = |Fq|^m * |{u : Fin t → Fq | IsConstRowCombOn A S u}|`. -/
theorem card_ker_probeEvalMap_mul (Fq : Type) [Field Fq] [Fintype Fq] {N t m : ℕ}
    (A : Fin t → Fin N → Fq) (S : Finset (Fin N)) (hS : S.card = m + 1) :
    Fintype.card (LinearMap.ker (probeEvalMap Fq A S)) * (Fintype.card Fq) ^ t =
      (Fintype.card Fq) ^ m *
        (Finset.univ.filter (fun u : Fin t → Fq => IsConstRowCombOn A S u)).card := by
  let V₀ := zeroSumSubmodule Fq S
  let Φ := probeEvalMap Fq A S
  let W := LinearMap.range Φ
  let Ψ : (Fin t → Fq) →ₗ[Fq] Module.Dual Fq W :=
    { toFun := fun u =>
        { toFun := fun y => ∑ r : Fin t, u r * y.1 r
          map_add' := fun y₁ y₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            ring }
      map_add' := fun u₁ u₂ => by
        ext y
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, LinearMap.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun c u => by
        ext y
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk] }
  have hΨ_surj : Function.Surjective Ψ := by
    intro ℓ
    rcases ℓ.exists_extend with ⟨L, hL⟩
    let u : Fin t → Fq := fun r => L (Pi.single r 1)
    refine ⟨u, ?_⟩
    ext y
    have hy_sum : y.1 = ∑ r : Fin t, y.1 r • (Pi.single r 1 : Fin t → Fq) := by
      funext s
      simp [Pi.single_apply]
    have hLy : ℓ y = L y.1 := by
      rw [← hL]; rfl
    rw [hLy, hy_sum, map_sum]
    change (∑ r : Fin t, u r * y.1 r) = ∑ r : Fin t, L (y.1 r • Pi.single r 1)
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  have hker_iff : ∀ u : Fin t → Fq, u ∈ LinearMap.ker Ψ ↔ IsConstRowCombOn A S u := by
    intro u
    rw [LinearMap.mem_ker]
    let f : { i : Fin N // i ∈ S } → Fq := fun i => ∑ r : Fin t, u r * A r i.1
    have hpair : ∀ x : V₀, (Ψ u) ⟨Φ x, LinearMap.mem_range_self Φ x⟩ =
        ∑ i : { i : Fin N // i ∈ S }, f i * x.1 i := by
      intro x
      change (∑ r : Fin t, u r * (∑ i : { i : Fin N // i ∈ S }, A r i.1 * x.1 i)) = _
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul]
    constructor
    · intro hu i₁ hi₁ i₂ hi₂
      by_cases h12 : i₁ = i₂
      · subst h12; rfl
      · let p₁ : { i : Fin N // i ∈ S } := ⟨i₁, hi₁⟩
        let p₂ : { i : Fin N // i ∈ S } := ⟨i₂, hi₂⟩
        have hp12 : p₁ ≠ p₂ := fun h => h12 (congrArg Subtype.val h)
        let x : V₀ :=
          ⟨fun p => if p = p₁ then 1 else if p = p₂ then -1 else 0, by
            show (∑ p : { i : Fin N // i ∈ S },
              (if p = p₁ then (1 : Fq) else if p = p₂ then -1 else 0)) = 0
            rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p₁)]
            simp only [↓reduceIte]
            have hp2_mem : p₂ ∈ (Finset.univ : Finset { i : Fin N // i ∈ S }).erase p₁ :=
              Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p₂⟩
            rw [← Finset.sum_erase_add _ _ hp2_mem]
            have hrest :
                (∑ p ∈ ((Finset.univ : Finset { i : Fin N // i ∈ S }).erase p₁).erase p₂,
                  (if p = p₁ then (1 : Fq) else if p = p₂ then -1 else 0)) = 0 := by
              refine Finset.sum_eq_zero (fun p hp => ?_)
              have hne2 : p ≠ p₂ := (Finset.mem_erase.mp hp).1
              have hne1 : p ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
              simp [hne1, hne2]
            rw [hrest, zero_add]
            simp [hp12.symm]⟩
        have h0 : (Ψ u) ⟨Φ x, LinearMap.mem_range_self Φ x⟩ = 0 := by
          rw [hu]; rfl
        rw [hpair x] at h0
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p₁)] at h0
        have hp2_mem : p₂ ∈ (Finset.univ : Finset { i : Fin N // i ∈ S }).erase p₁ :=
          Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p₂⟩
        rw [← Finset.sum_erase_add _ _ hp2_mem] at h0
        have hrest :
            (∑ p ∈ ((Finset.univ : Finset { i : Fin N // i ∈ S }).erase p₁).erase p₂,
              f p * x.1 p) = 0 := by
          refine Finset.sum_eq_zero (fun p hp => ?_)
          have hne2 : p ≠ p₂ := (Finset.mem_erase.mp hp).1
          have hne1 : p ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
          dsimp [x]
          simp [hne1, hne2]
        rw [hrest, zero_add] at h0
        dsimp [x] at h0
        simp only [↓reduceIte, hp12.symm, mul_one, mul_neg] at h0
        have hfp : f p₁ - f p₂ = 0 := by
          rw [sub_eq_add_neg, add_comm]
          exact h0
        exact sub_eq_zero.mp hfp
    · intro hconst
      ext y
      rcases y with ⟨_, ⟨x, rfl⟩⟩
      change (Ψ u) ⟨Φ x, LinearMap.mem_range_self Φ x⟩ = 0
      rw [hpair x]
      have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hneS with ⟨i₀, hi₀⟩
      have hfeq : ∀ i : { i : Fin N // i ∈ S }, f i = f ⟨i₀, hi₀⟩ :=
        fun i => hconst i.1 i.2 i₀ hi₀
      have hx0 : (∑ i : { i : Fin N // i ∈ S }, x.1 i) = 0 := x.2
      simp_rw [hfeq]
      rw [← Finset.mul_sum, hx0, mul_zero]
  have hrkΦ := LinearMap.finrank_range_add_finrank_ker Φ
  have hrkΨ := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrangeΨ : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hΨ_surj
  rw [hrangeΨ, finrank_top, Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin] at hrkΨ
  change Module.finrank Fq W + Module.finrank Fq (LinearMap.ker Φ) = Module.finrank Fq V₀ at hrkΦ
  change Module.finrank Fq W + Module.finrank Fq (LinearMap.ker Ψ) = t at hrkΨ
  have hdim : Module.finrank Fq (LinearMap.ker Φ) + t =
      Module.finrank Fq V₀ + Module.finrank Fq (LinearMap.ker Ψ) := by omega
  have hpow :
      (Fintype.card Fq) ^ (Module.finrank Fq (LinearMap.ker Φ)) * (Fintype.card Fq) ^ t =
        (Fintype.card Fq) ^ (Module.finrank Fq V₀) *
          (Fintype.card Fq) ^ (Module.finrank Fq (LinearMap.ker Ψ)) := by
    rw [← pow_add, ← pow_add, hdim]
  rw [← card_finDim_eq_pow_finrank Fq (LinearMap.ker Φ),
    ← card_finDim_eq_pow_finrank Fq V₀,
    ← card_finDim_eq_pow_finrank Fq (LinearMap.ker Ψ)] at hpow
  rw [hpow, card_zeroSumSubmodule Fq S hS]
  congr 1
  rw [Fintype.card_subtype]
  congr 1
  ext u
  simp [hker_iff]

private lemma exists_le_of_sum_swap_bound {M Idx : Type} [Fintype M] [Nonempty M] [Fintype Idx]
    (f : M → Idx → ℕ) (g : M → Idx → ℕ) (c₁ c₂ B : ℕ)
    (heq : ∀ (x : M) (i : Idx), f x i * c₁ = c₂ * g x i)
    (hper : ∀ i : Idx, (∑ x : M, g x i) * c₂ ≤ Fintype.card M * B) :
    ∃ x : M, (∑ i : Idx, f x i) * c₁ ≤ Fintype.card Idx * B := by
  have htot : (∑ x : M, ((∑ i : Idx, f x i) * c₁)) ≤ Fintype.card M * (Fintype.card Idx * B) := by
    have h1 : ∀ x : M, (∑ i : Idx, f x i) * c₁ = ∑ i : Idx, c₂ * g x i := by
      intro x
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => heq x i)
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc (∑ i : Idx, ∑ x : M, c₂ * g x i)
      _ = ∑ i : Idx, (∑ x : M, g x i) * c₂ := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun x _ => Nat.mul_comm _ _)
      _ ≤ ∑ _i : Idx, (Fintype.card M * B) := Finset.sum_le_sum (fun i _ => hper i)
      _ = Fintype.card Idx * (Fintype.card M * B) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card M * (Fintype.card Idx * B) := Nat.mul_left_comm _ _ _
  by_contra hnone
  rcases ‹Nonempty M› with ⟨x₀⟩
  have hall : ∀ x ∈ (Finset.univ : Finset M),
      Fintype.card Idx * B < (∑ i : Idx, f x i) * c₁ := by
    intro x _
    have hx : ¬ ((∑ i : Idx, f x i) * c₁ ≤ Fintype.card Idx * B) := fun h => hnone ⟨x, h⟩
    omega
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨x₀, Finset.mem_univ x₀⟩ hall
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  omega

private lemma sum_constRowCombOn_mul_le (Fq : Type) [Field Fq] [Fintype Fq]
    {N : ℕ} (t m : ℕ) (S : Finset (Fin N)) (hS : S.card = m + 1) :
    (∑ B : (Fin t × Fin N → Fq),
      (Finset.univ.filter (fun u : Fin t → Fq =>
        IsConstRowCombOn (Equiv.curry (Fin t) (Fin N) Fq B) S u)).card) *
      (Fintype.card Fq) ^ m ≤
    Fintype.card (Fin t × Fin N → Fq) * ((Fintype.card Fq) ^ m + (Fintype.card Fq) ^ t) := by
  let q := Fintype.card Fq
  have hq_pos : 0 < q := Fintype.card_pos_iff.mpr ⟨0⟩
  let eMat : (Fin t × Fin N → Fq) ≃ (Fin t → Fin N → Fq) := Equiv.curry (Fin t) (Fin N) Fq
  let M := Fin t × Fin N → Fq
  have hswap :
      (∑ B : M,
        (Finset.univ.filter (fun u : Fin t → Fq => IsConstRowCombOn (eMat B) S u)).card) =
      ∑ u : Fin t → Fq,
        (Finset.univ.filter (fun B : M => IsConstRowCombOn (eMat B) S u)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_mul]
  have hu_bound : ∀ u : Fin t → Fq,
      (Finset.univ.filter (fun B : M => IsConstRowCombOn (eMat B) S u)).card * q ^ m ≤
        if u = 0 then Fintype.card M * q ^ m else Fintype.card M := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      simp only [↓reduceIte]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    · simp only [hu0, ↓reduceIte]
      have hr : ∃ r₀ : Fin t, u r₀ ≠ 0 := by
        by_contra hall
        exact hu0 (funext fun r => Classical.not_not.mp fun h => hall ⟨r, h⟩)
      rcases hr with ⟨r₀, hr₀⟩
      let H := { i : Fin N // i ∈ S } → Fq
      let ev : M →+ H :=
        { toFun := fun B i => ∑ r : Fin t, u r * B (r, i.1)
          map_zero' := by
            funext i
            change (∑ r : Fin t, u r * (0 : Fq)) = 0
            simp
          map_add' := fun B₁ B₂ => by
            funext i
            change (∑ r : Fin t, u r * (B₁ (r, i.1) + B₂ (r, i.1))) =
              (∑ r : Fin t, u r * B₁ (r, i.1)) + ∑ r : Fin t, u r * B₂ (r, i.1)
            simp only [mul_add, Finset.sum_add_distrib] }
      have hev_surj : Function.Surjective ev := by
        intro w
        let B : M := fun p =>
          if p.1 = r₀ then (if ha : p.2 ∈ S then (u r₀)⁻¹ * w ⟨p.2, ha⟩ else 0) else 0
        refine ⟨B, ?_⟩
        funext i
        change (∑ r : Fin t, u r * B (r, i.1)) = w i
        rw [Finset.sum_eq_single r₀]
        · dsimp [B]
          simp [i.2, mul_inv_cancel_left₀ hr₀]
        · intro r _ hne
          dsimp [B]; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
      let Pconst : H → Prop := fun w => ∀ i₁ i₂ : { i : Fin N // i ∈ S }, w i₁ = w i₂
      have hiff : ∀ B : M, IsConstRowCombOn (eMat B) S u ↔ Pconst (ev B) := by
        intro B
        constructor
        · intro h i₁ i₂; exact h i₁.1 i₁.2 i₂.1 i₂.2
        · intro h i₁ hi₁ i₂ hi₂; exact h ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      have hpush := card_filter_comp_surjective_mul ev hev_surj Pconst
      have hfilt_card :
          (Finset.univ.filter (fun B : M => IsConstRowCombOn (eMat B) S u)).card =
            (Finset.univ.filter (fun x : M => Pconst (ev x))).card := by
        congr 1
        ext B
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hiff B
      have hcardH : Fintype.card H = q ^ (m + 1) := by
        dsimp [H, q]
        simp [hS]
      have hcardP : (Finset.univ.filter Pconst).card = q := by
        have hneS : S.Nonempty := Finset.card_pos.mp (by rw [hS]; omega)
        rcases hneS with ⟨i₀, hi₀⟩
        let p₀ : { i : Fin N // i ∈ S } := ⟨i₀, hi₀⟩
        refine le_antisymm ?_ ?_
        · calc (Finset.univ.filter Pconst).card
            _ ≤ (Finset.univ : Finset Fq).card := by
                refine Finset.card_le_card_of_injOn (fun w => w p₀)
                  (fun _ _ => Finset.mem_univ _) ?_
                intro w₁ hw₁ w₂ hw₂ heq
                dsimp at heq
                have hc₁ := (Finset.mem_filter.mp hw₁).2
                have hc₂ := (Finset.mem_filter.mp hw₂).2
                funext i
                rw [hc₁ i p₀, heq, ← hc₂ i p₀]
            _ = q := Finset.card_univ
        · calc q = (Finset.univ : Finset Fq).card := Finset.card_univ.symm
            _ ≤ (Finset.univ.filter Pconst).card := by
                refine Finset.card_le_card_of_injOn (fun c (_ : { i : Fin N // i ∈ S }) => c)
                  (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) ?_
                intro c₁ _ c₂ _ heq
                exact congrFun heq p₀
      have hpush2 :
          (Finset.univ.filter (fun B : M => IsConstRowCombOn (eMat B) S u)).card *
            (q ^ m * q) = Fintype.card M * q := by
        calc (Finset.univ.filter (fun B : M => IsConstRowCombOn (eMat B) S u)).card *
              (q ^ m * q)
          _ = (Finset.univ.filter (fun x : M => Pconst (ev x))).card *
                Fintype.card H := by rw [hfilt_card, hcardH, pow_succ]
          _ = (Finset.univ.filter Pconst).card * Fintype.card M := hpush
          _ = q * Fintype.card M := by rw [hcardP]
          _ = Fintype.card M * q := Nat.mul_comm _ _
      have heq_m :
          (Finset.univ.filter (fun B : M => IsConstRowCombOn (eMat B) S u)).card * q ^ m =
            Fintype.card M :=
        Nat.eq_of_mul_eq_mul_right hq_pos (by rw [Nat.mul_assoc]; exact hpush2)
      exact le_of_eq heq_m
  refine (Finset.sum_le_sum (fun u _ => hu_bound u)).trans ?_
  have h0_mem : (0 : Fin t → Fq) ∈ (Finset.univ : Finset (Fin t → Fq)) := Finset.mem_univ 0
  rw [← Finset.sum_erase_add Finset.univ _ h0_mem]
  simp only [↓reduceIte]
  have herase_sum :
      (∑ u ∈ (Finset.univ : Finset (Fin t → Fq)).erase 0,
        (if u = 0 then Fintype.card M * q ^ m else Fintype.card M)) ≤
      Fintype.card M * q ^ t := by
    have h1 : ∀ u ∈ (Finset.univ : Finset (Fin t → Fq)).erase 0,
        (if u = 0 then Fintype.card M * q ^ m else Fintype.card M) = Fintype.card M := by
      intro u hu
      simp [(Finset.mem_erase.mp hu).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    calc ((Finset.univ : Finset (Fin t → Fq)).erase 0).card
      _ ≤ (Finset.univ : Finset (Fin t → Fq)).card := Finset.card_erase_le
      _ = q ^ t := by simp [q]
  linarith

/-- **Probabilistic-Method Linear-Probe Matrix Existence over Any Finite Field `Fq`**:
For any nonempty finite index set `Idx` and family `S : Idx → Finset (Fin N)` with
`(S idx).card = m + 1`, there exists `A : Fin t → Fin N → Fq` such that
`(∑ idx : Idx, |ker(probeEvalMap Fq A (S idx))|) * |Fq|^t ≤ |Idx| * (|Fq|^m + |Fq|^t)`. -/
theorem exists_probe_matrix_zeroSum_ker_bound (Fq : Type) [Field Fq] [Fintype Fq]
    {N : ℕ} {Idx : Type} [Fintype Idx] [Nonempty Idx]
    (t m : ℕ) (S : Idx → Finset (Fin N)) (hS : ∀ idx : Idx, (S idx).card = m + 1) :
    ∃ A : Fin t → Fin N → Fq,
      (∑ idx : Idx, Fintype.card (LinearMap.ker (probeEvalMap Fq A (S idx)))) *
        (Fintype.card Fq) ^ t ≤
      Fintype.card Idx * ((Fintype.card Fq) ^ m + (Fintype.card Fq) ^ t) := by
  let q := Fintype.card Fq
  let eMat : (Fin t × Fin N → Fq) ≃ (Fin t → Fin N → Fq) := Equiv.curry (Fin t) (Fin N) Fq
  have : Nonempty (Fin t × Fin N → Fq) := ⟨0⟩
  rcases exists_le_of_sum_swap_bound
      (M := Fin t × Fin N → Fq) (Idx := Idx)
      (fun B idx => Fintype.card (LinearMap.ker (probeEvalMap Fq (eMat B) (S idx))))
      (fun B idx =>
        (Finset.univ.filter (fun u : Fin t → Fq => IsConstRowCombOn (eMat B) (S idx) u)).card)
      (q ^ t) (q ^ m) (q ^ m + q ^ t)
      (fun B idx => card_ker_probeEvalMap_mul Fq (eMat B) (S idx) (hS idx))
      (fun idx => sum_constRowCombOn_mul_le Fq t m (S idx) (hS idx)) with ⟨B, hB⟩
  exact ⟨eMat B, hB⟩

end TruthMines.Results.PHPPseudoSolutions
