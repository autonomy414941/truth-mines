module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cube averages and multilinear restrictions
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι J : Type*} [DecidableEq ι]

theorem refresh [Fintype ι] [Fintype J] [Nonempty J] (i : ι)
    {K : Type*} [Field K] [CharZero K] (f : (ι → J) → K) :
    (𝔼 x, f x) = 𝔼 x : ι → J, 𝔼 j, f (Function.update x i j) := by
  let t (a : (ι → J) × J) := (Function.update a.1 i a.2, a.1 i)
  have ht : Function.Involutive t := by
    rintro ⟨x, y⟩
    simp [t]
  have he := Fintype.expect_equiv (ht.toPerm) (fun a => f a.1)
    (fun a => f (Function.update a.1 i a.2)) (fun a => congrArg (fun b => f b.1) (ht a).symm)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Fintype.expect_const] using he

def sign (x : Bool) : ℝ := if x then 1 else -1

@[simp] theorem abs_sign (x : Bool) : |sign x| = 1 := by cases x <;> simp [sign]

theorem bool_avg {K : Type*} [Field K] [CharZero K] (f : Bool → K) :
    (𝔼 i, f i) = (f true + f false)/2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  norm_num

theorem cube_split (U : Finset ι) (i : ι) (hi : i ∉ U)
    {M : Type*} [AddCommMonoid M] (a : Finset ι → M) :
    ∑ S ∈ (insert i U).powerset, a S =
      ∑ S ∈ U.powerset, a S + ∑ S ∈ U.powerset, a (insert i S) := by
  have hn (S : Finset ι) (hS : S ∈ U.powerset) : i ∉ S :=
    fun h => hi (mem_powerset.mp hS h)
  rw [powerset_insert, sum_union, sum_image]
  · intro S hS T hT he
    simpa [hn S hS, hn T hT] using congrArg (fun A : Finset ι => A.erase i) he
  · rw [disjoint_left]
    intro S hS hT
    obtain ⟨T, _, rfl⟩ := mem_image.mp hT
    exact hn _ hS (mem_insert_self _ _)

/-- Partition the variables without changing ambient index type. -/
theorem sum_blocks {U V : Finset ι} (hd : Disjoint U V)
    {M : Type*} [AddCommMonoid M] (a : Finset ι → M) :
    ∑ S ∈ (U ∪ V).powerset, a S =
      ∑ T ∈ U.powerset, ∑ W ∈ V.powerset, a (T ∪ W) := by
  rw [← sum_product']
  symm
  apply sum_bij' (fun p _ => p.1 ∪ p.2) (fun S _ => (S ∩ U, S ∩ V))
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp h1) (mem_powerset.mp h2))
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨S,T⟩ h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    have hs := mem_powerset.mp h1
    have ht := mem_powerset.mp h2
    have hn := disjoint_left.mp hd
    apply Prod.ext <;> dsimp only <;> ext x <;> simp only [mem_inter, mem_union]
    · exact ⟨fun h => h.1.resolve_right (fun k => hn h.2 (ht k)), fun k => ⟨.inl k, hs k⟩⟩
    · exact ⟨fun h => h.1.resolve_left (fun k => hn (hs k) h.2), fun k => ⟨.inr k, ht k⟩⟩
  · intro S hS
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hS)]
  · intros; rfl

/-- Multilinear extension of a Walsh expansion. -/
def poly (U : Finset ι) (a : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, a S * ∏ i ∈ S, x i

def Bdd (U : Finset ι) (a : Finset ι → ℝ) (M : ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) → |poly U a x| ≤ M

def Deg (U : Finset ι) (a : Finset ι → ℝ) (d : ℕ) : Prop :=
  ∀ S ∈ U.powerset, d < S.card → a S = 0

def fixBlock (V : Finset ι) (a : Finset ι → ℝ) (y : ι → ℝ) (T : Finset ι) : ℝ :=
  poly V (fun W => a (T ∪ W)) y

variable {U V : Finset ι} {a : Finset ι → ℝ} {M : ℝ} {d : ℕ}

theorem Bdd.fix (h : Bdd (U ∪ V) a M) (hd : Disjoint U V)
    {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) : Bdd U (fixBlock V a y) M := by
  intro x hx
  let z i := if i ∈ U then x i else y i
  have hz : ∀ i, |z i| ≤ 1 := by intro i; unfold z; split <;> [apply hx; apply hy]
  suffices hh : poly U (fixBlock V a y) x = poly (U ∪ V) a z by rw [hh]; exact h _ hz
  unfold poly
  rw [sum_blocks hd]
  refine sum_congr rfl fun S hS => ?_
  unfold fixBlock poly
  rw [sum_mul]
  refine sum_congr rfl fun W hW => ?_
  have h1 := mem_powerset.mp hS
  have h2 := mem_powerset.mp hW
  rw [prod_union (hd.mono h1 h2),
    prod_congr (s₁ := S) (f := z) (g := x) rfl (fun i hi => ite_eq_left (h1 hi)),
    prod_congr (s₁ := W) (f := z) (g := y) rfl
      (fun i hi => ite_eq_right (fun h => disjoint_left.mp hd h (h2 hi)))]
  ring

theorem Deg.fix (h : Deg (U ∪ V) a d) (y : ι → ℝ) : Deg U (fixBlock V a y) d := by
  intro S hS hs
  unfold fixBlock poly
  refine sum_eq_zero fun W hW => ?_
  have ht := union_subset_union (mem_powerset.mp hS) (mem_powerset.mp hW)
  dsimp only
  rw [h _ (mem_powerset.mpr ht) (hs.trans_le (card_le_card subset_union_left)), zero_mul]

theorem poly_insert (i : ι) (hi : i ∉ U) (x : ι → ℝ) :
    poly (insert i U) a x =
      poly U a x + x i * poly U (fun S => a (insert i S)) x := by
  unfold poly
  rw [cube_split _ _ hi, mul_sum]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [prod_insert (fun h => hi (mem_powerset.mp hS h))]
  ring

omit [DecidableEq ι] in
theorem poly_congr {x y : ι → ℝ} (h : ∀ i ∈ U, x i = y i) : poly U a x = poly U a y :=
  sum_congr rfl fun _ hS => congrArg (_ * ·) (prod_congr rfl fun i hi => h i (mem_powerset.mp hS hi))

theorem poly_sign (x : ι → Bool) (i : ι) (hi : i ∉ U) (j : Bool) :
    poly (insert i U) a (sign ∘ Function.update x i j) =
      poly U a (sign ∘ x) + sign j * poly U (fun S => a (insert i S)) (sign ∘ x) := by
  have h (k : ι) (hk : k ∈ U) :
      (sign ∘ Function.update x i j) k = (sign ∘ x) k := by
    simp [Function.update_of_ne (show k ≠ i by rintro rfl; contradiction)]
  rw [poly_insert _ hi, poly_congr (a := a) h, poly_congr (a := fun S => a (insert i S)) h]
  simp

theorem bdd_of_signs (h : ∀ y : ι → Bool, |poly U a (sign ∘ y)| ≤ M) :
    Bdd U a M := by
  induction U using Finset.induction_on generalizing a with
  | empty =>
    intro x _
    simpa [poly] using h (fun _ => false)
  | @insert i U hi ih =>
    let b : Finset ι → ℝ := fun S => a (insert i S)
    have hlin (t : ℝ) (x : ι → ℝ) : poly U (fun S => a S + t*b S) x =
        poly U a x + t * poly U b x := by
      simp only [poly, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    have hb (j : Bool) : Bdd U (fun S => a S + sign j*b S) M := by
      apply ih
      intro y
      rw [hlin]
      simpa only [poly_sign _ _ hi, b] using h (Function.update y i j)
    intro x hx
    have e (j : Bool) := hb j x hx
    simp only [hlin] at e
    have ep := abs_le.mp (e true)
    have em := abs_le.mp (e false)
    norm_num [sign] at ep em
    rw [poly_insert i hi]
    change |poly U a x + x i * poly U b x| ≤ M
    have he := abs_le.mp (hx i)
    rcases le_total 0 (poly U b x) with hz | hz
    · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end TruthMines.WalshGrowth
