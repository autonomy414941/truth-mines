module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Finite generation over `p`-th powers and inseparable Kummer towers

Shared field-theoretic criterion governing the stability of trilinear slice rank, cubic strength,
partition rank, and Kronecker slice-rank products under extension to an algebraic closure in prime
characteristic `p` (following the characterization of fields of finite imperfection degree
`[K : K^p]`):

* **`p`-th power generation and uniform generator bounds**: `Generates p b` expresses that `K^p`
  together with `b` generates `K` as a subfield; `primitive`, `powered`, `roots`, and `generators`
  bound the number of algebraic-closure generators needed to cover any finite subset of `E` by
  `b.length + 1`, and `adjoin_cons_le_restrictScalars` gives the single-element tower step.
* **Independent `p`-th root towers**: when no finite list generates `K` over `K^p`, `root_degree`
  and `independent_roots` build arbitrarily long tuples `t : Fin n → E` of `p`-th roots of elements
  of `K` spanning an extension of degree `p^n`.
* **Infinitely-many-variable rational counterexample field**: `RationalField p = FractionRing
  (MvPolynomial ℕ (ZMod p))` fails finite generation over its `p`-th powers (`not_generated`) via
  partial-derivative constant subfields (`constants`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.FieldTheory.InseparableGeneration

open Finset IntermediateField Module MvPolynomial Polynomial

/-! ### Finite generation over the subfield of `p`-th powers -/

section Generation

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Every subfield of `K` containing all `p`-th powers and the list `b` is all of `K`. -/
def Generates (p : ℕ) (b : List K) : Prop :=
  ∀ F : Subfield K, (∀ x : K, x ^ p ∈ F) → (∀ x ∈ b, x ∈ F) → ∀ x : K, x ∈ F

theorem primitive [Algebra.IsAlgebraic K E] (s : Set E) (hs : s.Finite)
    (h : s ⊆ (separableClosure K E : Set E)) : ∃ z : E, s ⊆ (K⟮z⟯ : Set E) := by
  let L := adjoin K s
  let : Finite s := hs
  let : FiniteDimensional K L := finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  let : Algebra.IsSeparable K L :=
    (isSeparable_adjoin_iff_isSeparable K E).mpr
      (fun x hx => mem_separableClosure_iff.mp (h hx))
  obtain ⟨z, hz⟩ := Field.exists_primitive_element K L
  refine ⟨z.val, ?_⟩
  intro x hx
  let y : L := ⟨x, subset_adjoin K s hx⟩
  have hy : y ∈ K⟮z⟯ := hz.symm ▸ (show y ∈ (⊤ : IntermediateField K L) from mem_top)
  suffices ∀ w ∈ K⟮z⟯, w.val ∈ K⟮z.val⟯ from this y hy
  intro w hw
  induction hw using IntermediateField.adjoin_induction with
  | mem w hw => obtain rfl : w = z := hw; exact mem_adjoin_simple_self _ _
  | algebraMap a => exact IntermediateField.algebraMap_mem _ _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | mul _ _ _ _ ha hb => exact mul_mem ha hb
  | inv _ _ ha => exact inv_mem ha

theorem powered (p : ℕ) [Fact p.Prime] [Algebra.IsAlgebraic K E] [CharP K p] [CharP E p]
    (s : Set E) (hs : s.Finite) : ∃ (e : ℕ) (z : E), ∀ x ∈ s, x ^ p ^ e ∈ K⟮z⟯ := by
  let S := separableClosure K E
  have hh (x : E) : ∃ e : ℕ, x ^ p ^ e ∈ S := by
    obtain ⟨e, y, he⟩ := IsPurelyInseparable.pow_mem S p x
    exact ⟨e, he ▸ y.property⟩
  choose d hd using hh
  obtain ⟨e, he⟩ := (hs.image d).bddAbove
  let f (x : E) := x ^ p ^ e
  have hf : f '' s ⊆ (S : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hl := he (show d x ∈ d '' s from ⟨x, hx, rfl⟩)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hl
    unfold f
    rw [hj, pow_add, pow_mul]
    exact pow_mem (hd x) _
  obtain ⟨z, hz⟩ := primitive (f '' s) (hs.image f) hf
  exact ⟨e, z, fun x hx => hz ⟨x, hx, rfl⟩⟩

theorem roots {p : ℕ} [ExpChar E p] (b : List K) (hb : Generates p b)
    (L : IntermediateField K E) (e : ℕ)
    (he : ∀ a ∈ b, ∃ y ∈ L, y ^ p ^ e = algebraMap K E a) :
    ∀ x : K, ∃ y ∈ L, y ^ p ^ e = algebraMap K E x := by
  induction e with
  | zero =>
    exact fun x => ⟨_, L.algebraMap_mem x, by simp⟩
  | succ e ih =>
    have hp : ∀ x : K, ∃ y ∈ L, y ^ p ^ e = algebraMap K E x := by
      apply ih
      intro a ha
      obtain ⟨y, hy, hy'⟩ := he a ha
      exact ⟨y ^ p, pow_mem hy _, by rw [← pow_mul, ← pow_succ', hy']⟩
    let F := (L.toSubfield.map (iterateFrobenius E p (e + 1))).comap (algebraMap K E)
    have hs (x : K) : x ^ p ∈ F := by
      obtain ⟨y, hy, hy'⟩ := hp x
      exact ⟨y, hy, by rw [iterateFrobenius_def, pow_succ, pow_mul, hy', map_pow]⟩
    exact hb F hs he

theorem generators {p : ℕ} [Fact p.Prime] [Algebra.IsAlgebraic K E] [IsAlgClosed E]
    [CharP K p] [CharP E p] (b : List K) (hb : Generates p b) (s : Set E) (hs : s.Finite) :
    ∃ l : List E, l.length ≤ b.length + 1 ∧ s ⊆ (adjoin K {x | x ∈ l} : Set E) := by
  obtain ⟨e, z, hz⟩ := powered (K := K) p s hs
  choose r hr using fun a : E => IsAlgClosed.exists_pow_nat_eq a
    (show 0 < p ^ e from pow_pos (Fact.out : p.Prime).pos _)
  let l := r z :: b.map (fun x => r (algebraMap K E x))
  let L := adjoin K {x | x ∈ l}
  refine ⟨l, by simp [l], ?_⟩
  have he (a : K) (ha : a ∈ b) : ∃ y ∈ L, y ^ p ^ e = algebraMap K E a := by
    refine ⟨_, subset_adjoin K _ (show r (algebraMap K E a) ∈ l from ?_), hr _⟩
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  let G := L.toSubfield.map (iterateFrobenius E p e)
  have hg (x : K) : algebraMap K E x ∈ G := roots b hb L e he x
  have hgz : z ∈ G := by
    refine ⟨r z, ?_, hr _⟩
    exact subset_adjoin K _ (show r z ∈ l from List.mem_cons_self)
  have hl (w : E) (hw : w ∈ K⟮z⟯) : w ∈ G := by
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw => obtain rfl : w = z := hw; exact hgz
    | algebraMap a => exact hg a
    | add _ _ _ _ ha hc => exact add_mem ha hc
    | mul _ _ _ _ ha hc => exact mul_mem ha hc
    | inv _ _ ha => exact inv_mem ha
  intro x hx
  obtain ⟨y, hy, hy'⟩ := hl _ (hz x hx)
  have hyx : y = x := (iterateFrobenius E p e).injective hy'
  exact hyx ▸ (show y ∈ L from hy)

/-- Single-step scalar-restriction inclusion for adjoining a non-empty list `a :: l` over `K`. -/
theorem adjoin_cons_le_restrictScalars (K : Type) [Field K] [Algebra K E] (a : E) (l : List E) :
    adjoin K {x : E | x ∈ a :: l} ≤ (adjoin K⟮a⟯ {x : E | x ∈ l}).restrictScalars K := by
  rw [restrictScalars_adjoin_eq_sup,
    show {x : E | x ∈ a :: l} = ({a} : Set E) ∪ {x : E | x ∈ l} from by ext; simp, adjoin_union]

end Generation

/-! ### Independent `p`-th root towers -/

section RootTower

variable {K E : Type} [Field K] [Field E] [Algebra K E] {p : ℕ} [Fact p.Prime]

theorem root_degree [CharP E p] (L : IntermediateField K E) (x : K) (u : E)
    (hu : u ^ p = algebraMap K E x) (h : u ∉ L) :
    finrank L L⟮u⟯ = p := by
  let c := algebraMap K L x
  have hc : u ^ p = algebraMap L E c := hu.trans (IsScalarTower.algebraMap_apply K L E x)
  have hn (y : L) : y ^ p ≠ c := by
    intro hy
    have he : u = algebraMap L E y := (frobenius E p).injective (by
      simp only [frobenius_def, hc, ← map_pow, hy])
    exact h (he.symm ▸ y.property)
  have he : (Polynomial.aeval u) (Polynomial.X ^ p - Polynomial.C c) = 0 := by simp [hc]
  have hm := monic_X_pow_sub_C c (Fact.out : p.Prime).ne_zero
  have hint : IsIntegral L u := ⟨_, hm, he⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime Fact.out hn) he hm, natDegree_X_pow_sub_C]

theorem independent_roots [CharP E p] [IsAlgClosed E]
    (h : ¬ ∃ b : List K, Generates p b) (n : ℕ) :
    ∃ t : Fin n → E, (∀ i, ∃ a : K, t i ^ p = algebraMap K E a) ∧
      finrank K (adjoin K (Set.range t)) = p ^ n := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨t, ht, hd⟩ := ih
    choose b hb using ht
    let L := adjoin K (Set.range t)
    have hn : ¬ Generates p (List.ofFn b) := fun hg => h ⟨_, hg⟩
    unfold Generates at hn
    push Not at hn
    obtain ⟨F, hs, hb', x, hx⟩ := hn
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K E x) (Fact.out : p.Prime).pos
    have hout : u ∉ L := by
      intro hmem
      let S := F.map (algebraMap K E)
      have hp (v : E) (hv : v ∈ L) : v ^ p ∈ S := by
        change frobenius E p v ∈ S
        induction hv using IntermediateField.adjoin_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact ⟨b i, hb' _ (List.mem_ofFn.mpr ⟨i, rfl⟩), (hb i).symm⟩
        | algebraMap a => exact ⟨a ^ p, hs a, map_pow _ _ _⟩
        | add _ _ _ _ ha hc => rw [map_add]; exact S.add_mem ha hc
        | mul _ _ _ _ ha hc => rw [map_mul]; exact S.mul_mem ha hc
        | inv _ _ ha => rw [map_inv₀]; exact S.inv_mem ha
      obtain ⟨a, ha, he⟩ := hp u hmem
      exact hx ((algebraMap K E).injective (he.trans hu) ▸ ha)
    refine ⟨Fin.cons u t, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨x, hu⟩
      | succ i => exact ⟨b i, by simp [hb]⟩
    · have he : adjoin K (Set.range (Fin.cons u t : Fin (n + 1) → E)) =
          (L⟮u⟯).restrictScalars K := by
        rw [Fin.range_cons, ← Set.singleton_union, adjoin_union, restrictScalars_adjoin_eq_sup,
          sup_comm]
      rw [he, pow_succ]
      change finrank K L⟮u⟯ = _
      rw [← finrank_mul_finrank K L L⟮u⟯, root_degree L x u hu hout, hd]

end RootTower

/-! ### Infinitely-many-variable rational-function counterexample field -/

section CounterexampleField

abbrev Polys (p : ℕ) := MvPolynomial ℕ (ZMod p)
abbrev RationalField (p : ℕ) [Fact p.Prime] := FractionRing (Polys p)

variable {p : ℕ} [Fact p.Prime]

def inc (p : ℕ) [Fact p.Prime] := algebraMap (Polys p) (RationalField p)

theorem inc_injective : Function.Injective (inc p) := IsFractionRing.injective _ _

def constants (p : ℕ) [Fact p.Prime] (j : ℕ) : Subfield (RationalField p) where
  carrier := {x | ∃ a b : Polys p, pderiv j a = 0 ∧ pderiv j b = 0 ∧ inc p b ≠ 0 ∧
    inc p a / inc p b = x}
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, ha, hb, hb', rfl⟩
    exact ⟨-a, b, by simp [ha, hb, hb', neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, b, ha, hb, hb', rfl⟩
    by_cases hz : inc p a = 0
    · exact ⟨0, 1, by simp [hz]⟩
    exact ⟨b, a, hb, ha, hz, (inv_div _ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb', rfl⟩ ⟨c, d, hc, hd, hd', rfl⟩
    refine ⟨a * c, b * d, ?_, ?_, ?_, ?_⟩
    · simp [ha, hc]
    · simp [hb, hd]
    · rw [map_mul]; exact mul_ne_zero hb' hd'
    · simp [div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb', rfl⟩ ⟨c, d, hc, hd, hd', rfl⟩
    refine ⟨a * d + b * c, b * d, ?_, ?_, ?_, ?_⟩
    · simp [ha, hb, hc, hd]
    · simp [hb, hd]
    · rw [map_mul]; exact mul_ne_zero hb' hd'
    · simp [div_add_div _ _ hb' hd']

theorem not_generated (p : ℕ) [Fact p.Prime] :
    ¬ ∃ b : List (RationalField p), Generates p b := by
  classical
  rintro ⟨l, hl⟩
  choose a b hb he using fun x : RationalField p => IsFractionRing.div_surjective (Polys p) x
  have hn (x) : inc p (b x) ≠ 0 :=
    (map_ne_zero_iff _ inc_injective).mpr (nonZeroDivisors.ne_zero (hb x))
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset
    (l.toFinset.biUnion fun x => (a x).vars ∪ (b x).vars)
  have hs (x : RationalField p) : x ^ p ∈ constants p j := by
    refine ⟨(a x) ^ p, (b x) ^ p, ?_, ?_, ?_, ?_⟩
    · rw [pderiv_pow, CharP.cast_eq_zero (Polys p) p, zero_mul, zero_mul]
    · rw [pderiv_pow, CharP.cast_eq_zero (Polys p) p, zero_mul, zero_mul]
    · rw [map_pow]; exact pow_ne_zero p (hn x)
    · rw [map_pow, map_pow, ← div_pow]; exact congrArg (· ^ p) (he x)
  have hm (x) (hx : x ∈ l) : x ∈ constants p j := by
    have hh : j ∉ (a x).vars ∪ (b x).vars := fun h =>
      hj (mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr hx, h⟩)
    rw [mem_union, not_or] at hh
    exact ⟨a x, b x, pderiv_eq_zero_of_notMem_vars hh.1, pderiv_eq_zero_of_notMem_vars hh.2,
      hn x, he x⟩
  obtain ⟨u, v, hu, hv, hv', he'⟩ := hl _ hs hm (inc p (MvPolynomial.X j))
  rw [div_eq_iff hv', ← map_mul] at he'
  have hu' := congrArg (pderiv j) (inc_injective he')
  rw [hu, pderiv_mul, pderiv_X_self, hv, mul_zero, one_mul, add_zero] at hu'
  exact hv' (by rw [← hu', map_zero])

end CounterexampleField

end TruthMines.Core.FieldTheory.InseparableGeneration
