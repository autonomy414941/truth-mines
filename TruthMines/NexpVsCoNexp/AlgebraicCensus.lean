module

public import TruthMines.NexpVsCoNexp.CensusAdvice
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Census advice against algebraic queries

`CensusAdvice.lean` shows that the census argument needs `card X + 1` advice values when the
oracle is queried at Boolean points.  Here the algorithm may instead query low-degree extensions
of the oracle at arbitrary points, over any family of fields, as in the algebrization framework
of Aaronson and Wigderson (2008).  The advice bound does not change.

The oracle is a Boolean function `A` on the cube together with, for every field `F i` of the
family, a function `g i : (Fin m → F i) → F i` in the span `MQ (F i) m` of products of two
multilinear indicator polynomials (the multiquadratic polynomial functions) that agrees with `A`
on the cube.  A certificate is a finite set of queries, each a field index, a point and the value
found there.

* `exists_protecting_poly`: for query points `Y` and a set `B` of more than `card Y` Boolean
  points, some `w ∈ B` has a multilinear `f` with `f w = 1` vanishing on `Y`.
* `exists_extension_oracle_defeating_advice`: with at most `card X` advice values and at most `q`
  queries per certificate, some extension oracle defeats every advice value once each block has
  more than `q * card Adv` Boolean points.
* `exists_extension_oracle_defeating_prefix_advice`: the case used for an oracle construction.
  Inputs and advice strings have length `a`, blocks are the `2 ^ b` extensions of an input, and
  `q * 2 ^ a < 2 ^ b`.

This treats one arity `m`.  It is an obstruction for a proof route, not a statement about `NEXP`
and `coNEXP`.
-/

@[expose] public section

namespace TruthMines.NexpVsCoNexp

section OneField

variable {F : Type*} [Field F] {m : ℕ}

/-- The Boolean cube of dimension `m`. -/
abbrev Cube (m : ℕ) := Fin m → Bool

/-- A Boolean point as a point of `F ^ m`. -/
def bpt (F : Type*) [Field F] (w : Cube m) : Fin m → F := fun i => if w i then 1 else 0

/-- The multilinear indicator polynomial of the Boolean point `w`. -/
def delta (w : Cube m) (y : Fin m → F) : F := ∏ i, (if w i then y i else 1 - y i)

/-- On the cube, `delta w` is the indicator of `w`. -/
theorem delta_bpt (w v : Cube m) : delta w (bpt F v) = if w = v then 1 else 0 := by
  unfold delta bpt
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun i _ => ?_
    cases hw : w i <;> simp
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
      by_contra hcon
      exact h (funext fun i => by
        by_contra hne
        exact hcon ⟨i, hne⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hw : w i <;> cases hv : v i <;> simp_all

/-- The multilinear extension of `f : Cube m → F`. -/
def mlExt (f : Cube m → F) (y : Fin m → F) : F := ∑ w, f w * delta w y

/-- The multilinear extension agrees with `f` on the cube. -/
theorem mlExt_bpt (f : Cube m → F) (v : Cube m) : mlExt f (bpt F v) = f v := by
  unfold mlExt
  simp [delta_bpt]

/-- The multiquadratic polynomial functions: the span of products of two indicator
polynomials. -/
def MQ (F : Type*) [Field F] (m : ℕ) : Submodule F ((Fin m → F) → F) :=
  Submodule.span F (Set.range fun uv : Cube m × Cube m => fun y => delta uv.1 y * delta uv.2 y)

/-- An indicator polynomial times a multilinear polynomial is multiquadratic. -/
theorem delta_mul_mlExt_mem (w : Cube m) (f : Cube m → F) :
    (fun y => delta w y * mlExt f y) ∈ MQ F m := by
  have h : (fun y => delta w y * mlExt f y) =
      ∑ u, f u • (fun y : Fin m → F => delta w y * delta u y) := by
    funext y
    simp only [mlExt, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun u _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(w, u), rfl⟩)

/-- **Interpolation.**  Given query points `Y` and more than `card Y` Boolean points `B`, some
`w ∈ B` carries a multilinear polynomial that is `1` at `w` and vanishes on `Y`. -/
theorem exists_protecting_poly (Y : Finset (Fin m → F)) (B : Finset (Cube m))
    (hB : Y.card < B.card) :
    ∃ w ∈ B, ∃ f : Cube m → F, f w = 1 ∧ ∀ y ∈ Y, mlExt f y = 0 := by
  classical
  let v : B → (Y → F) := fun w y => delta w.1 y.1
  have hdep : ¬ LinearIndependent F v := by
    intro hli
    have h := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h
    omega
  obtain ⟨g, hsum, w, hw⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨w.1, w.2, fun u => (g w)⁻¹ * Function.extend Subtype.val g 0 u, ?_, fun y hy => ?_⟩
  · show (g w)⁻¹ * Function.extend Subtype.val g 0 w.1 = 1
    rw [Subtype.val_injective.extend_apply]
    exact inv_mul_cancel₀ hw
  · have h1 : ∑ i : B, g i * delta i.1 y = 0 := by
      have := congrFun hsum ⟨y, hy⟩
      simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have h2 : ∑ u : Cube m, Function.extend Subtype.val g 0 u * delta u y =
        ∑ i : B, g i * delta i.1 y := by
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · rw [← Finset.sum_coe_sort B]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Subtype.val_injective.extend_apply]
      · intro u _ hu
        rw [Function.extend_apply' _ _ _ (by
          rintro ⟨i, rfl⟩
          exact hu i.2)]
        simp
    show ∑ u, (g w)⁻¹ * Function.extend Subtype.val g 0 u * delta u y = 0
    calc ∑ u, (g w)⁻¹ * Function.extend Subtype.val g 0 u * delta u y
        = (g w)⁻¹ * ∑ u, Function.extend Subtype.val g 0 u * delta u y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
      _ = 0 := by rw [h2, h1, mul_zero]

end OneField

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] {m : ℕ} {X Adv : Type*}

/-- An algebraic certificate: finitely many queries, each a field index and a point, with the
values found there. -/
abbrev ACert (F : ι → Type*) (m : ℕ) := Finset (Σ i, (Fin m → F i) × F i)

/-- One function on `F i ^ m` for every field of the family. -/
abbrev ExtFamily (F : ι → Type*) (m : ℕ) := ∀ i, (Fin m → F i) → F i

/-- The family `g` answers the queries of `c` as recorded. -/
def ACert.Holds (c : ACert F m) (g : ExtFamily F m) : Prop := ∀ e ∈ c, g e.1 e.2.1 = e.2.2

/-- The algorithm `M` accepts `x` with advice `α` on the extension family `g`. -/
def AAccepts (M : Adv → X → Set (ACert F m)) (α : Adv) (x : X) (g : ExtFamily F m) : Prop :=
  ∃ c ∈ M α x, c.Holds g

/-- Every `g i` is a multiquadratic extension of the Boolean function `A`. -/
def IsExtension (A : Cube m → Bool) (g : ExtFamily F m) : Prop :=
  ∀ i, g i ∈ MQ (F i) m ∧ ∀ w, g i (bpt (F i) w) = if A w then 1 else 0

/-- With advice `α` the algorithm accepts exactly the inputs whose block avoids `A`. -/
def AWorks (blk : Cube m → X) (M : Adv → X → Set (ACert F m)) (α : Adv) (A : Cube m → Bool)
    (g : ExtFamily F m) : Prop :=
  ∀ x, AAccepts M α x g ↔ ∀ w, blk w = x → A w = false

/-- **Census lower bound against algebraic queries.**  Let every certificate consist of at most
`q` queries and let every block have more than `q * card Adv` Boolean points.  With at most
`card X` advice values, some Boolean function with multiquadratic extensions over all fields of
the family makes every advice value fail. -/
theorem exists_extension_oracle_defeating_advice [Fintype X] [Fintype Adv]
    (blk : Cube m → X) (M : Adv → X → Set (ACert F m)) (q : ℕ)
    (hq : ∀ α x, ∀ c ∈ M α x, c.card ≤ q)
    (hbig : ∀ x, ∀ B : Finset (Cube m), (∀ w, w ∈ B ↔ blk w = x) → q * Fintype.card Adv < B.card)
    (hadv : Fintype.card Adv ≤ Fintype.card X) :
    ∃ (A : Cube m → Bool) (g : ExtFamily F m), IsExtension A g ∧ ∀ α, ¬ AWorks blk M α A g := by
  classical
  have hmain := exists_state_defeating_advice
    (Ω := {s : (Cube m → Bool) × ExtFamily F m // IsExtension s.1 s.2})
    (X := X) (Adv := Adv) (fun ω x => ∃ w, blk w = x ∧ ω.1.1 w = true)
    (fun ω α x => AAccepts M α x ω.1.2)
    ⟨(fun _ => false, fun _ => 0), fun i => ⟨(MQ (F i) m).zero_mem, fun _ => by simp⟩⟩
    (fun x h => by
      obtain ⟨w, -, hw⟩ := h
      exact Bool.false_ne_true hw) ?_ hadv
  · obtain ⟨⟨⟨A, g⟩, hext⟩, hω⟩ := hmain
    refine ⟨A, g, hext, fun α hW => hω α fun x => (hW x).trans ?_⟩
    constructor
    · rintro h ⟨w, hwx, hw⟩
      have hw' : A w = true := hw
      rw [h w hwx] at hw'
      exact Bool.false_ne_true hw'
    · intro h w hwx
      by_contra hne
      have hw' : A w = true := by simpa using hne
      exact h ⟨w, hwx, hw'⟩
  · rintro ⟨⟨A, g⟩, hext⟩ x₀ R hx₀ hR hacc
    have hx₀' : ∀ w, blk w = x₀ → A w = false := by
      intro w hwx
      by_contra hne
      have hw' : A w = true := by simpa using hne
      exact hx₀ ⟨w, hwx, hw'⟩
    have hacc' : ∀ r ∈ R, ∃ c ∈ M r.1 r.2, c.Holds g := hacc
    have hext' : ∀ i, g i ∈ MQ (F i) m ∧ ∀ w, g i (bpt (F i) w) = if A w then 1 else 0 := hext
    choose! c hcM hcH using hacc'
    -- all queries of the protected certificates
    let C : ACert F m := R.biUnion c
    have hC : C.card ≤ q * Fintype.card Adv := by
      calc C.card ≤ ∑ r ∈ R, (c r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ R, q := Finset.sum_le_sum fun r hr => hq _ _ _ (hcM r hr)
        _ = R.card * q := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
        _ ≤ Fintype.card Adv * q := Nat.mul_le_mul_right q hR
        _ = q * Fintype.card Adv := Nat.mul_comm _ _
    -- the query points in field `i`
    let pt : ∀ i, (Σ j, (Fin m → F j) × F j) → (Fin m → F i) := fun i e =>
      if h : e.1 = i then h ▸ e.2.1 else 0
    let Y : ∀ i, Finset (Fin m → F i) := fun i => (C.filter fun e => e.1 = i).image (pt i)
    have hYmem : ∀ e ∈ C, e.2.1 ∈ Y e.1 := fun e he =>
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, by simp [pt]⟩
    let B : Finset (Cube m) := Finset.univ.filter fun w => blk w = x₀
    have hBmem : ∀ w, w ∈ B ↔ blk w = x₀ := fun w => by simp [B]
    let Bad : ∀ i, Finset (Cube m) := fun i =>
      B.filter fun w => ¬ ∃ f : Cube m → F i, f w = 1 ∧ ∀ y ∈ Y i, mlExt f y = 0
    have hBad : ∀ i, (Bad i).card ≤ (Y i).card := by
      intro i
      by_contra hlt
      obtain ⟨w, hw, f, hfw, hfY⟩ := exists_protecting_poly (Y i) (Bad i) (not_le.mp hlt)
      exact (Finset.mem_filter.mp hw).2 ⟨f, hfw, hfY⟩
    let I : Finset ι := C.image Sigma.fst
    have hunion : (I.biUnion Bad).card < B.card := by
      calc (I.biUnion Bad).card ≤ ∑ i ∈ I, (Bad i).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ I, (C.filter fun e => e.1 = i).card := Finset.sum_le_sum fun i _ =>
            le_trans (hBad i) Finset.card_image_le
        _ = C.card := (Finset.card_eq_sum_card_image Sigma.fst C).symm
        _ ≤ q * Fintype.card Adv := hC
        _ < B.card := hbig x₀ B hBmem
    obtain ⟨w, hwB, hwBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
    have hwx : blk w = x₀ := (hBmem w).mp hwB
    have hAw : A w = false := hx₀' w hwx
    have hgood : ∀ i, ∃ f : Cube m → F i, f w = 1 ∧ ∀ y ∈ Y i, mlExt f y = 0 := by
      intro i
      by_cases hi : i ∈ I
      · by_contra hno
        exact hwBad (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hwB, hno⟩⟩)
      · refine ⟨fun _ => 1, rfl, fun y hy => ?_⟩
        obtain ⟨e, he, -⟩ := Finset.mem_image.mp hy
        obtain ⟨heC, hei⟩ := Finset.mem_filter.mp he
        exact (hi (Finset.mem_image.mpr ⟨e, heC, hei⟩)).elim
    choose f hfw hfY using hgood
    let p : ExtFamily F m := fun i y => delta w y * mlExt (f i) y
    have hp_bool : ∀ i (v : Cube m), p i (bpt (F i) v) = if w = v then 1 else 0 := by
      intro i v
      show delta w (bpt (F i) v) * mlExt (f i) (bpt (F i) v) = _
      rw [delta_bpt, mlExt_bpt]
      split_ifs with h
      · subst h
        rw [hfw, mul_one]
      · rw [zero_mul]
    let A' : Cube m → Bool := Function.update A w true
    have hA'w : A' w = true := Function.update_self ..
    have hA'ne : ∀ v, v ≠ w → A' v = A v := fun v hv => Function.update_of_ne hv ..
    have hext'' : IsExtension A' (g + p) := by
      intro i
      refine ⟨(MQ (F i) m).add_mem (hext' i).1 (delta_mul_mlExt_mem w (f i)), fun v => ?_⟩
      show g i (bpt (F i) v) + p i (bpt (F i) v) = _
      rw [(hext' i).2 v, hp_bool i v]
      by_cases h : w = v
      · subst h
        simp [hAw, hA'w]
      · rw [hA'ne v (Ne.symm h)]
        simp [h]
    have hne : ∀ x, (∃ v, blk v = x ∧ A' v = true) ↔ (∃ v, blk v = x ∧ A v = true) ∨ x = x₀ := by
      intro x
      constructor
      · rintro ⟨v, hvx, hv⟩
        by_cases h : v = w
        · subst h
          exact Or.inr (hvx.symm.trans hwx)
        · rw [hA'ne v h] at hv
          exact Or.inl ⟨v, hvx, hv⟩
      · rintro (⟨v, hvx, hv⟩ | rfl)
        · have h : v ≠ w := fun h => by
            rw [h, hAw] at hv
            exact Bool.false_ne_true hv
          exact ⟨v, hvx, by rw [hA'ne v h]; exact hv⟩
        · exact ⟨w, hwx, hA'w⟩
    have hkeep : ∀ r ∈ R, AAccepts M r.1 r.2 (g + p) := by
      intro r hr
      refine ⟨c r, hcM r hr, fun e he => ?_⟩
      have heY : e.2.1 ∈ Y e.1 := hYmem e (Finset.mem_biUnion.mpr ⟨r, hr, he⟩)
      show g e.1 e.2.1 + delta w e.2.1 * mlExt (f e.1) e.2.1 = e.2.2
      rw [hfY e.1 e.2.1 heY, mul_zero, add_zero]
      exact hcH r hr e he
    exact ⟨⟨(A', g + p), hext''⟩, hne, hkeep⟩

/-- The Boolean points of `{0,1}^(a+b)` with a given prefix of length `a` number `2 ^ b`. -/
theorem card_prefix_block (a b : ℕ) (x : Cube a) (B : Finset (Cube (a + b)))
    (hB : ∀ w, w ∈ B ↔ (fun i => w (Fin.castAdd b i)) = x) : B.card = 2 ^ b := by
  classical
  have hB' : B = Finset.univ.image fun y : Cube b => Fin.append x y := by
    ext w
    rw [hB, Finset.mem_image]
    constructor
    · rintro rfl
      exact ⟨fun j => w (Fin.natAdd a j), Finset.mem_univ _, Fin.append_castAdd_natAdd⟩
    · rintro ⟨y, -, rfl⟩
      funext i
      exact Fin.append_left x y i
  have hinj : Function.Injective fun y : Cube b => Fin.append x y := by
    intro y y' h
    funext j
    have := congrFun h (Fin.natAdd a j)
    simpa [Fin.append_right] using this
  rw [hB', Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp

/-- **Prefix blocks.**  Inputs and advice strings are both the Boolean strings of length `a`, and
the block of `x` is the set of its `2 ^ b` extensions to length `a + b`.  If certificates have at
most `q` queries and `q * 2 ^ a < 2 ^ b`, then some Boolean function on `{0,1}^(a+b)` with
multiquadratic extensions over all fields of the family defeats every advice string. -/
theorem exists_extension_oracle_defeating_prefix_advice (a b q : ℕ) (hqb : q * 2 ^ a < 2 ^ b)
    (M : Cube a → Cube a → Set (ACert F (a + b))) (hq : ∀ α x, ∀ c ∈ M α x, c.card ≤ q) :
    ∃ (A : Cube (a + b) → Bool) (g : ExtFamily F (a + b)), IsExtension A g ∧
      ∀ α, ¬ AWorks (fun w i => w (Fin.castAdd b i)) M α A g := by
  refine exists_extension_oracle_defeating_advice _ M q hq (fun x B hB => ?_) le_rfl
  rw [card_prefix_block a b x B hB]
  have hcard : Fintype.card (Cube a) = 2 ^ a := by simp
  rw [hcard]
  exact hqb

end TruthMines.NexpVsCoNexp
