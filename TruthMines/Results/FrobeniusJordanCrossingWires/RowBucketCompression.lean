/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FrobeniusJordanCrossingWires.GridRectangleDecoupling
public import TruthMines.Results.FrobeniusJordanCrossingWires.PermutationConcentration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Row-Bucket Mod-`2` Clique Compressor with Zero-Padded Wire Encoding

Given a row permutation `π : Equiv.Perm (Fin g)` (`g = k * b`, `N = g ^ 2`), a row-cut
factorization `A x y u v = ∑_{z : Fin L_w → ZMod 2} FA₁ x y z * FA₂ u v z`, and inter-bucket bit
budget `bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ w'` for all `s ≠ t : Fin k`, this module
constructs:
- the balanced site ownership map `rowOwner hb1 hg hN π : Fin N → Fin k` (fiber size `k * b ^ 2`);
- the compressed width-`w'` `k`-clique `rowCompress ... K : PartyClique k w'` whose mod-`2` value
  equals `rectBranchValue hN A C K χ` and whose `s`-th site function depends solely on `K.siteFn o`
  for `rowOwner hb1 hg hN π o = s`.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 512

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

/-! ## Generic Fiberwise Product, Function Splitting, and Zero-Padded Wire Bijections -/

/-- Instance-polymorphic `Fintype.sum_equiv` wrapper avoiding `whnf` comparison of `Fintype`
instances. -/
private lemma sum_equiv_any {α β M : Type*} [AddCommMonoid M]
    (instα : Fintype α) (instβ : Fintype β) (e : α ≃ β)
    (f : α → M) (g : β → M) (h : ∀ a : α, f a = g (e a)) :
    @Finset.sum α M _ (@Finset.univ α instα) f =
      @Finset.sum β M _ (@Finset.univ β instβ) g :=
  @Fintype.sum_equiv α β M instα instβ _ e f g h

/-- Fiberwise currying equivalence `((x : α) → γ) ≃ ((b : β) → ({x : α // p x = b} → γ))` with
definitional `left_inv = rfl` and `toFun f b x = f x.1`. -/
private def piFiberEquiv {α β γ : Type*} (p : α → β) :
    (α → γ) ≃ (∀ b : β, {x : α // p x = b} → γ) where
  toFun f b x := f x.1
  invFun g x := g (p x) ⟨x, rfl⟩
  left_inv _ := rfl
  right_inv g := by
    funext b ⟨x, hx⟩
    subst hx
    rfl

private def piProdEquiv {α : Type*} {β γ : α → Type*} :
    ((a : α) → β a) × ((a : α) → γ a) ≃ ((a : α) → β a × γ a) where
  toFun p a := (p.1 a, p.2 a)
  invFun f := (fun a => (f a).1, fun a => (f a).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splitting a function space `α → γ` along a decidable predicate `P : α → Prop`. -/
private def subtypeSplitEquiv {α : Type*} (P : α → Prop) [DecidablePred P] (γ : Type*) :
    (α → γ) ≃ ({x : α // P x} → γ) × ({x : α // ¬ P x} → γ) where
  toFun f := (fun x => f x.1, fun x => f x.1)
  invFun p x := if h : P x then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩
  left_inv f := by
    funext x
    dsimp only
    by_cases h : P x <;> simp [h]
  right_inv := fun ⟨f₁, f₂⟩ => by
    apply Prod.ext
    · funext ⟨x, hx⟩; dsimp only; simp [hx]
    · funext ⟨x, hx⟩; dsimp only; simp [hx]

/-- Fiberwise product decomposition `∏ b : β, ∏ x : {x : α // p x = b}, f x.1 = ∏ x : α, f x`. -/
private lemma prod_fiberwise_univ {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommMonoid M] (p : α → β) (f : α → M) :
    (∏ b : β, ∏ x : {x : α // p x = b}, f x.1) = ∏ x : α, f x := by
  have hsub : ∀ b : β,
      (∏ x : {x : α // p x = b}, f x.1) =
        ∏ x ∈ (Finset.univ : Finset α).filter (fun x => p x = b), f x := by
    intro b
    exact (Finset.prod_subtype _ (fun _ => Finset.mem_filter_univ _) f).symm
  simp_rw [hsub]
  exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f

private lemma prod_fiberwise_any {α β M : Type*} [DecidableEq α] [DecidableEq β] [CommMonoid M]
    (instβ : Fintype β) (p : α → β) (instFib : ∀ b : β, Fintype {x : α // p x = b})
    (instα : Fintype α) (g : ∀ b : β, {x : α // p x = b} → M) (f : α → M)
    (hg : ∀ (b : β) (x : {x : α // p x = b}), g b x = f x.1) :
    @Finset.prod β M _ (@Finset.univ β instβ)
      (fun b => @Finset.prod {x : α // p x = b} M _ (@Finset.univ _ (instFib b)) (g b)) =
    @Finset.prod α M _ (@Finset.univ α instα) f := by
  have h := @prod_fiberwise_univ α β M instα instβ _ _ _ p f
  have hcongr :
      @Finset.prod β M _ (@Finset.univ β instβ)
        (fun b => @Finset.prod {x : α // p x = b} M _ (@Finset.univ _ (instFib b)) (g b)) =
      @Finset.prod β M _ (@Finset.univ β instβ)
        (fun b => @Finset.prod {x : α // p x = b} M _
          (@Finset.univ _ (@Subtype.fintype α (fun x => p x = b) _ instα))
          (fun (x : {x : α // p x = b}) => f x.1)) := by
    refine Finset.prod_congr rfl fun b _ => ?_
    have hu : @Finset.univ {x : α // p x = b} (instFib b) =
        @Finset.univ {x : α // p x = b} (@Subtype.fintype α (fun x => p x = b) _ instα) :=
      congrArg (@Finset.univ _) (Subsingleton.elim _ _)
    rw [hu]
    exact Finset.prod_congr rfl fun x _ => hg b x
  exact hcongr.trans h

private lemma sum_prod_any {ι κ M : Type*} [DecidableEq ι] [instκ : Fintype κ] [CommSemiring M]
    (instPi : Fintype (ι → κ)) (instι : Fintype ι)
    (φ : ι → κ → M) :
    @Finset.sum (ι → κ) M _ (@Finset.univ (ι → κ) instPi)
      (fun f => @Finset.prod ι M _ (@Finset.univ ι instι) (fun r => φ r (f r))) =
    @Finset.prod ι M _ (@Finset.univ ι instι)
      (fun r => @Finset.sum κ M _ (@Finset.univ κ instκ) (fun y => φ r y)) := by
  have h :
      @Finset.sum (ι → κ) M _
        (@Finset.univ (ι → κ) (@Pi.instFintype ι (fun _ => κ) _ instι (fun _ => instκ)))
        (fun f => @Finset.prod ι M _ (@Finset.univ ι instι) (fun r => φ r (f r))) =
      @Finset.prod ι M _ (@Finset.univ ι instι)
        (fun r => @Finset.sum κ M _ (@Finset.univ κ instκ) (fun y => φ r y)) := by
    let _ : Fintype ι := instι
    exact (Fintype.prod_sum φ).symm
  have hc : @Finset.univ (ι → κ) instPi =
      @Finset.univ (ι → κ) (@Pi.instFintype ι (fun _ => κ) _ instι (fun _ => instκ)) :=
    congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [hc]
  exact h

/-- Splitting a `Fintype` product along a decidable predicate `P : α → Prop`. -/
private lemma prod_subtype_mul_compl {α M : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] [CommMonoid M] (f : α → M) :
    (∏ x : {x : α // P x}, f x.1) * (∏ x : {x : α // ¬ P x}, f x.1) = ∏ x : α, f x := by
  have h1 : (∏ x : {x : α // P x}, f x.1) =
      ∏ x ∈ (Finset.univ : Finset α).filter P, f x :=
    (Finset.prod_subtype _ (fun _ => Finset.mem_filter_univ _) f).symm
  have h2 : (∏ x : {x : α // ¬ P x}, f x.1) =
      ∏ x ∈ (Finset.univ : Finset α).filter (fun x => ¬ P x), f x :=
    (Finset.prod_subtype _ (fun _ => Finset.mem_filter_univ _) f).symm
  rw [h1, h2]
  exact Finset.prod_filter_mul_prod_filter_not Finset.univ P f

/-- Zero-padding predicate on `Fin w' → ZMod 2` outside `Set.range emb` (independent of any
`Fintype ι` instance so typechecking never unfolds `Fintype ι`). -/
private def isZeroOutside {ι : Type*} {w' : ℕ} (emb : ι ↪ Fin w')
    (f : Fin w' → ZMod 2) : Prop :=
  ∀ idx : Fin w', (∀ c : ι, emb c ≠ idx) → f idx = 0

open Classical in
private noncomputable def extendZeroEmb {ι : Type*} {w' : ℕ}
    (emb : ι ↪ Fin w') (m : ι → ZMod 2) : Fin w' → ZMod 2 :=
  fun idx =>
    if h : ∃ c : ι, emb c = idx then
      m (Classical.choose h)
    else 0

private lemma extendZeroEmb_comp {ι : Type*} {w' : ℕ}
    (emb : ι ↪ Fin w') (m : ι → ZMod 2) (c : ι) :
    extendZeroEmb emb m (emb c) = m c := by
  classical
  unfold extendZeroEmb
  have hex : ∃ c' : ι, emb c' = emb c := ⟨c, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [emb.injective (Classical.choose_spec hex)]

open Classical in
private noncomputable def validPaddedFinset {ι : Type*} {w' : ℕ} (emb : ι ↪ Fin w') :
    Finset (Fin w' → ZMod 2) :=
  Finset.univ.filter (isZeroOutside emb)

private noncomputable def paddedStringsEquiv {ι : Type*} {w' : ℕ}
    (emb : ι ↪ Fin w') :
    (ι → ZMod 2) ≃
      {f : Fin w' → ZMod 2 // f ∈ validPaddedFinset emb} where
  toFun m :=
    ⟨extendZeroEmb emb m, by
      classical
      unfold validPaddedFinset
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun idx hnot => ?_⟩
      unfold extendZeroEmb
      have hne : ¬ ∃ c : ι, emb c = idx := fun ⟨c, hc⟩ => hnot c hc
      exact dite_eq_right_of_eq_false (eq_false hne)⟩
  invFun f c := f.1 (emb c)
  left_inv m := by
    funext c
    exact extendZeroEmb_comp emb m c
  right_inv f := by
    classical
    apply Subtype.ext
    funext idx
    change extendZeroEmb emb (fun c => f.1 (emb c)) idx = f.1 idx
    unfold extendZeroEmb
    by_cases h : ∃ c : ι, emb c = idx
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      dsimp only
      rw [Classical.choose_spec h]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hf : isZeroOutside emb f.1 := by
        have hm := f.2
        unfold validPaddedFinset at hm
        exact (Finset.mem_filter.mp hm).2
      exact (hf idx (fun c hc => h ⟨c, hc⟩)).symm

/-! ## Row-Bucket Indexing, `rowOwner`, and Balanced Partition Proof -/

/-- Canonical slot bijection `Fin k × Fin b ≃ Fin g` (`g = k * b`, `b ≥ 1`) sending `(s, u)` to
`s * b + u` so it matches `bucketPairCost` definitionally. -/
@[expose] def bucketSlotEquiv {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) :
    Fin k × Fin b ≃ Fin g where
  toFun p := ⟨p.1.1 * b + p.2.1, bucket_slot_lt hg p.1 p.2.2⟩
  invFun idx :=
    (⟨idx.1 / b, by
        have hlt : idx.1 < b * k := by rw [mul_comm, ← hg]; exact idx.2
        exact Nat.div_lt_of_lt_mul hlt⟩,
     ⟨idx.1 % b, Nat.mod_lt idx.1 (by omega)⟩)
  left_inv := fun ⟨s, u⟩ => by
    have hb0 : 0 < b := by omega
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [mul_comm s.1 b, Nat.mul_add_div hb0, Nat.div_eq_of_lt u.2, add_zero]
    · apply Fin.ext
      dsimp only
      rw [mul_comm s.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
  right_inv idx := by
    apply Fin.ext
    dsimp only
    rw [mul_comm (idx.1 / b) b, Nat.div_add_mod]

@[expose] def rowBucket {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) (r : Fin g) : Fin k :=
  ((bucketSlotEquiv hb1 hg).symm (π.symm r)).1

@[expose] def rowSlot {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) (r : Fin g) : Fin b :=
  ((bucketSlotEquiv hb1 hg).symm (π.symm r)).2

lemma pi_bucketSlot_rowBucket_rowSlot {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) (r : Fin g) :
    π (bucketSlotEquiv hb1 hg (rowBucket hb1 hg π r, rowSlot hb1 hg π r)) = r := by
  dsimp [rowBucket, rowSlot]
  rw [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp] lemma rowBucket_pi_slot {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) (s : Fin k) (u : Fin b) :
    rowBucket hb1 hg π (π (bucketSlotEquiv hb1 hg (s, u))) = s := by
  dsimp [rowBucket]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] lemma rowSlot_pi_slot {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) (s : Fin k) (u : Fin b) :
    rowSlot hb1 hg π (π (bucketSlotEquiv hb1 hg (s, u))) = u := by
  dsimp [rowSlot]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Balanced `k`-site ownership map `o ↦ rowBucket (rowOf o)` of fiber size `b * g = k * b ^ 2`. -/
@[expose] def rowOwner {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (π : Equiv.Perm (Fin g)) (o : Fin N) : Fin k :=
  rowBucket hb1 hg π (rowOf hN o)

lemma isBalancedPartition_rowOwner {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (hN : N = g ^ 2) (π : Equiv.Perm (Fin g)) :
    IsBalancedPartition (k * b ^ 2) (rowOwner hb1 hg hN π) := by
  intro s
  let Fib := {o : Fin N // o ∈ (Finset.univ : Finset (Fin N)).filter
    (fun o => rowOwner hb1 hg hN π o = s)}
  let e : Fin b × Fin g ≃ Fib :=
    { toFun := fun ⟨u, c⟩ =>
        ⟨ofGrid hN (π (bucketSlotEquiv hb1 hg (s, u))) c,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           dsimp [rowOwner]
           rw [rowOf_ofGrid, rowBucket_pi_slot]⟩⟩
      invFun := fun ⟨o, _ho⟩ =>
        (rowSlot hb1 hg π (rowOf hN o), colOf hN o)
      left_inv := fun ⟨u, c⟩ => by
        dsimp only
        rw [rowOf_ofGrid, colOf_ofGrid, rowSlot_pi_slot]
      right_inv := fun ⟨o, ho⟩ => by
        apply Subtype.ext
        dsimp only
        have hs : rowBucket hb1 hg π (rowOf hN o) = s := (Finset.mem_filter.mp ho).2
        rw [← hs, pi_bucketSlot_rowBucket_rowSlot, ofGrid_rowOf_colOf] }
  have hcard : Fintype.card (Fin b × Fin g) = Fintype.card Fib := Fintype.card_congr e
  rw [Fintype.card_coe] at hcard
  rw [← hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hg]
  ring

lemma isBalancedPartition_comp_perm {N k : ℕ} {s : ℕ} {P : Fin N → Fin k}
    (hP : IsBalancedPartition s P) (σ : Equiv.Perm (Fin N)) :
    IsBalancedPartition s (fun o => P (σ o)) := by
  intro r
  have hEq : ((Finset.univ : Finset (Fin N)).filter (fun v => P (σ v) = r)) =
      ((Finset.univ : Finset (Fin N)).filter (fun v => P v = r)).map σ.symm.toEmbedding := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm]
  rw [hEq, Finset.card_map]
  exact hP r

/-! ## Row-Cost Kernel and Cached Finite Message Subtypes -/

/-- Off-diagonal row-pair bit-cost kernel `κ(r₁, r₂)` governing row-bucket clique compression. -/
@[expose] def rowCostKernel {g : ℕ} (L_w w : ℕ) (χ : RectChoice g) (r₁ r₂ : Fin g) : ℝ :=
  if h : r₁ = r₂ then 0
  else
    ((g * w + ∑ e_c : CliqueEdge g,
      (if χ (mkCliqueEdge r₁ r₂ h, e_c) = false then L_w else 2 * w) : ℕ) : ℝ)

private abbrev rectTopRow {g : ℕ} (rect : CliqueEdge g × CliqueEdge g) : Fin g :=
  rect.1.1.1

private abbrev rectBotRow {g : ℕ} (rect : CliqueEdge g × CliqueEdge g) : Fin g :=
  rect.1.1.2

private abbrev IntraAlignedAll {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (π : Equiv.Perm (Fin g)) : Type :=
  {e : AlignedEdge hN //
    rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2}

private abbrev InterAlignedAll {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (π : Equiv.Perm (Fin g)) : Type :=
  {e : AlignedEdge hN //
    ¬ (rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)}

private def interAlignedEdge {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (π : Equiv.Perm (Fin g)) (e : InterAlignedAll hb1 hg hN π) : CliqueEdge k :=
  mkCliqueEdge (rowOwner hb1 hg hN π e.1.1.1.1) (rowOwner hb1 hg hN π e.1.1.1.2) e.2

private abbrev IntraRectAll {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) : Type :=
  {rect : CliqueEdge g × CliqueEdge g //
    rowBucket hb1 hg π (rectTopRow rect) = rowBucket hb1 hg π (rectBotRow rect)}

private abbrev InterRectAll {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) : Type :=
  {rect : CliqueEdge g × CliqueEdge g //
    ¬ (rowBucket hb1 hg π (rectTopRow rect) = rowBucket hb1 hg π (rectBotRow rect))}

private abbrev InterARectAll {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g)) : Type :=
  {rect : InterRectAll hb1 hg π // χ rect.1 = false}

private abbrev InterCRectAll {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g)) : Type :=
  {rect : InterRectAll hb1 hg π // ¬ (χ rect.1 = false)}

private abbrev LocalHRDom {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) (s : Fin k) : Type :=
  {hr : HalfRect g // rowBucket hb1 hg π (halfRectRow hr) = s}

private def interARectEdge {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (rect : InterARectAll hb1 hg χ π) : CliqueEdge k :=
  mkCliqueEdge (rowBucket hb1 hg π (rectTopRow rect.1.1))
    (rowBucket hb1 hg π (rectBotRow rect.1.1)) rect.1.2

private def interCRectEdge {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (rect : InterCRectAll hb1 hg χ π) : CliqueEdge k :=
  mkCliqueEdge (rowBucket hb1 hg π (rectTopRow rect.1.1))
    (rowBucket hb1 hg π (rectBotRow rect.1.1)) rect.1.2

/-- Exact finite bit-index type of all inter-bucket messages crossing `e_k : CliqueEdge k`. -/
private abbrev CrossBitIdx {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g)) (e_k : CliqueEdge k) : Type :=
  ({e : InterAlignedAll hb1 hg hN π // interAlignedEdge hb1 hg hN π e = e_k} × Fin w) ⊕
    (({rect : InterARectAll hb1 hg χ π // interARectEdge hb1 hg χ π rect = e_k} × Fin L_w) ⊕
     ({rect : InterCRectAll hb1 hg χ π // interCRectEdge hb1 hg χ π rect = e_k} ×
       (Bool × Fin w)))

/-- Currying equivalence between `CrossBitIdx ... e_k → ZMod 2` and the triple of typed inter-bucket
message tables on `e_k`. -/
private def crossMsgEquiv {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g)) (e_k : CliqueEdge k) :
    (CrossBitIdx hb1 hg hN L_w w χ π e_k → ZMod 2) ≃
      (({e : InterAlignedAll hb1 hg hN π // interAlignedEdge hb1 hg hN π e = e_k} →
          (Fin w → ZMod 2)) ×
       (({rect : InterARectAll hb1 hg χ π // interARectEdge hb1 hg χ π rect = e_k} →
          (Fin L_w → ZMod 2)) ×
        ({rect : InterCRectAll hb1 hg χ π // interCRectEdge hb1 hg χ π rect = e_k} →
          ((Fin w → ZMod 2) × (Fin w → ZMod 2))))) where
  toFun m :=
    (fun e i => m (Sum.inl (e, i)),
     (fun r i => m (Sum.inr (Sum.inl (r, i))),
      fun r => (fun i => m (Sum.inr (Sum.inr (r, (false, i)))),
                fun i => m (Sum.inr (Sum.inr (r, (true, i)))))))
  invFun t c :=
    match c with
    | Sum.inl (e, i) => t.1 e i
    | Sum.inr (Sum.inl (r, i)) => t.2.1 r i
    | Sum.inr (Sum.inr (r, (false, i))) => (t.2.2 r).1 i
    | Sum.inr (Sum.inr (r, (true, i))) => (t.2.2 r).2 i
  left_inv m := by
    funext c
    rcases c with ⟨e, i⟩ | (⟨r, i⟩ | ⟨r, b_bit, i⟩)
    · rfl
    · rfl
    · cases b_bit <;> rfl
  right_inv _ := rfl

private lemma slot_row_ne {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) (e_k : CliqueEdge k) (u v : Fin b) :
    π (bucketSlotEquiv hb1 hg (e_k.1.1, u)) ≠ π (bucketSlotEquiv hb1 hg (e_k.1.2, v)) := by
  intro hEq
  have := congrArg (rowBucket hb1 hg π) hEq
  rw [rowBucket_pi_slot, rowBucket_pi_slot] at this
  exact (ne_of_lt e_k.2) this

private lemma card_interAligned_fiber {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (hN : N = g ^ 2) (π : Equiv.Perm (Fin g)) (e_k : CliqueEdge k) :
    Fintype.card {e : InterAlignedAll hb1 hg hN π // interAlignedEdge hb1 hg hN π e = e_k} =
      b * b * g := by
  let s := e_k.1.1
  let t := e_k.1.2
  have hst : s ≠ t := ne_of_lt e_k.2
  let row_s (u : Fin b) : Fin g := π (bucketSlotEquiv hb1 hg (s, u))
  let row_t (v : Fin b) : Fin g := π (bucketSlotEquiv hb1 hg (t, v))
  let Fib := {e : InterAlignedAll hb1 hg hN π // interAlignedEdge hb1 hg hN π e = e_k}
  let eqv : (Fin b × Fin b) × Fin g ≃ Fib :=
    { toFun := fun ⟨⟨u, v⟩, c⟩ =>
        let o₁ := ofGrid hN (row_s u) c
        let o₂ := ofGrid hN (row_t v) c
        have ho_ne : o₁ ≠ o₂ := fun h =>
          slot_row_ne hb1 hg π e_k u v (by
            have hr := congrArg (rowOf hN) h
            simpa only [o₁, o₂, rowOf_ofGrid] using hr)
        have hal : IsAlignedEdge hN (mkCliqueEdge o₁ o₂ ho_ne) :=
          (isAlignedEdge_mk hN ho_ne).mpr (Or.inr (by simp [o₁, o₂]))
        have how1 : rowOwner hb1 hg hN π o₁ = s := by
          dsimp [rowOwner, o₁, row_s]; rw [rowOf_ofGrid, rowBucket_pi_slot]
        have how2 : rowOwner hb1 hg hN π o₂ = t := by
          dsimp [rowOwner, o₂, row_t]; rw [rowOf_ofGrid, rowBucket_pi_slot]
        have how_ne : rowOwner hb1 hg hN π (mkCliqueEdge o₁ o₂ ho_ne).1.1 ≠
            rowOwner hb1 hg hN π (mkCliqueEdge o₁ o₂ ho_ne).1.2 := by
          rcases mkCliqueEdge_endpoints ho_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, how1, how2]; exact hst
          · rw [h1, h2, how1, how2]; exact hst.symm
        ⟨⟨⟨mkCliqueEdge o₁ o₂ ho_ne, hal⟩, how_ne⟩, by
          unfold interAlignedEdge
          dsimp only
          rcases mkCliqueEdge_endpoints ho_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp_rw [h1, h2, how1, how2]
            exact mkCliqueEdge_self e_k
          · simp_rw [h1, h2, how1, how2]
            rw [mkCliqueEdge_symm]
            exact mkCliqueEdge_self e_k⟩
      invFun := fun ⟨⟨⟨edge, _hal⟩, _how_ne⟩, _hek⟩ =>
        let c := colOf hN edge.1.1
        if rowOwner hb1 hg hN π edge.1.1 = s then
          ((rowSlot hb1 hg π (rowOf hN edge.1.1), rowSlot hb1 hg π (rowOf hN edge.1.2)), c)
        else
          ((rowSlot hb1 hg π (rowOf hN edge.1.2), rowSlot hb1 hg π (rowOf hN edge.1.1)), c)
      left_inv := fun ⟨⟨u, v⟩, c⟩ => by
        dsimp only
        have ho_ne : ofGrid hN (row_s u) c ≠ ofGrid hN (row_t v) c := fun h =>
          slot_row_ne hb1 hg π e_k u v (by
            have hr := congrArg (rowOf hN) h
            simpa only [rowOf_ofGrid] using hr)
        rcases mkCliqueEdge_endpoints ho_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          have how1 : rowOwner hb1 hg hN π (ofGrid hN (row_s u) c) = s := by
            dsimp [rowOwner, row_s]; rw [rowOf_ofGrid, rowBucket_pi_slot]
          simp [how1, row_s, row_t]
        · rw [h1, h2]
          have how2 : rowOwner hb1 hg hN π (ofGrid hN (row_t v) c) ≠ s := by
            dsimp [rowOwner, row_t]; rw [rowOf_ofGrid, rowBucket_pi_slot]; exact hst.symm
          have hc : colOf hN (ofGrid hN (row_t v) c) = c := colOf_ofGrid hN (row_t v) c
          simp [how2, row_s, row_t, hc]
      right_inv := fun ⟨⟨⟨edge, hal⟩, how_ne⟩, hek⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        have hr_ne : rowOf hN edge.1.1 ≠ rowOf hN edge.1.2 :=
          fun hr => how_ne (by dsimp [rowOwner]; rw [hr])
        have hc_eq : colOf hN edge.1.1 = colOf hN edge.1.2 :=
          hal.resolve_left hr_ne
        have hek' : mkCliqueEdge (rowOwner hb1 hg hN π edge.1.1)
            (rowOwner hb1 hg hN π edge.1.2) how_ne = mkCliqueEdge s t hst := by
          rw [mkCliqueEdge_self e_k]; exact hek
        rcases (mkCliqueEdge_eq_iff how_ne hst).mp hek' with ⟨hs1, ht2⟩ | ⟨ht1, hs2⟩
        · simp only [hs1, ↓reduceIte]
          refine Eq.trans ?_ (mkCliqueEdge_self edge)
          rw [mkCliqueEdge_eq_iff]
          refine Or.inl ⟨?_, ?_⟩
          · dsimp only [row_s]
            rw [← hs1]; dsimp [rowOwner]
            rw [pi_bucketSlot_rowBucket_rowSlot, ofGrid_rowOf_colOf]
          · dsimp only [row_t]
            rw [hc_eq, ← ht2]; dsimp [rowOwner]
            rw [pi_bucketSlot_rowBucket_rowSlot, ofGrid_rowOf_colOf]
        · have hns1 : rowOwner hb1 hg hN π edge.1.1 ≠ s := by rw [ht1]; exact hst.symm
          simp only [hns1, ↓reduceIte]
          refine Eq.trans ?_ (mkCliqueEdge_self edge)
          rw [mkCliqueEdge_eq_iff]
          refine Or.inr ⟨?_, ?_⟩
          · dsimp only [row_s]
            rw [hc_eq, ← hs2]; dsimp [rowOwner]
            rw [pi_bucketSlot_rowBucket_rowSlot, ofGrid_rowOf_colOf]
          · dsimp only [row_t]
            rw [← ht1]; dsimp [rowOwner]
            rw [pi_bucketSlot_rowBucket_rowSlot, ofGrid_rowOf_colOf] }
  have hc := (Fintype.card_congr eqv).symm
  rw [hc, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Term-mode equivalence `(Fin b × Fin b) × CliqueEdge g ≃ {rect : InterRectAll // edge = e_k}`. -/
private def interRectFiberEquiv {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (π : Equiv.Perm (Fin g)) (e_k : CliqueEdge k) :
    (Fin b × Fin b) × CliqueEdge g ≃
      {rect : InterRectAll hb1 hg π //
        mkCliqueEdge (rowBucket hb1 hg π (rectTopRow rect.1))
          (rowBucket hb1 hg π (rectBotRow rect.1)) rect.2 = e_k} where
  toFun p :=
    ⟨⟨(mkCliqueEdge
        (π (bucketSlotEquiv hb1 hg (e_k.1.1, p.1.1)))
        (π (bucketSlotEquiv hb1 hg (e_k.1.2, p.1.2)))
        (slot_row_ne hb1 hg π e_k p.1.1 p.1.2), p.2),
      by
        have hrb1 : rowBucket hb1 hg π (π (bucketSlotEquiv hb1 hg (e_k.1.1, p.1.1))) = e_k.1.1 :=
          rowBucket_pi_slot hb1 hg π e_k.1.1 p.1.1
        have hrb2 : rowBucket hb1 hg π (π (bucketSlotEquiv hb1 hg (e_k.1.2, p.1.2))) = e_k.1.2 :=
          rowBucket_pi_slot hb1 hg π e_k.1.2 p.1.2
        dsimp only [rectTopRow, rectBotRow]
        rcases mkCliqueEdge_endpoints (slot_row_ne hb1 hg π e_k p.1.1 p.1.2) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hrb1, hrb2]; exact ne_of_lt e_k.2
        · rw [h1, h2, hrb1, hrb2]; exact (ne_of_lt e_k.2).symm⟩,
     by
      have hrb1 : rowBucket hb1 hg π (π (bucketSlotEquiv hb1 hg (e_k.1.1, p.1.1))) = e_k.1.1 :=
        rowBucket_pi_slot hb1 hg π e_k.1.1 p.1.1
      have hrb2 : rowBucket hb1 hg π (π (bucketSlotEquiv hb1 hg (e_k.1.2, p.1.2))) = e_k.1.2 :=
        rowBucket_pi_slot hb1 hg π e_k.1.2 p.1.2
      dsimp only [rectTopRow, rectBotRow]
      rcases mkCliqueEdge_endpoints (slot_row_ne hb1 hg π e_k p.1.1 p.1.2) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp_rw [h1, h2, hrb1, hrb2]; exact mkCliqueEdge_self e_k
      · simp_rw [h1, h2, hrb1, hrb2]; rw [mkCliqueEdge_symm]; exact mkCliqueEdge_self e_k⟩
  invFun x :=
    if rowBucket hb1 hg π x.1.1.1.1.1 = e_k.1.1 then
      ((rowSlot hb1 hg π x.1.1.1.1.1, rowSlot hb1 hg π x.1.1.1.1.2), x.1.1.2)
    else
      ((rowSlot hb1 hg π x.1.1.1.1.2, rowSlot hb1 hg π x.1.1.1.1.1), x.1.1.2)
  left_inv := fun ⟨⟨u, v⟩, e_c⟩ => by
    dsimp only
    rcases mkCliqueEdge_endpoints (slot_row_ne hb1 hg π e_k u v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      have hrb1 : rowBucket hb1 hg π (π (bucketSlotEquiv hb1 hg (e_k.1.1, u))) = e_k.1.1 :=
        rowBucket_pi_slot hb1 hg π e_k.1.1 u
      simp [hrb1]
    · rw [h1, h2]
      have hne : e_k.1.2 ≠ e_k.1.1 := (ne_of_lt e_k.2).symm
      simp [hne]
  right_inv := fun ⟨⟨⟨e_r, e_c⟩, hrb_ne⟩, hek⟩ => by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext _ (by dsimp only; split_ifs <;> rfl)
    dsimp only
    have hst : e_k.1.1 ≠ e_k.1.2 := ne_of_lt e_k.2
    have hek' : mkCliqueEdge (rowBucket hb1 hg π e_r.1.1)
        (rowBucket hb1 hg π e_r.1.2) hrb_ne = mkCliqueEdge e_k.1.1 e_k.1.2 hst := by
      rw [mkCliqueEdge_self e_k]; exact hek
    rcases (mkCliqueEdge_eq_iff hrb_ne hst).mp hek' with ⟨hs1, ht2⟩ | ⟨ht1, hs2⟩
    · simp only [hs1, ↓reduceIte]
      refine Eq.trans ?_ (mkCliqueEdge_self e_r)
      rw [mkCliqueEdge_eq_iff]
      refine Or.inl ⟨?_, ?_⟩
      · rw [← hs1, pi_bucketSlot_rowBucket_rowSlot]
      · rw [← ht2, pi_bucketSlot_rowBucket_rowSlot]
    · have hns1 : rowBucket hb1 hg π e_r.1.1 ≠ e_k.1.1 := by rw [ht1]; exact hst.symm
      simp only [hns1, ↓reduceIte]
      refine Eq.trans ?_ (mkCliqueEdge_self e_r)
      rw [mkCliqueEdge_eq_iff]
      refine Or.inr ⟨?_, ?_⟩
      · rw [← hs2, pi_bucketSlot_rowBucket_rowSlot]
      · rw [← ht1, pi_bucketSlot_rowBucket_rowSlot]

/-- `(Fintype.card (CrossBitIdx ... e_k) : ℝ)` equals `bucketPairCost hg (rowCostKernel L_w w χ)
e_k.1.1 e_k.1.2 π`. -/
private lemma card_crossBitIdx_eq_bucketPairCost {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (hN : N = g ^ 2) (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (e_k : CliqueEdge k) :
    ((Fintype.card (CrossBitIdx hb1 hg hN L_w w χ π e_k) : ℕ) : ℝ) =
      bucketPairCost hg (rowCostKernel L_w w χ) e_k.1.1 e_k.1.2 π := by
  have hcard_sum :
      Fintype.card (CrossBitIdx hb1 hg hN L_w w χ π e_k) =
        b * b * g * w +
          (Fintype.card {rect : InterARectAll hb1 hg χ π // interARectEdge hb1 hg χ π rect = e_k} *
              L_w +
            Fintype.card {rect : InterCRectAll hb1 hg χ π // interCRectEdge hb1 hg χ π rect = e_k} *
              (2 * w)) := by
    simp only [CrossBitIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, card_interAligned_fiber]
  let FibR := {rect : InterRectAll hb1 hg π //
    mkCliqueEdge (rowBucket hb1 hg π (rectTopRow rect.1))
      (rowBucket hb1 hg π (rectBotRow rect.1)) rect.2 = e_k}
  have hA_eq :
      Fintype.card {rect : InterARectAll hb1 hg χ π // interARectEdge hb1 hg χ π rect = e_k} =
        ((Finset.univ : Finset FibR).filter (fun r => χ r.1.1 = false)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨r, hr⟩, hek⟩ => ⟨⟨r, hek⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        invFun := fun ⟨⟨r, hek⟩, hmem⟩ => ⟨⟨r, (Finset.mem_filter.mp hmem).2⟩, hek⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hC_eq :
      Fintype.card {rect : InterCRectAll hb1 hg χ π // interCRectEdge hb1 hg χ π rect = e_k} =
        ((Finset.univ : Finset FibR).filter (fun r => ¬ (χ r.1.1 = false))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨r, hr⟩, hek⟩ => ⟨⟨r, hek⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        invFun := fun ⟨⟨r, hek⟩, hmem⟩ => ⟨⟨r, (Finset.mem_filter.mp hmem).2⟩, hek⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrect_sum :
      ((Finset.univ : Finset FibR).filter (fun r => χ r.1.1 = false)).card * L_w +
        ((Finset.univ : Finset FibR).filter (fun r => ¬ (χ r.1.1 = false))).card * (2 * w) =
      ∑ r : FibR, (if χ r.1.1 = false then L_w else 2 * w) := by
    refine Eq.trans ?_ (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset FibR)
      (fun r : FibR => χ r.1.1 = false)
      (fun r : FibR => if χ r.1.1 = false then L_w else 2 * w))
    refine congrArg₂ (· + ·) ?_ ?_
    · trans (∑ _r ∈ (Finset.univ : Finset FibR).filter (fun r : FibR => χ r.1.1 = false), L_w)
      · rw [Finset.sum_const, smul_eq_mul]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have h := (Finset.mem_filter.mp hr).2
        simp [h]
    · trans (∑ _r ∈ (Finset.univ : Finset FibR).filter (fun r : FibR => ¬ (χ r.1.1 = false)),
          (2 * w))
      · rw [Finset.sum_const, smul_eq_mul]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have h := (Finset.mem_filter.mp hr).2
        simp [h]
  have hnat_eq :
      Fintype.card (CrossBitIdx hb1 hg hN L_w w χ π e_k) =
        ∑ u : Fin b, ∑ v : Fin b,
          (g * w + ∑ e_c : CliqueEdge g,
            (if χ (mkCliqueEdge (π (bucketSlotEquiv hb1 hg (e_k.1.1, u)))
                (π (bucketSlotEquiv hb1 hg (e_k.1.2, v)))
                (slot_row_ne hb1 hg π e_k u v), e_c) = false
             then L_w else 2 * w)) := by
    have hfib_sum :
        (∑ r : FibR, (if χ r.1.1 = false then L_w else 2 * w)) =
          ∑ p : (Fin b × Fin b) × CliqueEdge g,
            (if χ (mkCliqueEdge (π (bucketSlotEquiv hb1 hg (e_k.1.1, p.1.1)))
                (π (bucketSlotEquiv hb1 hg (e_k.1.2, p.1.2)))
                (slot_row_ne hb1 hg π e_k p.1.1 p.1.2), p.2) = false
             then L_w else 2 * w) := by
      symm
      apply sum_equiv_any _ _ (interRectFiberEquiv hb1 hg π e_k)
      intro _
      rfl
    have h1 : Fintype.card (CrossBitIdx hb1 hg hN L_w w χ π e_k) =
        b * b * g * w +
          ∑ p : (Fin b × Fin b) × CliqueEdge g,
            (if χ (mkCliqueEdge (π (bucketSlotEquiv hb1 hg (e_k.1.1, p.1.1)))
                (π (bucketSlotEquiv hb1 hg (e_k.1.2, p.1.2)))
                (slot_row_ne hb1 hg π e_k p.1.1 p.1.2), p.2) = false
             then L_w else 2 * w) := by
      rw [hcard_sum, hA_eq, hC_eq]
      exact congrArg (b * b * g * w + ·) (hrect_sum.trans hfib_sum)
    rw [h1]
    have hgw : b * b * g * w = ∑ _u : Fin b, ∑ _v : Fin b, g * w := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hp_prod :
        (∑ p : (Fin b × Fin b) × CliqueEdge g,
          (if χ (mkCliqueEdge (π (bucketSlotEquiv hb1 hg (e_k.1.1, p.1.1)))
              (π (bucketSlotEquiv hb1 hg (e_k.1.2, p.1.2)))
              (slot_row_ne hb1 hg π e_k p.1.1 p.1.2), p.2) = false
           then L_w else 2 * w)) =
        ∑ u : Fin b, ∑ v : Fin b, ∑ e_c : CliqueEdge g,
          (if χ (mkCliqueEdge (π (bucketSlotEquiv hb1 hg (e_k.1.1, u)))
              (π (bucketSlotEquiv hb1 hg (e_k.1.2, v)))
              (slot_row_ne hb1 hg π e_k u v), e_c) = false
           then L_w else 2 * w) := by
      refine Eq.trans (Fintype.sum_prod_type _) ?_
      exact Fintype.sum_prod_type _
    rw [hp_prod, hgw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [hnat_eq, Nat.cast_sum]
  unfold bucketPairCost
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold rowCostKernel
  have hr_ne := slot_row_ne hb1 hg π e_k u v
  change (((g * w + ∑ e_c : CliqueEdge g, _) : ℕ) : ℝ) =
    if h : π (bucketSlotEquiv hb1 hg (e_k.1.1, u)) = π (bucketSlotEquiv hb1 hg (e_k.1.2, v))
    then 0 else _
  rw [dite_eq_right_of_eq_false (eq_false hr_ne)]
  rfl

/-! ## Row-Bucket Compressed Clique `rowCompress` and Exact Partition Value Theorem -/

@[irreducible] private noncomputable def crossWireEmb {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (e_k : CliqueEdge k) :
    CrossBitIdx hb1 hg hN L_w w χ π e_k ↪ Fin w' :=
  have hcard : Fintype.card (CrossBitIdx hb1 hg hN L_w w χ π e_k) ≤ w' := by
    have hreal : ((Fintype.card (CrossBitIdx hb1 hg hN L_w w χ π e_k) : ℕ) : ℝ) ≤ (w' : ℝ) := by
      rw [card_crossBitIdx_eq_bucketPairCost]
      exact hbudget e_k.1.1 e_k.1.2 (ne_of_lt e_k.2)
    exact_mod_cast hreal
  (Fintype.equivFin (CrossBitIdx hb1 hg hN L_w w χ π e_k)).toEmbedding.trans
    (Fin.castLEEmb hcard)

/-- Constructively decidable padding check at bucket `s`: enforces zero padding on every incident
compressed edge `⟨(s, t), hlt⟩` where `s` is the smaller endpoint. -/
private abbrev bucketPadOk {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (s : Fin k) (view : {t : Fin k // t ≠ s} → (Fin w' → ZMod 2)) : Prop :=
  ∀ t : {t : Fin k // t ≠ s},
    if hlt : s < t.1 then
      isZeroOutside (crossWireEmb hb1 hg hN L_w w χ π hbudget ⟨(s, t.1), hlt⟩) (view t)
    else True

private abbrev LocalAlType {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (w : ℕ) (π : Equiv.Perm (Fin g)) (s : Fin k) : Type :=
  {e : IntraAlignedAll hb1 hg hN π // rowOwner hb1 hg hN π e.1.1.1.1 = s} → (Fin w → ZMod 2)

private abbrev LocalHRType {k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (w : ℕ) (π : Equiv.Perm (Fin g)) (s : Fin k) : Type :=
  LocalHRDom hb1 hg π s → ((Fin w → ZMod 2) × (Fin w → ZMod 2))

private lemma crossing_halfRect_owner {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b)
    (hN : N = g ^ 2) (π : Equiv.Perm (Fin g)) (o j : Fin N)
    (hnal : ¬ IsAlignedPair hN o j) :
    rowBucket hb1 hg π
      (halfRectRow
        ((mkCliqueEdge (rowOf hN o) (rowOf hN j) (fun hr => hnal (Or.inl hr)),
          mkCliqueEdge (colOf hN o) (colOf hN j) (fun hc => hnal (Or.inr hc))),
         decide (rowOf hN j < rowOf hN o))) =
      rowOwner hb1 hg hN π o := by
  have hr_ne : rowOf hN o ≠ rowOf hN j := fun hr => hnal (Or.inl hr)
  unfold halfRectRow rowOwner
  dsimp only
  rcases lt_or_gt_of_ne hr_ne with hro | hrj
  · have hn : ¬ (rowOf hN j < rowOf hN o) := not_lt.mpr (le_of_lt hro)
    simp [hn, mkCliqueEdge_of_lt hro]
  · simp [hrj, mkCliqueEdge_of_gt hrj]

/-- Reconstruct site `o`'s (`rowOwner o = s`) decoupled incident view from bucket `s`'s local tables
`L_loc, Q_loc` and compressed inter-bucket `view`. -/
private noncomputable def localDecoupledIncident {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (s : Fin k) (view : {t : Fin k // t ≠ s} → (Fin w' → ZMod 2))
    (L_loc : LocalAlType hb1 hg hN w π s)
    (Q_loc : LocalHRType hb1 hg w π s)
    (o : {o : Fin N // rowOwner hb1 hg hN π o = s})
    (j : {j : Fin N // j ≠ o.1}) : Fin w → ZMod 2 :=
  if hal : IsAlignedPair hN o.1 j.1 then
    let e_al : AlignedEdge hN :=
      ⟨mkCliqueEdge o.1 j.1 j.2.symm, (isAlignedEdge_mk hN j.2.symm).mpr hal⟩
    if hsame : rowOwner hb1 hg hN π e_al.1.1.1 = rowOwner hb1 hg hN π e_al.1.1.2 then
      have hs1 : rowOwner hb1 hg hN π e_al.1.1.1 = s := by
        rcases mkCliqueEdge_endpoints j.2.symm with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only [e_al]; rw [h1]; exact o.2
        · rw [hsame]; dsimp only [e_al]; rw [h2]; exact o.2
      L_loc ⟨⟨e_al, hsame⟩, hs1⟩
    else
      let t := rowOwner hb1 hg hN π j.1
      have hts : t ≠ s := by
        intro hEq
        apply hsame
        rcases mkCliqueEdge_endpoints j.2.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [e_al]; rw [h1, h2, o.2]; exact hEq.symm
        · dsimp only [e_al]; rw [h1, h2, o.2]; exact hEq
      let e_k := mkCliqueEdge s t hts.symm
      have hek : interAlignedEdge hb1 hg hN π ⟨e_al, hsame⟩ = e_k := by
        unfold interAlignedEdge
        rcases mkCliqueEdge_endpoints j.2.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [e_al, e_k, t]; simp_rw [h1, h2, o.2]
        · dsimp only [e_al, e_k, t]; simp_rw [h1, h2, o.2]; exact mkCliqueEdge_symm t s hts
      let raw := view ⟨t, hts⟩ ∘ crossWireEmb hb1 hg hN L_w w χ π hbudget e_k
      (crossMsgEquiv hb1 hg hN L_w w χ π e_k raw).1 ⟨⟨e_al, hsame⟩, hek⟩
  else
    let rect : CliqueEdge g × CliqueEdge g :=
      (mkCliqueEdge (rowOf hN o.1) (rowOf hN j.1) (fun hr => hal (Or.inl hr)),
       mkCliqueEdge (colOf hN o.1) (colOf hN j.1) (fun hc => hal (Or.inr hc)))
    let hr : HalfRect g := (rect, decide (rowOf hN j.1 < rowOf hN o.1))
    let pair := Q_loc ⟨hr, (crossing_halfRect_owner hb1 hg hN π o.1 j.1 hal).trans o.2⟩
    if colOf hN o.1 < colOf hN j.1 then pair.1 else pair.2

/-- Local summand evaluated by bucket `s : Fin k` for fixed local tables `(L_loc, Q_loc)`. -/
private noncomputable def bucketLocalTerm {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ)
    (A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2)
    (FA₁ FA₂ : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin L_w → ZMod 2) → ZMod 2)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (K : PartyClique N w) (s : Fin k)
    (view : {t : Fin k // t ≠ s} → (Fin w' → ZMod 2))
    (L_loc : LocalAlType hb1 hg hN w π s)
    (Q_loc : LocalHRType hb1 hg w π s) : ZMod 2 :=
  let siteProd : ZMod 2 :=
    ∏ o : {o : Fin N // rowOwner hb1 hg hN π o = s},
      K.siteFn o.1 (localDecoupledIncident hb1 hg hN L_w w χ π hbudget s view L_loc Q_loc o)
  let intraProd : ZMod 2 :=
    ∏ r : {r : IntraRectAll hb1 hg π // rowBucket hb1 hg π (rectTopRow r.1) = s},
      let top := Q_loc ⟨(r.1.1, false), r.2⟩
      let bot := Q_loc ⟨(r.1.1, true), r.1.2.symm.trans r.2⟩
      if χ r.1.1 = false then A top.1 top.2 bot.1 bot.2 else C top.1 top.2 bot.1 bot.2
  let interATop : ZMod 2 :=
    ∏ r : {r : InterARectAll hb1 hg χ π // rowBucket hb1 hg π (rectTopRow r.1.1) = s},
      let t := rowBucket hb1 hg π (rectBotRow r.1.1.1)
      have hts : t ≠ s := fun h => r.1.1.2 (r.2.trans h.symm)
      let e_k := mkCliqueEdge s t hts.symm
      have hek : interARectEdge hb1 hg χ π r.1 = e_k := by
        unfold interARectEdge; dsimp only [e_k, t]; simp_rw [r.2]
      let raw := view ⟨t, hts⟩ ∘ crossWireEmb hb1 hg hN L_w w χ π hbudget e_k
      let z := (crossMsgEquiv hb1 hg hN L_w w χ π e_k raw).2.1 ⟨r.1, hek⟩
      let top := Q_loc ⟨(r.1.1.1, false), r.2⟩
      FA₁ top.1 top.2 z
  let interABot : ZMod 2 :=
    ∏ r : {r : InterARectAll hb1 hg χ π // rowBucket hb1 hg π (rectBotRow r.1.1) = s},
      let t := rowBucket hb1 hg π (rectTopRow r.1.1.1)
      have hts : t ≠ s := fun h => r.1.1.2 (h.trans r.2.symm)
      let e_k := mkCliqueEdge s t hts.symm
      have hek : interARectEdge hb1 hg χ π r.1 = e_k := by
        unfold interARectEdge; dsimp only [e_k, t]; simp_rw [r.2]; exact mkCliqueEdge_symm t s hts
      let raw := view ⟨t, hts⟩ ∘ crossWireEmb hb1 hg hN L_w w χ π hbudget e_k
      let z := (crossMsgEquiv hb1 hg hN L_w w χ π e_k raw).2.1 ⟨r.1, hek⟩
      let bot := Q_loc ⟨(r.1.1.1, true), r.2⟩
      FA₂ bot.1 bot.2 z
  let interCTop : ZMod 2 :=
    ∏ r : {r : InterCRectAll hb1 hg χ π // rowBucket hb1 hg π (rectTopRow r.1.1) = s},
      let t := rowBucket hb1 hg π (rectBotRow r.1.1.1)
      have hts : t ≠ s := fun h => r.1.1.2 (r.2.trans h.symm)
      let e_k := mkCliqueEdge s t hts.symm
      have hek : interCRectEdge hb1 hg χ π r.1 = e_k := by
        unfold interCRectEdge; dsimp only [e_k, t]; simp_rw [r.2]
      let raw := view ⟨t, hts⟩ ∘ crossWireEmb hb1 hg hN L_w w χ π hbudget e_k
      let wC := (crossMsgEquiv hb1 hg hN L_w w χ π e_k raw).2.2 ⟨r.1, hek⟩
      let top := Q_loc ⟨(r.1.1.1, false), r.2⟩
      if wC = top then 1 else 0
  let interCBot : ZMod 2 :=
    ∏ r : {r : InterCRectAll hb1 hg χ π // rowBucket hb1 hg π (rectBotRow r.1.1) = s},
      let t := rowBucket hb1 hg π (rectTopRow r.1.1.1)
      have hts : t ≠ s := fun h => r.1.1.2 (h.trans r.2.symm)
      let e_k := mkCliqueEdge s t hts.symm
      have hek : interCRectEdge hb1 hg χ π r.1 = e_k := by
        unfold interCRectEdge; dsimp only [e_k, t]; simp_rw [r.2]; exact mkCliqueEdge_symm t s hts
      let raw := view ⟨t, hts⟩ ∘ crossWireEmb hb1 hg hN L_w w χ π hbudget e_k
      let wC := (crossMsgEquiv hb1 hg hN L_w w χ π e_k raw).2.2 ⟨r.1, hek⟩
      let bot := Q_loc ⟨(r.1.1.1, true), r.2⟩
      C wC.1 wC.2 bot.1 bot.2
  siteProd * (intraProd * ((interATop * interABot) * (interCTop * interCBot)))

open Classical in
/-- Compressed `k`-party width-`w'` clique for a fixed `χ` and concentrated row permutation `π`. -/
noncomputable def rowCompress {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ)
    (A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2)
    (FA₁ FA₂ : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin L_w → ZMod 2) → ZMod 2)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (K : PartyClique N w) : PartyClique k w' where
  siteFn s view :=
    if bucketPadOk hb1 hg hN L_w w χ π hbudget s view then
      ∑ L_loc : LocalAlType hb1 hg hN w π s,
        ∑ Q_loc : LocalHRType hb1 hg w π s,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s view L_loc Q_loc
    else 0

/-- Strict site-ownership locality of `rowCompress`. -/
lemma rowCompress_siteFn_congr {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ)
    (A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2)
    (FA₁ FA₂ : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin L_w → ZMod 2) → ZMod 2)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (s : Fin k) (K₁ K₂ : PartyClique N w)
    (hagree : ∀ o : Fin N, rowOwner hb1 hg hN π o = s → K₁.siteFn o = K₂.siteFn o) :
    (rowCompress hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K₁).siteFn s =
      (rowCompress hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K₂).siteFn s := by
  funext view
  unfold rowCompress
  dsimp only
  have hsum :
      (∑ L_loc : LocalAlType hb1 hg hN w π s,
        ∑ Q_loc : LocalHRType hb1 hg w π s,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K₁ s view L_loc Q_loc) =
      (∑ L_loc : LocalAlType hb1 hg hN w π s,
        ∑ Q_loc : LocalHRType hb1 hg w π s,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K₂ s view L_loc Q_loc) := by
    refine Finset.sum_congr rfl fun L_loc _ => Finset.sum_congr rfl fun Q_loc _ => ?_
    unfold bucketLocalTerm
    dsimp only
    refine congrArg₂ (· * ·) ?_ rfl
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [hagree o.1 o.2]
  classical
  exact congrArg (fun x => if bucketPadOk hb1 hg hN L_w w χ π hbudget s view then x else 0) hsum

private abbrev InterTripleType {N k b g : ℕ} (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g)) : Type :=
  (InterAlignedAll hb1 hg hN π → (Fin w → ZMod 2)) ×
    ((InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)) ×
     (InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2))))

open Classical in
private noncomputable def validGlobalLabelings {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ)) :
    Finset (EdgeLabeling k w') :=
  Finset.univ.filter (fun L' =>
    ∀ e_k : CliqueEdge k,
      isZeroOutside (crossWireEmb hb1 hg hN L_w w χ π hbudget e_k) (L' e_k))

private def interTripleToMsgEquiv {N k b g : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g)) :
    InterTripleType hb1 hg hN L_w w χ π ≃
      (∀ e_k : CliqueEdge k, CrossBitIdx hb1 hg hN L_w w χ π e_k → ZMod 2) where
  toFun tr e_k :=
    (crossMsgEquiv hb1 hg hN L_w w χ π e_k).symm
      (piFiberEquiv (interAlignedEdge hb1 hg hN π) tr.1 e_k,
       (piFiberEquiv (interARectEdge hb1 hg χ π) tr.2.1 e_k,
        piFiberEquiv (interCRectEdge hb1 hg χ π) tr.2.2 e_k))
  invFun M :=
    ((piFiberEquiv (interAlignedEdge hb1 hg hN π)).symm
      (fun e_k => (crossMsgEquiv hb1 hg hN L_w w χ π e_k (M e_k)).1),
     ((piFiberEquiv (interARectEdge hb1 hg χ π)).symm
      (fun e_k => (crossMsgEquiv hb1 hg hN L_w w χ π e_k (M e_k)).2.1),
      (piFiberEquiv (interCRectEdge hb1 hg χ π)).symm
      (fun e_k => (crossMsgEquiv hb1 hg hN L_w w χ π e_k (M e_k)).2.2)))
  left_inv := fun ⟨L_in, z_in, wC_in⟩ => by
    dsimp only
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv M := by
    funext e_k
    dsimp only
    have hp1 := congrFun ((piFiberEquiv (interAlignedEdge hb1 hg hN π)).apply_symm_apply
      (fun e' => (crossMsgEquiv hb1 hg hN L_w w χ π e' (M e')).1)) e_k
    have hp2 := congrFun ((piFiberEquiv (interARectEdge hb1 hg χ π)).apply_symm_apply
      (fun e' => (crossMsgEquiv hb1 hg hN L_w w χ π e' (M e')).2.1)) e_k
    have hp3 := congrFun ((piFiberEquiv (interCRectEdge hb1 hg χ π)).apply_symm_apply
      (fun e' => (crossMsgEquiv hb1 hg hN L_w w χ π e' (M e')).2.2)) e_k
    rw [hp1, hp2, hp3]
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]

private noncomputable def msgToValidGlobalEquiv {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ)) :
    (∀ e_k : CliqueEdge k, CrossBitIdx hb1 hg hN L_w w χ π e_k → ZMod 2) ≃
      {L' : EdgeLabeling k w' // L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget} where
  toFun M :=
    ⟨fun e_k => (paddedStringsEquiv (crossWireEmb hb1 hg hN L_w w χ π hbudget e_k) (M e_k)).1,
     by
      classical
      unfold validGlobalLabelings
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e_k => ?_⟩
      have hm := (paddedStringsEquiv (crossWireEmb hb1 hg hN L_w w χ π hbudget e_k) (M e_k)).2
      unfold validPaddedFinset at hm
      exact (Finset.mem_filter.mp hm).2⟩
  invFun L' e_k :=
    (paddedStringsEquiv (crossWireEmb hb1 hg hN L_w w χ π hbudget e_k)).symm
      ⟨L'.1 e_k, by
        classical
        unfold validPaddedFinset
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hm := L'.2
        unfold validGlobalLabelings at hm
        exact (Finset.mem_filter.mp hm).2 e_k⟩
  left_inv M := by
    funext e_k
    exact (paddedStringsEquiv (crossWireEmb hb1 hg hN L_w w χ π hbudget e_k)).left_inv (M e_k)
  right_inv L' := by
    apply Subtype.ext
    funext e_k
    have hmem : L'.1 e_k ∈ validPaddedFinset (crossWireEmb hb1 hg hN L_w w χ π hbudget e_k) := by
      classical
      unfold validPaddedFinset
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hm := L'.2
      unfold validGlobalLabelings at hm
      exact (Finset.mem_filter.mp hm).2 e_k
    exact congrArg Subtype.val
      ((paddedStringsEquiv (crossWireEmb hb1 hg hN L_w w χ π hbudget e_k)).right_inv
        ⟨L'.1 e_k, hmem⟩)

private noncomputable def interTripleToValidGlobalEquiv {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ)) :
    InterTripleType hb1 hg hN L_w w χ π ≃
      {L' : EdgeLabeling k w' // L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget} :=
  (interTripleToMsgEquiv hb1 hg hN L_w w χ π).trans
    (msgToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget)

private lemma pull_wire_interTriple {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ) (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (tr : InterTripleType hb1 hg hN L_w w χ π) (e_k : CliqueEdge k) :
    crossMsgEquiv hb1 hg hN L_w w χ π e_k
      ((interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 e_k ∘
        crossWireEmb hb1 hg hN L_w w χ π hbudget e_k) =
    (piFiberEquiv (interAlignedEdge hb1 hg hN π) tr.1 e_k,
     (piFiberEquiv (interARectEdge hb1 hg χ π) tr.2.1 e_k,
      piFiberEquiv (interCRectEdge hb1 hg χ π) tr.2.2 e_k)) := by
  have hcomp :
      ((interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 e_k ∘
        crossWireEmb hb1 hg hN L_w w χ π hbudget e_k) =
      (crossMsgEquiv hb1 hg hN L_w w χ π e_k).symm
        (piFiberEquiv (interAlignedEdge hb1 hg hN π) tr.1 e_k,
         (piFiberEquiv (interARectEdge hb1 hg χ π) tr.2.1 e_k,
          piFiberEquiv (interCRectEdge hb1 hg χ π) tr.2.2 e_k)) := by
    funext c
    exact extendZeroEmb_comp (crossWireEmb hb1 hg hN L_w w χ π hbudget e_k) _ c
  rw [hcomp]
  exact (crossMsgEquiv hb1 hg hN L_w w χ π e_k).apply_symm_apply _

private lemma prod_bucketLocalTerm_eq {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ)
    (A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2)
    (FA₁ FA₂ : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin L_w → ZMod 2) → ZMod 2)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (K : PartyClique N w) (tr : InterTripleType hb1 hg hN L_w w χ π) :
    (∏ s : Fin k,
      ∑ L_loc : LocalAlType hb1 hg hN w π s,
        ∑ Q_loc : LocalHRType hb1 hg w π s,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s
            (EdgeLabeling.incident
              (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 s)
            L_loc Q_loc) =
    ∑ L_intra : IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2),
      ∑ Q : HalfRectLabeling g w,
        let L_al : AlignedLabeling hN w :=
          (subtypeSplitEquiv
            (fun e : AlignedEdge hN =>
              rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
            (Fin w → ZMod 2)).symm (L_intra, tr.1)
        (∏ o : Fin N, K.siteFn o (decoupledIncident hN L_al Q o)) *
          ((∏ r : IntraRectAll hb1 hg π,
              if χ r.1 = false then
                A (Q (r.1, false)).1 (Q (r.1, false)).2 (Q (r.1, true)).1 (Q (r.1, true)).2
              else
                C (Q (r.1, false)).1 (Q (r.1, false)).2 (Q (r.1, true)).1 (Q (r.1, true)).2) *
           ((∏ r : InterARectAll hb1 hg χ π,
              FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (tr.2.1 r) *
                FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (tr.2.1 r)) *
            (∏ r : InterCRectAll hb1 hg χ π,
              (if tr.2.2 r = Q (r.1.1, false) then 1 else 0) *
                C (tr.2.2 r).1 (tr.2.2 r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2))) := by
  let eLocPair :
      ((IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2)) × HalfRectLabeling g w) ≃
        (∀ s : Fin k, LocalAlType hb1 hg hN w π s × LocalHRType hb1 hg w π s) :=
    ((Equiv.prodCongr
      (piFiberEquiv (fun e : IntraAlignedAll hb1 hg hN π => rowOwner hb1 hg hN π e.1.1.1.1))
      (piFiberEquiv (fun hr : HalfRect g => rowBucket hb1 hg π (halfRectRow hr)))).trans
      piProdEquiv)
  have hs1 :
      (∏ s : Fin k,
        ∑ L_loc : LocalAlType hb1 hg hN w π s,
          ∑ Q_loc : LocalHRType hb1 hg w π s,
            bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s
              (EdgeLabeling.incident
                (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 s)
              L_loc Q_loc) =
      ∏ s : Fin k,
        ∑ pq : LocalAlType hb1 hg hN w π s × LocalHRType hb1 hg w π s,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s
            (EdgeLabeling.incident
              (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 s)
            pq.1 pq.2 :=
    Finset.prod_congr rfl fun s _ => (Fintype.sum_prod_type' _).symm
  refine Eq.trans hs1 ?_
  have hs2 :
      (∏ s : Fin k,
        ∑ pq : LocalAlType hb1 hg hN w π s × LocalHRType hb1 hg w π s,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s
            (EdgeLabeling.incident
              (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 s)
            pq.1 pq.2) =
      ∑ f : (∀ s : Fin k, LocalAlType hb1 hg hN w π s × LocalHRType hb1 hg w π s),
        ∏ s : Fin k,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s
            (EdgeLabeling.incident
              (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 s)
            (f s).1 (f s).2 :=
    Fintype.prod_sum _
  refine Eq.trans hs2 ?_
  have hs3 :
      (∑ f : (∀ s : Fin k, LocalAlType hb1 hg hN w π s × LocalHRType hb1 hg w π s),
        ∏ s : Fin k,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s
            (EdgeLabeling.incident
              (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 s)
            (f s).1 (f s).2) =
      ∑ p : (IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2)) × HalfRectLabeling g w,
        ∏ s : Fin k,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s
            (EdgeLabeling.incident
              (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 s)
            (eLocPair p s).1 (eLocPair p s).2 := by
    symm
    apply sum_equiv_any _ _ eLocPair
    intro _
    rfl
  refine Eq.trans hs3 ?_
  refine Eq.trans (Fintype.sum_prod_type _) ?_
  refine Finset.sum_congr rfl fun L_intra _ => Finset.sum_congr rfl fun Q _ => ?_
  unfold bucketLocalTerm
  dsimp only
  simp_rw [Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply prod_fiberwise_any
    intro s o
    congr 1
    funext j
    unfold localDecoupledIncident decoupledIncident
    by_cases hal : IsAlignedPair hN o.1 j.1
    · simp only [hal, ↓reduceDIte]
      let e_al : AlignedEdge hN :=
        ⟨mkCliqueEdge o.1 j.1 j.2.symm, (isAlignedEdge_mk hN j.2.symm).mpr hal⟩
      change (if hsame : rowOwner hb1 hg hN π e_al.1.1.1 = rowOwner hb1 hg hN π e_al.1.1.2
          then _ else _) =
        (subtypeSplitEquiv _ _).symm (L_intra, tr.1) e_al
      by_cases hsame : rowOwner hb1 hg hN π e_al.1.1.1 = rowOwner hb1 hg hN π e_al.1.1.2
      · rw [dite_eq_left_of_eq_true (eq_true hsame)]
        change (eLocPair (L_intra, Q) s).1 _ =
          (if h : rowOwner hb1 hg hN π e_al.1.1.1 = rowOwner hb1 hg hN π e_al.1.1.2
           then L_intra ⟨e_al, h⟩ else tr.1 ⟨e_al, h⟩)
        rw [dite_eq_left_of_eq_true (eq_true hsame)]
        rfl
      · rw [dite_eq_right_of_eq_false (eq_false hsame)]
        change _ =
          (if h : rowOwner hb1 hg hN π e_al.1.1.1 = rowOwner hb1 hg hN π e_al.1.1.2
           then L_intra ⟨e_al, h⟩ else tr.1 ⟨e_al, h⟩)
        rw [dite_eq_right_of_eq_false (eq_false hsame)]
        unfold EdgeLabeling.incident
        dsimp only
        rw [pull_wire_interTriple]
        rfl
    · simp only [hal, ↓reduceDIte]
      rfl
  · refine congrArg₂ (· * ·) ?_ ?_
    · apply prod_fiberwise_any
      intro _ _
      rfl
    · refine congrArg₂ (· * ·) ?_ ?_
      · trans ((∏ r : InterARectAll hb1 hg χ π,
            FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (tr.2.1 r)) *
          (∏ r : InterARectAll hb1 hg χ π,
            FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (tr.2.1 r)))
        · refine congrArg₂ (· * ·) ?_ ?_
          · apply prod_fiberwise_any
            intro s r
            unfold EdgeLabeling.incident
            dsimp only
            rw [pull_wire_interTriple]
            rfl
          · apply prod_fiberwise_any
            intro s r
            unfold EdgeLabeling.incident
            dsimp only
            rw [pull_wire_interTriple]
            rfl
        · rfl
      · trans ((∏ r : InterCRectAll hb1 hg χ π,
            (if tr.2.2 r = Q (r.1.1, false) then (1 : ZMod 2) else 0)) *
          (∏ r : InterCRectAll hb1 hg χ π,
            C (tr.2.2 r).1 (tr.2.2 r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2))
        · refine congrArg₂ (· * ·) ?_ ?_
          · apply prod_fiberwise_any
            intro s r
            unfold EdgeLabeling.incident
            dsimp only
            rw [pull_wire_interTriple]
            rfl
          · apply prod_fiberwise_any
            intro s r
            unfold EdgeLabeling.incident
            dsimp only
            rw [pull_wire_interTriple]
            rfl
        · rfl

/-- Exact mod-`2` partition value preservation `(rowCompress ... K).value = rectBranchValue hN A C K χ`. -/
lemma rowCompress_value {N k b g w' : ℕ}
    (hb1 : 1 ≤ b) (hg : g = k * b) (hN : N = g ^ 2)
    (L_w w : ℕ)
    (A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2)
    (FA₁ FA₂ : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin L_w → ZMod 2) → ZMod 2)
    (hFA : ∀ x y u v, A x y u v = ∑ z : Fin L_w → ZMod 2, FA₁ x y z * FA₂ u v z)
    (χ : RectChoice g) (π : Equiv.Perm (Fin g))
    (hbudget : ∀ s t : Fin k, s ≠ t →
      bucketPairCost hg (rowCostKernel L_w w χ) s t π ≤ (w' : ℝ))
    (K : PartyClique N w) :
    (rowCompress hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K).value =
      rectBranchValue hN A C K χ := by
  classical
  have hpad_all : ∀ L' : EdgeLabeling k w',
      (∀ s : Fin k, bucketPadOk hb1 hg hN L_w w χ π hbudget s (EdgeLabeling.incident L' s)) ↔
        L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget := by
    intro L'
    unfold validGlobalLabelings
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h e_k
      have hs := h e_k.1.1 ⟨e_k.1.2, (ne_of_lt e_k.2).symm⟩
      simp only [e_k.2, ↓reduceDIte] at hs
      unfold EdgeLabeling.incident at hs
      dsimp only at hs
      rwa [mkCliqueEdge_self e_k] at hs
    · intro h s ⟨t, hts⟩
      by_cases hlt : s < t
      · simp only [hlt, ↓reduceDIte]
        have he := h ⟨(s, t), hlt⟩
        unfold EdgeLabeling.incident
        dsimp only
        rwa [mkCliqueEdge_of_lt hlt]
      · simp only [hlt, ↓reduceDIte]
  let F (L' : EdgeLabeling k w') : ZMod 2 :=
    ∏ s : Fin k,
      ∑ L_loc : LocalAlType hb1 hg hN w π s,
        ∑ Q_loc : LocalHRType hb1 hg w π s,
          bucketLocalTerm hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K s
            (EdgeLabeling.incident L' s) L_loc Q_loc
  have hprod_ite : ∀ L' : EdgeLabeling k w',
      (∏ s : Fin k,
        (rowCompress hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K).siteFn s
          (EdgeLabeling.incident L' s)) =
      if L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget then F L' else 0 := by
    intro L'
    split_ifs with hvalid
    · have hall := (hpad_all L').mpr hvalid
      refine Finset.prod_congr rfl fun s _ => ?_
      unfold rowCompress
      dsimp only
      have hs := hall s
      split_ifs
      rfl
    · have hnot : ¬ ∀ s : Fin k,
          bucketPadOk hb1 hg hN L_w w χ π hbudget s (EdgeLabeling.incident L' s) :=
        fun h => hvalid ((hpad_all L').mp h)
      push Not at hnot
      rcases hnot with ⟨s₀, hs₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      unfold rowCompress
      dsimp only
      split_ifs
      rfl
  -- Wait: use ite_eq_left_of_eq_true / ite_eq_right_of_eq_false or split_ifs without unused name!
  unfold PartyClique.value
  refine Eq.trans (Finset.sum_congr rfl fun L' _ => hprod_ite L') ?_
  have hfilt :
      (∑ L' : EdgeLabeling k w',
        if L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget then F L' else 0) =
      ∑ L' : {L' : EdgeLabeling k w' // L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget},
        F L'.1 := by
    refine Eq.trans (Finset.sum_filter
      (s := (Finset.univ : Finset (EdgeLabeling k w')))
      (p := fun L' => L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget) F).symm ?_
    have hf_eq :
        (Finset.univ.filter (fun L' => L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget)) =
          validGlobalLabelings hb1 hg hN L_w w χ π hbudget := by
      ext L'; simp
    rw [hf_eq]
    exact (Finset.sum_coe_sort (validGlobalLabelings hb1 hg hN L_w w χ π hbudget) F).symm
  refine Eq.trans hfilt ?_
  have hreidx_tr :
      (∑ L' : {L' : EdgeLabeling k w' // L' ∈ validGlobalLabelings hb1 hg hN L_w w χ π hbudget},
        F L'.1) =
      ∑ tr : InterTripleType hb1 hg hN L_w w χ π,
        F (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget tr).1 := by
    symm
    apply sum_equiv_any _ _ (interTripleToValidGlobalEquiv hb1 hg hN L_w w χ π hbudget)
    intro _
    rfl
  refine Eq.trans hreidx_tr ?_
  refine Eq.trans (Finset.sum_congr rfl fun tr _ =>
    prod_bucketLocalTerm_eq hb1 hg hN L_w w A C FA₁ FA₂ χ π hbudget K tr) ?_
  -- Outer sum over tr = (L_in, (z_in, wC_in)), then L_intra, then Q:
  let G (L_intra : IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2))
      (L_in : InterAlignedAll hb1 hg hN π → (Fin w → ZMod 2))
      (zw : (InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)) ×
        (InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2)))) : ZMod 2 :=
    ∑ Q : HalfRectLabeling g w,
      let L_al : AlignedLabeling hN w :=
        (subtypeSplitEquiv
          (fun e : AlignedEdge hN =>
            rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
          (Fin w → ZMod 2)).symm (L_intra, L_in)
      (∏ o : Fin N, K.siteFn o (decoupledIncident hN L_al Q o)) *
        ((∏ r : IntraRectAll hb1 hg π,
            if χ r.1 = false then
              A (Q (r.1, false)).1 (Q (r.1, false)).2 (Q (r.1, true)).1 (Q (r.1, true)).2
            else
              C (Q (r.1, false)).1 (Q (r.1, false)).2 (Q (r.1, true)).1 (Q (r.1, true)).2) *
         ((∏ r : InterARectAll hb1 hg χ π,
            FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (zw.1 r) *
              FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (zw.1 r)) *
          (∏ r : InterCRectAll hb1 hg χ π,
            (if zw.2 r = Q (r.1.1, false) then 1 else 0) *
              C (zw.2 r).1 (zw.2 r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2)))
  have ho1 :
      (∑ tr : InterTripleType hb1 hg hN L_w w χ π,
        ∑ L_intra : IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2), G L_intra tr.1 tr.2) =
      ∑ L_in : InterAlignedAll hb1 hg hN π → (Fin w → ZMod 2),
        ∑ zw : (InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)) ×
            (InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2))),
          ∑ L_intra : IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2), G L_intra L_in zw :=
    Fintype.sum_prod_type _
  refine Eq.trans ho1 ?_
  have ho2 :
      (∑ L_in : InterAlignedAll hb1 hg hN π → (Fin w → ZMod 2),
        ∑ zw : (InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)) ×
            (InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2))),
          ∑ L_intra : IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2), G L_intra L_in zw) =
      ∑ L_intra : IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2),
        ∑ L_in : InterAlignedAll hb1 hg hN π → (Fin w → ZMod 2),
          ∑ zw : (InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)) ×
              (InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2))),
            G L_intra L_in zw :=
    Eq.trans (Finset.sum_congr rfl fun L_in _ => Finset.sum_comm) Finset.sum_comm
  refine Eq.trans ho2 ?_
  have ho3 :
      (∑ L_intra : IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2),
        ∑ L_in : InterAlignedAll hb1 hg hN π → (Fin w → ZMod 2),
          ∑ zw : (InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)) ×
              (InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2))),
            G L_intra L_in zw) =
      ∑ p : (IntraAlignedAll hb1 hg hN π → (Fin w → ZMod 2)) ×
          (InterAlignedAll hb1 hg hN π → (Fin w → ZMod 2)),
        ∑ zw : (InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)) ×
            (InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2))),
          G p.1 p.2 zw :=
    (Fintype.sum_prod_type' _).symm
  refine Eq.trans ho3 ?_
  let eAlSplit :=
    subtypeSplitEquiv
      (fun e : AlignedEdge hN =>
        rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
      (Fin w → ZMod 2)
  symm
  unfold rectBranchValue
  refine sum_equiv_any _ _ eAlSplit _ _ (fun L_al => ?_)
  dsimp only [G]
  symm
  refine Eq.trans Finset.sum_comm ?_
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hzw_prod := Fintype.sum_prod_type
    (fun zw : (InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)) ×
        (InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2))) =>
      (∏ o : Fin N, K.siteFn o
        (decoupledIncident hN
          ((subtypeSplitEquiv
            (fun e : AlignedEdge hN =>
              rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
            (Fin w → ZMod 2)).symm ((eAlSplit L_al).1, (eAlSplit L_al).2)) Q o)) *
        ((∏ r : IntraRectAll hb1 hg π,
            if χ r.1 = false then
              A (Q (r.1, false)).1 (Q (r.1, false)).2 (Q (r.1, true)).1 (Q (r.1, true)).2
            else
              C (Q (r.1, false)).1 (Q (r.1, false)).2 (Q (r.1, true)).1 (Q (r.1, true)).2) *
         ((∏ r : InterARectAll hb1 hg χ π,
            FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (zw.1 r) *
              FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (zw.1 r)) *
          (∏ r : InterCRectAll hb1 hg χ π,
            (if zw.2 r = Q (r.1.1, false) then 1 else 0) *
              C (zw.2 r).1 (zw.2 r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2))))
  refine Eq.trans hzw_prod ?_
  have hL_al :
      (subtypeSplitEquiv
        (fun e : AlignedEdge hN =>
          rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
        (Fin w → ZMod 2)).symm (eAlSplit L_al).swap.swap = L_al :=
    eAlSplit.symm_apply_apply L_al
  have hL_al' :
      (subtypeSplitEquiv
        (fun e : AlignedEdge hN =>
          rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
        (Fin w → ZMod 2)).symm ((eAlSplit L_al).1, (eAlSplit L_al).2) = L_al := by
    rw [Prod.mk.eta]; exact eAlSplit.symm_apply_apply L_al
  let S_site : ZMod 2 := ∏ o : Fin N, K.siteFn o (decoupledIncident hN L_al Q o)
  let S_intra : ZMod 2 :=
    ∏ r : IntraRectAll hb1 hg π,
      if χ r.1 = false then
        A (Q (r.1, false)).1 (Q (r.1, false)).2 (Q (r.1, true)).1 (Q (r.1, true)).2
      else
        C (Q (r.1, false)).1 (Q (r.1, false)).2 (Q (r.1, true)).1 (Q (r.1, true)).2
  have hinner :
      (∑ z_in : InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2),
        ∑ wC_in : InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2)),
          (∏ o : Fin N, K.siteFn o
            (decoupledIncident hN
              ((subtypeSplitEquiv
                (fun e : AlignedEdge hN =>
                  rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
                (Fin w → ZMod 2)).symm ((eAlSplit L_al).1, (eAlSplit L_al).2)) Q o)) *
            (S_intra *
              ((∏ r : InterARectAll hb1 hg χ π,
                  FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (z_in r) *
                    FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (z_in r)) *
               (∏ r : InterCRectAll hb1 hg χ π,
                  (if wC_in r = Q (r.1.1, false) then 1 else 0) *
                    C (wC_in r).1 (wC_in r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2)))) =
      S_site * (S_intra *
        ((∏ r : InterARectAll hb1 hg χ π,
            A (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2) *
         (∏ r : InterCRectAll hb1 hg χ π,
            C (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2))) := by
    have hpull1 : ∀ (z_in : InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2)),
        (∑ wC_in : InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2)),
          (∏ o : Fin N, K.siteFn o
            (decoupledIncident hN
              ((subtypeSplitEquiv
                (fun e : AlignedEdge hN =>
                  rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
                (Fin w → ZMod 2)).symm ((eAlSplit L_al).1, (eAlSplit L_al).2)) Q o)) *
            (S_intra *
              ((∏ r : InterARectAll hb1 hg χ π,
                  FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (z_in r) *
                    FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (z_in r)) *
               (∏ r : InterCRectAll hb1 hg χ π,
                  (if wC_in r = Q (r.1.1, false) then 1 else 0) *
                    C (wC_in r).1 (wC_in r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2)))) =
        S_site * (S_intra *
          ((∏ r : InterARectAll hb1 hg χ π,
              FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (z_in r) *
                FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (z_in r)) *
           (∏ r : InterCRectAll hb1 hg χ π,
              C (Q (r.1.1, false)).1 (Q (r.1.1, false)).2
                (Q (r.1.1, true)).1 (Q (r.1.1, true)).2))) := by
      intro z_in
      have hfactor : ∀ wC_in : InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2)),
          (∏ o : Fin N, K.siteFn o
            (decoupledIncident hN
              ((subtypeSplitEquiv
                (fun e : AlignedEdge hN =>
                  rowOwner hb1 hg hN π e.1.1.1 = rowOwner hb1 hg hN π e.1.1.2)
                (Fin w → ZMod 2)).symm ((eAlSplit L_al).1, (eAlSplit L_al).2)) Q o)) *
            (S_intra *
              ((∏ r : InterARectAll hb1 hg χ π,
                  FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (z_in r) *
                    FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (z_in r)) *
               (∏ r : InterCRectAll hb1 hg χ π,
                  (if wC_in r = Q (r.1.1, false) then 1 else 0) *
                    C (wC_in r).1 (wC_in r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2))) =
          (S_site * (S_intra *
            (∏ r : InterARectAll hb1 hg χ π,
              FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (z_in r) *
                FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (z_in r)))) *
          (∏ r : InterCRectAll hb1 hg χ π,
            (if wC_in r = Q (r.1.1, false) then 1 else 0) *
              C (wC_in r).1 (wC_in r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2) := by
        intro wC_in
        rw [hL_al']
        dsimp only [S_site]
        ring
      refine Eq.trans (Finset.sum_congr rfl fun wC_in _ => hfactor wC_in) ?_
      refine Eq.trans (Finset.mul_sum _ _ _).symm ?_
      have hw_sum :
          (∑ wC_in : InterCRectAll hb1 hg χ π → ((Fin w → ZMod 2) × (Fin w → ZMod 2)),
            ∏ r : InterCRectAll hb1 hg χ π,
              (if wC_in r = Q (r.1.1, false) then 1 else 0) *
                C (wC_in r).1 (wC_in r).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2) =
          ∏ r : InterCRectAll hb1 hg χ π,
            C (Q (r.1.1, false)).1 (Q (r.1.1, false)).2
              (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 := by
        refine Eq.trans (sum_prod_any _ _
          (fun (r : InterCRectAll hb1 hg χ π) (y : (Fin w → ZMod 2) × (Fin w → ZMod 2)) =>
            (if y = Q (r.1.1, false) then 1 else 0) *
              C y.1 y.2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2)) ?_
        refine Finset.prod_congr rfl fun r _ => ?_
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Eq.trans (congrArg _ hw_sum) ?_
      ring
    refine Eq.trans (Finset.sum_congr rfl fun z_in _ => hpull1 z_in) ?_
    have hfactor2 : ∀ z_in : InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2),
        S_site * (S_intra *
          ((∏ r : InterARectAll hb1 hg χ π,
              FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (z_in r) *
                FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (z_in r)) *
           (∏ r : InterCRectAll hb1 hg χ π,
              C (Q (r.1.1, false)).1 (Q (r.1.1, false)).2
                (Q (r.1.1, true)).1 (Q (r.1.1, true)).2))) =
        (S_site * (S_intra *
          (∏ r : InterCRectAll hb1 hg χ π,
            C (Q (r.1.1, false)).1 (Q (r.1.1, false)).2
              (Q (r.1.1, true)).1 (Q (r.1.1, true)).2))) *
        (∏ r : InterARectAll hb1 hg χ π,
          FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (z_in r) *
            FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (z_in r)) := fun _ => by ring
    refine Eq.trans (Finset.sum_congr rfl fun z_in _ => hfactor2 z_in) ?_
    refine Eq.trans (Finset.mul_sum _ _ _).symm ?_
    have hz_sum :
        (∑ z_in : InterARectAll hb1 hg χ π → (Fin L_w → ZMod 2),
          ∏ r : InterARectAll hb1 hg χ π,
            FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (z_in r) *
              FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 (z_in r)) =
        ∏ r : InterARectAll hb1 hg χ π,
          A (Q (r.1.1, false)).1 (Q (r.1.1, false)).2
            (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 := by
      refine Eq.trans (sum_prod_any _ _
        (fun (r : InterARectAll hb1 hg χ π) (z : Fin L_w → ZMod 2) =>
          FA₁ (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 z *
            FA₂ (Q (r.1.1, true)).1 (Q (r.1.1, true)).2 z)) ?_
      exact Finset.prod_congr rfl fun r _ => (hFA _ _ _ _).symm
    refine Eq.trans (congrArg _ hz_sum) ?_
    ring
  refine Eq.trans hinner ?_
  dsimp only [S_site, S_intra]
  refine congrArg₂ (· * ·) rfl ?_
  let W (rect : CliqueEdge g × CliqueEdge g) : ZMod 2 :=
    if χ rect = false then
      A (Q (rect, false)).1 (Q (rect, false)).2 (Q (rect, true)).1 (Q (rect, true)).2
    else
      C (Q (rect, false)).1 (Q (rect, false)).2 (Q (rect, true)).1 (Q (rect, true)).2
  have hAC :
      (∏ r : InterARectAll hb1 hg χ π,
        A (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2) *
      (∏ r : InterCRectAll hb1 hg χ π,
        C (Q (r.1.1, false)).1 (Q (r.1.1, false)).2 (Q (r.1.1, true)).1 (Q (r.1.1, true)).2) =
      ∏ r : InterRectAll hb1 hg π, W r.1 := by
    symm
    refine Eq.trans (prod_subtype_mul_compl (fun r : InterRectAll hb1 hg π => χ r.1 = false)
      (fun r => W r.1)).symm ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [W]
      simp [r.2]
    · refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [W]
      simp [r.2]
  refine Eq.trans (congrArg₂ (· * ·) rfl hAC) ?_
  exact prod_subtype_mul_compl
    (fun rect : CliqueEdge g × CliqueEdge g =>
      rowBucket hb1 hg π (rectTopRow rect) = rowBucket hb1 hg π (rectBotRow rect)) W

end TruthMines.Results.FrobeniusJordanCrossingWires
