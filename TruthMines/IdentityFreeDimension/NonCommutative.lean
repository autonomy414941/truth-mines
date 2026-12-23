import TruthMines.IdentityFreeDimension.General

/-!
# A non-commutative algebra on `3 k` basis elements without identities of degree `≤ k + 1`

In the free non-associative algebra (no commutativity) a monomial is a *planar* binary tree.
The algebra `T k R` consists of three copies of the suffix-sum algebra `W k R`, indexed by a
*tag* in `Fin 3`, with the product

`(x * y) τ = x (τ + 1) * y (τ + 2)`.

On the basis `e (l, τ)`: `e (l, τ) * e (l, τ + 1) = ∑ r ≤ l, e (r, τ + 2)` and all other products
of basis vectors vanish.  It is free with a basis of `3 k` elements, and for `k ≥ 1` and a
non-trivial ring `R` it is neither commutative nor associative.

* `ptag t τ` tags every leaf of a planar tree by its position: the root carries `τ`, a left
  child the tag of its parent plus one, a right child the tag of its parent plus two.
* `T.lift_apply`: coordinate `τ` of the value of a tree `t` in `T k R` is the value in the
  commutative algebra `W k R` of the tagged tree `ptag t τ`.
* `ptag_rigid`: two tagged trees that agree up to commutativity are equal.  A swap at the root
  would force `σ' + 1 = σ + 2` and `σ' + 2 = σ + 1`, which is impossible modulo three.
* `multilinear_identity_of_T` (multilinear identities of degree `≤ k + 1`, over every commutative
  ring `R`, for `k ≥ 1`) and `identity_of_T` (arbitrary identities whose monomials have degree
  `≤ k + 1`, over every infinite field, for `k ≥ 1`): an identity of `T k R` yields identities
  of `W k R` in which every commutativity class consists of a single monomial, and the theorems
  on `W k R` show that all coefficients vanish.
* `eq_of_commRel_of_tmap_fst`: the classes of tagged trees have no symmetries, so the
  multiplicities that force `2 ≠ 0` in the commutative case are all equal to one here, and
  `identity_of_T` needs no hypothesis on the characteristic of the infinite field.

For `k ≥ 1` and a non-trivial ring `R` the algebra `T k R` has no identity element: if `y` is
supported on the tag `0`, then every product `x * y` is supported on the tag `1`.  The unital
statements (`multilinear_identity_of_unitization_T`, `identity_of_unitization_T`, with the same
hypotheses as their non-unital versions) are about its unital hull `Unitization R (T k R)`.

Scope of the hypotheses on the ring: the statements on multilinear identities hold over every
commutative ring; the statements on arbitrary identities are proved over infinite fields only;
the rank statements (`T.finrank_eq`, `finrank_unitization_T`: ranks `3 k` and `3 k + 1`) assume
that `R` is non-trivial.
-/

namespace TruthMines.IdentityFreeDimension

open Finset

/-! ### Positional tags -/

section ptag

variable {α : Type*}

/-- Tag every leaf by its position in the planar tree: the root carries `τ`, a left child the
tag of its parent plus one, a right child the tag of its parent plus two (modulo three). -/
def ptag : FreeMagma α → Fin 3 → FreeMagma (α × Fin 3)
  | .of a, τ => .of (a, τ)
  | .mul x y, τ => .mul (ptag x (τ + 1)) (ptag y (τ + 2))

theorem ni_ptag (t : FreeMagma α) : ∀ τ : Fin 3, ni (ptag t τ) = ni t := by
  induction t using FreeMagma.rec with
  | of a => intro τ; rfl
  | mul x y ihx ihy => intro τ; simp only [ptag, ni, ihx, ihy]

/-- **Tagged trees are rigid.**  If two positionally tagged trees agree up to commutativity, then
they are equal, and so are the tags of their roots. -/
theorem ptag_rigid : ∀ (y u : FreeMagma α) (σ σ' : Fin 3),
    CommRel (ptag u σ') (ptag y σ) → σ' = σ ∧ u = y := by
  intro y
  induction y using FreeMagma.rec with
  | of a =>
    intro u σ σ' h
    have h' : ptag u σ' = FreeMagma.of (a, σ) := h.eq_of
    cases u with
    | of b =>
      have h'' : (b, σ') = (a, σ) := by injection h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h''
      exact ⟨rfl, rfl⟩
    | mul u1 u2 => simp [ptag] at h'
  | mul y1 y2 ih1 ih2 =>
    intro u σ σ' h
    cases u with
    | of b => exact absurd h CommRel.not_of_mul
    | mul u1 u2 =>
      have h' : CommRel (FreeMagma.mul (ptag u1 (σ' + 1)) (ptag u2 (σ' + 2)))
          (FreeMagma.mul (ptag y1 (σ + 1)) (ptag y2 (σ + 2))) := h
      rcases commRel_mul_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨e1, rfl⟩ := ih1 u1 (σ + 1) (σ' + 1) h1
        obtain ⟨-, rfl⟩ := ih2 u2 (σ + 2) (σ' + 2) h2
        exact ⟨add_right_cancel e1, rfl⟩
      · have e1 := (ih2 u1 (σ + 2) (σ' + 1) h1).1
        have e2 := (ih1 u2 (σ + 1) (σ' + 2) h2).1
        have key : ∀ a b : Fin 3, a + 1 = b + 2 → a + 2 = b + 1 → False := by decide
        exact (key σ' σ e1 e2).elim

theorem ptag_injective (τ : Fin 3) : Function.Injective fun t : FreeMagma α => ptag t τ := by
  intro u y h
  have h' : ptag u τ = ptag y τ := h
  exact (ptag_rigid y u τ τ (by rw [h']; exact CommRel.refl _)).2

/-- **Labellings of tagged trees are rigid.**  Two labellings of a tree in the commutativity
class of a positionally tagged tree that agree up to commutativity are equal: such a tree has no
non-trivial symmetry. -/
theorem eq_of_commRel_of_tmap_fst {β : Type*} : ∀ (w : FreeMagma α) (τ : Fin 3)
    (t t' : FreeMagma ((α × Fin 3) × β)), CommRel (tmap Prod.fst t) (ptag w τ) →
    tmap Prod.fst t' = tmap Prod.fst t → CommRel t t' → t = t' := by
  intro w
  induction w using FreeMagma.rec with
  | of a =>
    intro τ t t' h0 he h
    have h0' : tmap Prod.fst t = FreeMagma.of (a, τ) := h0.eq_of
    cases t' with
    | of p' => exact h.eq_of
    | mul t1' t2' =>
      rw [h0'] at he
      simp [tmap] at he
  | mul w1 w2 ih1 ih2 =>
    intro τ t t' h0 he h
    cases t with
    | of p => exact absurd h0 CommRel.not_of_mul
    | mul t1 t2 =>
      cases t' with
      | of p' => simp [tmap] at he
      | mul t1' t2' =>
        have he' : FreeMagma.mul (tmap Prod.fst t1') (tmap Prod.fst t2')
            = FreeMagma.mul (tmap Prod.fst t1) (tmap Prod.fst t2) := he
        injection he' with e1 e2
        have h0' : CommRel (FreeMagma.mul (tmap Prod.fst t1) (tmap Prod.fst t2))
            (FreeMagma.mul (ptag w1 (τ + 1)) (ptag w2 (τ + 2))) := h0
        have key : ∀ a : Fin 3, a + 1 ≠ a + 2 := by decide
        rcases commRel_mul_iff.mp h with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · rcases commRel_mul_iff.mp h0' with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · rw [ih1 (τ + 1) t1 t1' a1 e1 g1, ih2 (τ + 2) t2 t2' a2 e2 g2]
          · rw [ih2 (τ + 2) t1 t1' a1 e1 g1, ih1 (τ + 1) t2 t2' a2 e2 g2]
        · -- a swap of the two labelled subtrees would make the two tagged subtrees equivalent
          have h12 : CommRel (tmap Prod.fst t1) (tmap Prod.fst t2) := by
            rw [← e2]; exact g1.tmap Prod.fst
          rcases commRel_mul_iff.mp h0' with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact absurd (ptag_rigid w2 w1 (τ + 2) (τ + 1) ((a1.symm.trans h12).trans a2)).1
              (key τ)
          · exact absurd (ptag_rigid w2 w1 (τ + 2) (τ + 1) ((a2.symm.trans h12.symm).trans a1)).1
              (key τ)

/-- The positional tags of a tree with distinct leaves are induced by a tagging of the
variables. -/
theorem exists_tagWord (t : FreeMagma α) (hnd : (leaves t).Nodup) :
    ∀ τ : Fin 3, ∃ b : α → Fin 3, tmap (fun i => (i, b i)) t = ptag t τ := by
  classical
  induction t using FreeMagma.rec with
  | of a => intro τ; exact ⟨fun _ => τ, rfl⟩
  | mul x y ihx ihy =>
    intro τ
    simp only [leaves] at hnd
    obtain ⟨hx, hy, hdis⟩ := Multiset.nodup_add.mp hnd
    obtain ⟨b1, h1⟩ := ihx hx (τ + 1)
    obtain ⟨b2, h2⟩ := ihy hy (τ + 2)
    refine ⟨fun i => if i ∈ leaves x then b1 i else b2 i, ?_⟩
    have e1 : tmap (fun i => (i, if i ∈ leaves x then b1 i else b2 i)) x = ptag x (τ + 1) := by
      rw [← h1]; exact tmap_congr fun a ha => by simp [ha]
    have e2 : tmap (fun i => (i, if i ∈ leaves x then b1 i else b2 i)) y = ptag y (τ + 2) := by
      rw [← h2]; refine tmap_congr fun a ha => ?_
      have : a ∉ leaves x := fun h => Multiset.disjoint_left.mp hdis h ha
      simp [this]
    simp only [tmap, ptag, e1, e2]

end ptag

/-- A sum over a commutativity class that consists of a single monomial. -/
theorem sum_commRel_eq_of_rigid {R α : Type*} [CommRing R]
    [DecidableRel (CommRel (α := α))] (c : FreeMagma α →₀ R) (t : FreeMagma α)
    (h : ∀ w ∈ c.support, CommRel w t → w = t) :
    ∑ w ∈ c.support with CommRel w t, c w = c t := by
  classical
  rw [Finset.sum_filter]
  by_cases ht : t ∈ c.support
  · rw [Finset.sum_eq_single_of_mem t ht]
    · simp only [CommRel.refl t, ↓reduceIte]
    · intro w hw hne
      have hrel : ¬ CommRel w t := fun hrel => hne (h w hw hrel)
      simp only [hrel, ↓reduceIte]
  · rw [Finsupp.notMem_support_iff.mp ht]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hrel : ¬ CommRel w t := fun hrel => ht (h w hw hrel ▸ hw)
    simp only [hrel, ↓reduceIte]

/-! ### The algebra -/

/-- Three copies of the suffix-sum algebra, with the cyclically tagged product
`(x * y) τ = x (τ + 1) * y (τ + 2)`. -/
def T (k : ℕ) (R : Type*) := Fin 3 → W k R

namespace T

variable {k : ℕ} {R : Type*} [CommRing R]

instance : AddCommGroup (T k R) := inferInstanceAs (AddCommGroup (Fin 3 → W k R))
instance : Module R (T k R) := inferInstanceAs (Module R (Fin 3 → W k R))

instance : Mul (T k R) := ⟨fun x y τ => x (τ + 1) * y (τ + 2)⟩

theorem mul_apply (x y : T k R) (τ : Fin 3) : (x * y) τ = x (τ + 1) * y (τ + 2) := rfl

@[simp] theorem add_apply (x y : T k R) (τ : Fin 3) : (x + y) τ = x τ + y τ := rfl
@[simp] theorem zero_apply (τ : Fin 3) : (0 : T k R) τ = 0 := rfl
@[simp] theorem smul_apply (c : R) (x : T k R) (τ : Fin 3) : (c • x) τ = c • x τ := rfl

omit [CommRing R] in
theorem ext {x y : T k R} (h : ∀ τ, x τ = y τ) : x = y := funext h

instance : NonUnitalNonAssocRing (T k R) :=
  { (inferInstance : AddCommGroup (T k R)), (inferInstance : Mul (T k R)) with
    left_distrib := fun x y z => T.ext fun τ => by
      simp only [mul_apply, add_apply, mul_add]
    right_distrib := fun x y z => T.ext fun τ => by
      simp only [mul_apply, add_apply, add_mul]
    zero_mul := fun x => T.ext fun τ => by simp only [mul_apply, zero_apply, zero_mul]
    mul_zero := fun x => T.ext fun τ => by simp only [mul_apply, zero_apply, mul_zero] }

instance : IsScalarTower R (T k R) (T k R) :=
  ⟨fun c x y => T.ext fun τ => by
    simp only [smul_eq_mul, mul_apply, smul_apply, smul_mul_assoc]⟩

instance : SMulCommClass R (T k R) (T k R) :=
  ⟨fun c x y => T.ext fun τ => by
    simp only [smul_eq_mul, mul_apply, smul_apply, mul_smul_comm]⟩

instance : Module.Free R (T k R) := inferInstanceAs (Module.Free R (Fin 3 → W k R))
instance : Module.Finite R (T k R) := inferInstanceAs (Module.Finite R (Fin 3 → W k R))

/-- Over a non-trivial ring, `T k R` is free of rank `3 k`. -/
theorem finrank_eq [Nontrivial R] : Module.finrank R (T k R) = 3 * k := by
  show Module.finrank R (Fin 3 → W k R) = 3 * k
  rw [Module.finrank_pi_fintype]
  simp [W.finrank_eq]

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → T k R) (τ : Fin 3) :
    (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ := by
  induction s using Finset.cons_induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_apply]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

/-- The element with the given components. -/
def mk (z : Fin 3 → W k R) : T k R := z

/-- The element with the single non-zero component `z` at the tag `σ`. -/
def single (σ : Fin 3) (z : W k R) : T k R := (Pi.single σ z : Fin 3 → W k R)

theorem single_apply (σ τ : Fin 3) (z : W k R) :
    (single σ z : T k R) τ = if τ = σ then z else 0 := by
  simp [single, Pi.single_apply]

/-- **Evaluation.**  Coordinate `τ` of the value of a planar tree in `T k R` is the value in the
commutative algebra `W k R` of the positionally tagged tree. -/
theorem lift_apply {X : Type*} (x : X → T k R) (w : FreeMagma X) : ∀ τ : Fin 3,
    (FreeMagma.lift x w) τ = FreeMagma.lift (fun p : X × Fin 3 => x p.1 p.2) (ptag w τ) := by
  induction w using FreeMagma.rec with
  | of a => intro τ; rfl
  | mul u v ihu ihv =>
    intro τ
    show (FreeMagma.lift x u * FreeMagma.lift x v) τ
      = FreeMagma.lift (fun p : X × Fin 3 => x p.1 p.2) (ptag u (τ + 1))
        * FreeMagma.lift (fun p : X × Fin 3 => x p.1 p.2) (ptag v (τ + 2))
    rw [mul_apply, ihu, ihv]

/-- Evaluation at elements with a single non-zero component: the value vanishes unless the
tagging `b` of the variables induces the positional tags of the tree. -/
theorem lift_single_apply {X : Type*} [DecidableEq X] (b : X → Fin 3) (y : X → W k R)
    (w : FreeMagma X) : ∀ τ : Fin 3, (FreeMagma.lift (fun i => (single (b i) (y i) : T k R)) w) τ
      = if tmap (fun i => (i, b i)) w = ptag w τ then FreeMagma.lift y w else 0 := by
  induction w using FreeMagma.rec with
  | of a =>
    intro τ
    show (single (b a) (y a) : T k R) τ
      = if FreeMagma.of (a, b a) = FreeMagma.of (a, τ) then y a else 0
    rw [single_apply]
    by_cases h : τ = b a
    · simp [h]
    · have hne : ¬ FreeMagma.of (a, b a) = FreeMagma.of (a, τ) := fun e => by
        injection e with e'
        exact h (Prod.mk.inj e').2.symm
      simp only [h, hne, ↓reduceIte]
  | mul u v ihu ihv =>
    intro τ
    show (FreeMagma.lift (fun i => (single (b i) (y i) : T k R)) u
        * FreeMagma.lift (fun i => (single (b i) (y i) : T k R)) v) τ
      = if FreeMagma.mul (tmap (fun i => (i, b i)) u) (tmap (fun i => (i, b i)) v)
          = FreeMagma.mul (ptag u (τ + 1)) (ptag v (τ + 2))
        then FreeMagma.lift y u * FreeMagma.lift y v else 0
    rw [mul_apply, ihu, ihv]
    by_cases h1 : tmap (fun i => (i, b i)) u = ptag u (τ + 1)
    · by_cases h2 : tmap (fun i => (i, b i)) v = ptag v (τ + 2)
      · simp [h1, h2]
      · have hne : ¬ FreeMagma.mul (tmap (fun i => (i, b i)) u) (tmap (fun i => (i, b i)) v)
            = FreeMagma.mul (ptag u (τ + 1)) (ptag v (τ + 2)) := fun e => by
          injection e with _ e2
          exact h2 e2
        simp only [h2, hne, ↓reduceIte, mul_zero]
    · have hne : ¬ FreeMagma.mul (tmap (fun i => (i, b i)) u) (tmap (fun i => (i, b i)) v)
          = FreeMagma.mul (ptag u (τ + 1)) (ptag v (τ + 2)) := fun e => by
        injection e with e1 _
        exact h1 e1
      simp only [h1, hne, ↓reduceIte, zero_mul]

end T

/-! ### Identities -/

section Identities

variable {R : Type*} [CommRing R] {k n : ℕ}

/-- A polynomial all of whose coefficients vanish is zero. -/
theorem eq_zero_of_coeff_eq_zero {X : Type*} {f : FreeNonUnitalNonAssocAlgebra R X}
    (h : ∀ w ∈ f.coeff.support, f.coeff w = 0) : f = 0 := by
  have h0 : f.coeff = 0 := Finsupp.support_eq_empty.mp
    (Finset.eq_empty_of_forall_notMem fun w hw => Finsupp.mem_support_iff.mp hw (h w hw))
  exact MonoidAlgebra.coeff_injective h0

/-- **Multilinear identities of the tagged algebra.**  Let `k ≥ 1` and `n ≤ k + 1`.  A
multilinear polynomial in `n` variables of the free non-associative algebra (no commutativity)
that vanishes identically on `T k R` is zero.  Here `R` is any commutative ring; `T k R` has rank
`3 k` when `R` is non-trivial (`T.finrank_eq`). -/
theorem multilinear_identity_of_T {f : FreeNonUnitalNonAssocAlgebra R (Fin n)} (hk : 0 < k)
    (hnk : n ≤ k + 1) (hf : IsMultilinear f)
    (hT : ∀ x : Fin n → T k R, FreeNonUnitalNonAssocAlgebra.lift R x f = 0) : f = 0 := by
  classical
  refine eq_zero_of_coeff_eq_zero fun w0 hw0 => ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- at most one variable: the only monomial is a single variable
    have hleaf : ∀ w ∈ f.coeff.support, ∃ a, w = FreeMagma.of a := by
      intro w hw
      cases w with
      | of a => exact ⟨a, rfl⟩
      | mul u v =>
        have := congrArg Multiset.card (hf _ hw)
        rw [card_leaves] at this
        simp [ni] at this
        omega
    have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    obtain ⟨a, rfl⟩ := hleaf w0 hw0
    have hS : f.coeff.support = {FreeMagma.of a} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hw0, fun w hw => by
        obtain ⟨a', rfl⟩ := hleaf w hw
        rw [Subsingleton.elim a' a]⟩
    have h0 : (FreeNonUnitalNonAssocAlgebra.lift R
        (fun _ : Fin n => (T.single 0 (W.e (⟨0, hk⟩ : Fin k)) : T k R)) f) 0
          (⟨0, hk⟩ : Fin k) = 0 := by
      rw [hT]; rfl
    rw [lift_eq_sum, hS, Finset.sum_singleton, T.smul_apply, W.smul_apply] at h0
    have h1 : (FreeMagma.lift (fun _ : Fin n => (T.single 0 (W.e (⟨0, hk⟩ : Fin k)) : T k R))
        (FreeMagma.of a)) 0 (⟨0, hk⟩ : Fin k) = 1 := by
      show (T.single 0 (W.e (⟨0, hk⟩ : Fin k)) : T k R) 0 (⟨0, hk⟩ : Fin k) = 1
      simp [T.single_apply, W.e_apply]
    rwa [h1, mul_one] at h0
  · obtain ⟨b, hb⟩ := exists_tagWord w0 (by rw [hf w0 hw0]; exact Finset.univ.nodup) 0
    -- the monomials whose positional tags are induced by `b`
    let g : FreeNonUnitalNonAssocAlgebra R (Fin n) :=
      MonoidAlgebra.ofCoeff (f.coeff.filter fun w => tmap (fun i => (i, b i)) w = ptag w 0)
    have hgc : ∀ w, g.coeff w
        = if tmap (fun i => (i, b i)) w = ptag w 0 then f.coeff w else 0 :=
      fun w => Finsupp.filter_apply _ _ _
    have hgs : g.coeff.support
        = f.coeff.support.filter fun w => tmap (fun i => (i, b i)) w = ptag w 0 :=
      Finsupp.support_filter _ _
    have hgm : IsMultilinear g := fun w hw =>
      hf w (Finset.mem_of_mem_filter w (hgs ▸ hw))
    have hgW : ∀ y : Fin n → W k R, FreeNonUnitalNonAssocAlgebra.lift R y g = 0 := by
      intro y
      have h0 : (FreeNonUnitalNonAssocAlgebra.lift R
          (fun i => (T.single (b i) (y i) : T k R)) f) 0 = 0 := by
        rw [hT]; rfl
      rw [lift_eq_sum, T.sum_apply] at h0
      rw [lift_eq_sum, hgs, Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h0
      rw [T.smul_apply, T.lift_single_apply, hgc]
      by_cases hc : tmap (fun i => (i, b i)) w = ptag w 0
      · simp [hc]
      · simp [hc]
    have hrig : ∀ w ∈ g.coeff.support, CommRel w w0 → w = w0 := by
      intro w hw hrel
      have hc : tmap (fun i => (i, b i)) w = ptag w 0 := by
        rw [hgs] at hw
        exact (Finset.mem_filter.mp hw).2
      have hrel' := hrel.tmap (fun i => (i, b i))
      rw [hc, hb] at hrel'
      exact (ptag_rigid w0 w 0 0 hrel').2
    have hcls := classSum_eq_zero hk hn hnk hgm hgW w0 (hf w0 hw0)
    rw [sum_commRel_eq_of_rigid g.coeff w0 hrig, hgc] at hcls
    simpa only [hb, ↓reduceIte] using hcls

/-- The same statement for the unital hull `Unitization R (T k R)`, which has rank `3 k + 1` when
`R` is non-trivial (`finrank_unitization_T`). -/
theorem multilinear_identity_of_unitization_T {f : FreeNonUnitalNonAssocAlgebra R (Fin n)}
    (hk : 0 < k) (hnk : n ≤ k + 1) (hf : IsMultilinear f)
    (hU : ∀ x : Fin n → Unitization R (T k R), FreeNonUnitalNonAssocAlgebra.lift R x f = 0) :
    f = 0 :=
  multilinear_identity_of_T hk hnk hf (lift_eq_zero_of_unitization hU)

/-- Over a non-trivial ring, the unitization of `T k R` is free of rank `3 k + 1`. -/
theorem finrank_unitization_T [Nontrivial R] :
    Module.finrank R (Unitization R (T k R)) = 3 * k + 1 := by
  rw [(Unitization.linearEquiv R R (T k R)).finrank_eq, Module.finrank_prod, T.finrank_eq,
    Module.finrank_self, add_comm]

end Identities

section General

variable {K : Type*} [Field K] {k : ℕ} {X : Type*}

/-- **Arbitrary identities of the tagged algebra.**  Let `K` be an infinite field (of any
characteristic) and `k ≥ 1`.  A polynomial of the free non-associative algebra (no commutativity;
any set of variables, not necessarily multilinear) all of whose monomials have degree at most
`k + 1` and which vanishes identically on `T k K`, of dimension `3 k`, is zero.

Unlike for the commutative algebra `W k K`, characteristic two is allowed: the classes of tagged
trees have no symmetries (`eq_of_commRel_of_tmap_fst`), so the multiplicities of
`classSum_eq_zero_of_card_ne_zero` are all equal to one. -/
theorem identity_of_T [Infinite K] (hk : 0 < k)
    {f : FreeNonUnitalNonAssocAlgebra K X}
    (hdeg : ∀ w ∈ f.coeff.support, Multiset.card (leaves w) ≤ k + 1)
    (hT : ∀ x : X → T k K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) : f = 0 := by
  classical
  refine eq_zero_of_coeff_eq_zero fun w0 hw0 => ?_
  have hφ : Function.Injective fun w : FreeMagma X => ptag w 0 := ptag_injective 0
  -- the polynomial of the tagged monomials, in the variables `(variable, tag)`
  let g : FreeNonUnitalNonAssocAlgebra K (X × Fin 3) :=
    MonoidAlgebra.ofCoeff (Finsupp.mapDomain (fun w : FreeMagma X => ptag w 0) f.coeff)
  have hgc : ∀ w, g.coeff (ptag w 0) = f.coeff w := fun w =>
    Finsupp.mapDomain_apply_of_injective hφ _ _
  have hgs : g.coeff.support = f.coeff.support.image fun w : FreeMagma X => ptag w 0 :=
    Finsupp.mapDomain_support_of_injective hφ _
  have hni : ∀ w ∈ f.coeff.support, ni w ≤ k := fun w hw => by
    have h := hdeg w hw
    rw [card_leaves] at h
    omega
  have hgdeg : ∀ s ∈ g.coeff.support, ni s ≤ k := by
    intro s hs
    rw [hgs] at hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    rw [ni_ptag]
    exact hni w hw
  have hgW : ∀ y : X × Fin 3 → W k K, FreeNonUnitalNonAssocAlgebra.lift K y g = 0 := by
    intro y
    have h0 : (FreeNonUnitalNonAssocAlgebra.lift K
        (fun a => (T.mk fun σ => y (a, σ) : T k K)) f) 0 = 0 := by
      rw [hT]; rfl
    rw [lift_eq_sum, T.sum_apply] at h0
    rw [lift_eq_sum, hgs, Finset.sum_image fun a _ b _ h => hφ h]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h0
    rw [hgc, T.smul_apply, T.lift_apply]
    rfl
  have hrig : ∀ s ∈ g.coeff.support, CommRel s (ptag w0 0) → s = ptag w0 0 := by
    intro s hs hrel
    rw [hgs] at hs
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hs
    rw [(ptag_rigid w0 w 0 0 hrel).2]
  -- every class met by `g` has exactly one labelling equivalent to the canonical annotation
  have hcard : ∀ s : FreeMagma (X × Fin 3), (∃ u ∈ g.coeff.support, CommRel u s) →
      ((((lab (range k) s).filter fun t => CommRel t (ann s 0 0)).card : ℕ) : K) ≠ 0 := by
    rintro s ⟨u, hu, hus⟩
    rw [hgs] at hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hs : ni s ≤ k := by rw [← hus.ni_eq, ni_ptag]; exact hni w hw
    have hone : ((lab (range k) s).filter fun t => CommRel t (ann s 0 0)).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨ann s 0 0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨ann_mem_lab hk hs, CommRel.refl _⟩, fun t ht => ?_⟩⟩
      obtain ⟨htl, hta⟩ := Finset.mem_filter.mp ht
      have hfst : tmap Prod.fst t = s := (mem_lab.mp htl).1
      exact eq_of_commRel_of_tmap_fst w 0 t (ann s 0 0) (by rw [hfst]; exact hus.symm)
        (by rw [hfst, tmap_fst_ann]) hta
    rw [hone, Nat.cast_one]
    exact one_ne_zero
  have hcls := classSum_eq_zero_of_card_ne_zero hk hgdeg hgW hcard (ptag w0 0)
    (by rw [ni_ptag]; exact hni w0 hw0)
  rwa [sum_commRel_eq_of_rigid g.coeff (ptag w0 0) hrig, hgc] at hcls

/-- The same statement for the unital hull `Unitization K (T k K)`, of dimension `3 k + 1`. -/
theorem identity_of_unitization_T [Infinite K] (hk : 0 < k)
    {f : FreeNonUnitalNonAssocAlgebra K X}
    (hdeg : ∀ w ∈ f.coeff.support, Multiset.card (leaves w) ≤ k + 1)
    (hU : ∀ x : X → Unitization K (T k K), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :
    f = 0 :=
  identity_of_T hk hdeg (lift_eq_zero_of_unitization hU)

end General

end TruthMines.IdentityFreeDimension
