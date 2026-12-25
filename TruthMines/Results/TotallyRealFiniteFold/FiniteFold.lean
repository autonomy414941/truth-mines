module

public import TruthMines.Results.TotallyRealFiniteFold.Polynomial
public import TruthMines.Results.TotallyRealFiniteFold.Embeddings
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite-fold representation by one polynomial

The finiteness clause counts the complete tuple of variables. Projection
therefore requires a proof of finiteness of the projected fibers, even
when the predicate being projected already has a finite-fold definition.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open MvPolynomial NumberField

variable {α β γ : Type*} {R : Type*} [CommRing R]

/-- A polynomial in the joint input and witness tuple. -/
def Joint (q : (α → R) → (β → R) → R) : Prop :=
  PolyFn (fun z : α ⊕ β → R => q (z ∘ Sum.inl) (z ∘ Sum.inr))

def FF (p : (α → R) → Prop) : Prop :=
  ∃ (m : ℕ) (q : (α → R) → (Fin m → R) → R), Joint q ∧
    ∀ x, (p x ↔ ∃ w, q x w = 0) ∧ {w | q x w = 0}.Finite

lemma Joint.comp {q : (α → R) → (β → R) → R} (hq : Joint q)
    {f : (γ → R) → α → R} {g : (γ → R) → β → R}
    (hf : ∀ i, PolyFn fun z => f z i) (hg : ∀ i, PolyFn fun z => g z i) :
    PolyFn fun z => q (f z) (g z) := by
  unfold Joint at hq
  exact hq.comp (u := fun z => Sum.elim (f z) (g z)) (by rintro (i|i); exact hf i; exact hg i)

omit [CommRing R] in
lemma finite_combined {p : (α → R) → (β → R) → Prop}
    (hf : {x | ∃ y, p x y}.Finite) (hg : ∀ x, {y | p x y}.Finite) :
    {z : α ⊕ β → R | p (z ∘ Sum.inl) (z ∘ Sum.inr)}.Finite := by
  apply (hf.biUnion fun x _ => (hg x).image (Sum.elim x)).subset
  intro z hz
  exact Set.mem_iUnion₂.mpr ⟨z ∘ Sum.inl, ⟨_, hz⟩, z ∘ Sum.inr, hz, by
    funext i; cases i <;> rfl⟩

namespace FF

variable {p r : (α → R) → Prop}

theorem mk [Finite β] (q : (α → R) → (β → R) → R) (hq : Joint q)
    (h : ∀ x, (p x ↔ ∃ w, q x w = 0) ∧ {w | q x w = 0}.Finite) : FF p := by
  let := Fintype.ofFinite β
  let e := Fintype.equivFin β
  refine ⟨Fintype.card β, fun x w => q x (w ∘ e), ?_, fun x => ⟨?_, ?_⟩⟩
  · exact hq.comp (fun i => PolyFn.proj (Sum.inl i)) (fun i => PolyFn.proj (Sum.inr (e i)))
  · rw [(h x).1]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w ∘ e.symm, by simpa [Function.comp_def] using hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨_, hw⟩
  · apply ((h x).2.image (fun w => w ∘ e.symm)).subset
    exact fun w hw => ⟨w ∘ e, hw, by ext i; simp⟩

theorem polynomial (h : FF p) :
    ∃ (m : ℕ) (P : MvPolynomial (α ⊕ Fin m) R), ∀ x,
      (p x ↔ ∃ w, eval (Sum.elim x w) P = 0) ∧ {w | eval (Sum.elim x w) P = 0}.Finite := by
  obtain ⟨m, q, ⟨P, hp⟩, h⟩ := h
  refine ⟨m, P, fun x => ?_⟩
  have he (w : Fin m → R) : eval (Sum.elim x w) P = q x w := hp _
  simp only [he]
  exact h x

theorem congr (h : FF p) (e : ∀ x, p x ↔ r x) : FF r :=
  (show p = r from funext (fun x => propext (e x))) ▸ h

theorem comp (h : FF p) {f : (β → R) → α → R}
    (hf : ∀ i, PolyFn (fun x => f x i)) : FF (fun x => p (f x)) := by
  obtain ⟨m, q, hq, h⟩ := h
  refine ⟨m, fun x w => q (f x) w, ?_, fun x => h (f x)⟩
  exact hq.comp (fun i => (hf i).reindex Sum.inl) (fun j => PolyFn.proj (Sum.inr j))

theorem eq {f g : (α → R) → R} (hf : PolyFn f) (hg : PolyFn g) :
    FF fun x => f x = g x := by
  refine ⟨0, fun x _ => f x - g x, (hf.sub hg).reindex Sum.inl, fun x => ?_⟩
  exact ⟨by simp [sub_eq_zero], Set.toFinite _⟩

theorem trivial : FF (fun _ : α → R => True) :=
  (eq (PolyFn.const (0 : R)) (PolyFn.const 0)).congr (by simp)

theorem project [Finite β] {s : (α → R) → (β → R) → Prop}
    (h : FF fun z : α ⊕ β → R => s (z ∘ Sum.inl) (z ∘ Sum.inr))
    (hf : ∀ x, {y | s x y}.Finite) : FF fun x => ∃ y, s x y := by
  obtain ⟨m, q, hq, h⟩ := h
  refine mk (fun x (w : β ⊕ Fin m → R) => q (Sum.elim x (w ∘ Sum.inl)) (w ∘ Sum.inr))
    ?_ (fun x => ⟨?_, ?_⟩)
  · apply Joint.comp hq
    · rintro (i | j)
      · exact PolyFn.proj (Sum.inl i)
      · exact PolyFn.proj (Sum.inr (Sum.inl j))
    · exact fun j => PolyFn.proj (Sum.inr (Sum.inr j))
  · constructor
    · rintro ⟨y, hy⟩
      obtain ⟨w, hw⟩ := (h (Sum.elim x y)).1.mp hy
      exact ⟨Sum.elim y w, hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w ∘ Sum.inl, (h (Sum.elim x (w ∘ Sum.inl))).1.mpr ⟨_, hw⟩⟩
  · apply finite_combined (p := fun y w => q (Sum.elim x y) w = 0)
    · exact (hf x).subset fun y hy => (h (Sum.elim x y)).1.mpr hy
    · exact fun y => (h (Sum.elim x y)).2

theorem ex {s : (α → R) → R → Prop}
    (h : FF fun z : α ⊕ Unit → R => s (z ∘ Sum.inl) (z (Sum.inr ())))
    (hf : ∀ x, {y | s x y}.Finite) : FF fun x => ∃ y, s x y := by
  have hf' (x : α → R) : {w : Unit → R | s x (w ())}.Finite :=
    ((hf x).image (fun y (_ : Unit) => y)).subset fun w hw =>
      ⟨w (), hw, funext fun i => by cases i; rfl⟩
  apply FF.congr (project (s := fun x (w : Unit → R) => s x (w ())) h hf')
  exact fun _ => ⟨fun ⟨w, hw⟩ => ⟨_, hw⟩, fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩⟩

section

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

private lemma zero_iff (a b : 𝓞 K) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  constructor
  · intro h
    have hh := congrArg (ev v) h
    rw [map_add, map_pow, map_pow, map_zero] at hh
    rw [← (ev_injective v).eq_iff, ← (ev_injective v).eq_iff (a := b), map_zero]
    constructor <;> nlinarith [sq_nonneg (ev v a), sq_nonneg (ev v b)]
  · rintro ⟨rfl, rfl⟩
    simp

theorem and {p r : (α → 𝓞 K) → Prop} (hp : FF p) (hr : FF r) :
    FF fun x => p x ∧ r x := by
  obtain ⟨m, f, hf, he⟩ := hp
  obtain ⟨n, g, hg, hd⟩ := hr
  refine mk (fun x (w : Fin m ⊕ Fin n → 𝓞 K) =>
    f x (w ∘ Sum.inl) ^ 2 + g x (w ∘ Sum.inr) ^ 2) ?_ (fun x => ⟨?_, ?_⟩)
  · exact ((hf.comp (fun i => PolyFn.proj (Sum.inl i)) (fun j => PolyFn.proj (Sum.inr (Sum.inl j)))).pow 2).add
      ((hg.comp (fun i => PolyFn.proj (Sum.inl i)) (fun j => PolyFn.proj (Sum.inr (Sum.inr j)))).pow 2)
  · constructor
    · rintro ⟨hp, hr⟩
      obtain ⟨u, hu⟩ := (he x).1.mp hp
      obtain ⟨v, hv⟩ := (hd x).1.mp hr
      exact ⟨Sum.elim u v, (zero_iff ..).mpr ⟨hu, hv⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨hu, hv⟩ := (zero_iff ..).mp hw
      exact ⟨(he x).1.mpr ⟨_, hu⟩, (hd x).1.mpr ⟨_, hv⟩⟩
  · simp only [zero_iff]
    exact finite_combined (p := fun u v => f x u = 0 ∧ g x v = 0)
      ((he x).2.subset fun _ ⟨_, h, _⟩ => h) (fun _ => (hd x).2.subset fun _ h => h.2)

theorem all {ι : Type*} [Finite ι] {p : ι → (α → 𝓞 K) → Prop}
    (h : ∀ i, FF (p i)) : FF fun x => ∀ i, p i x := by
  classical
  let := Fintype.ofFinite ι
  suffices hh : ∀ s : Finset ι, FF (fun x => ∀ i ∈ s, p i x) by simpa using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (trivial (α := α) (R := 𝓞 K))
  | insert i s _ ih => simpa only [Finset.forall_mem_insert] using (h i).and ih

end

end FF

end TruthMines.Results.TotallyRealFiniteFold
