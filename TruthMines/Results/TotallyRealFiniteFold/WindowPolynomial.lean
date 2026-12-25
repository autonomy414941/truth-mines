module

public import TruthMines.Results.TotallyRealFiniteFold.Arithmetic
public import TruthMines.Results.TotallyRealFiniteFold.Window

/-!
# Finite-fold compilation of the elliptic height test

The parameter and the output are the only free coordinates. At fixed values
the central pair, its Bézout coefficients and each neighboring pair lie in
bounded boxes. The remaining coordinate satisfies a monic quadratic.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Real

namespace FF

variable {α : Type*} {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

theorem ex_pair {p : (α → 𝓞 K) → 𝓞 K → 𝓞 K → Prop}
    (h : FF fun z : α ⊕ Fin 2 → 𝓞 K => p (z ∘ Sum.inl) (z (.inr 0)) (z (.inr 1)))
    (hb : ∀ x, ∃ B : InfinitePlace K → ℝ, ∀ a b, p x a b → ∀ v, sqSize a b v ≤ B v) :
    FF fun x => ∃ a b, p x a b := by
  let s := fun x (w : Fin 2 → 𝓞 K) => p x (w 0) (w 1)
  have hf (x : α → 𝓞 K) : {w | s x w}.Finite := by
    obtain ⟨B, hB⟩ := hb x
    apply (Set.Finite.pi' (fun _ : Fin 2 => finite_bounds (fun v => √(B v)))).subset
    intro w hw i v
    have hh := hB _ _ hw v
    rw [sqSize_eq] at hh
    apply Real.abs_le_sqrt
    fin_cases i
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hh
  apply FF.congr (project (s := s) h hf)
  exact fun _ => ⟨fun ⟨w, hw⟩ => ⟨_, _, hw⟩, fun ⟨a, b, hab⟩ => ⟨![a,b], hab⟩⟩

variable {j a b t r s : (α → 𝓞 K) → 𝓞 K}

omit [IsTotallyReal K] in
lemma chord (Q : EC K) (ha : PolyFn a) (hb : PolyFn b) (ht : PolyFn t)
    (hr : PolyFn r) (hs : PolyFn s) : FF fun z => Chord Q (a z) (b z) (t z) (r z) (s z) := by
  cases Q with
  | zero => exact trivial
  | some _ _ _ =>
    simp only [Chord]
    apply eq_field <;> fun_prop

theorem neighbor (Q : EC K) (hj : PolyFn j) (ha : PolyFn a) (hb : PolyFn b) (ht : PolyFn t) :
    FF fun z => Neighbor Q (j z) (a z) (b z) (t z) := by
  unfold Neighbor
  apply ex_pair
  · have hf := (ha.pow 2).add (hb.pow 2)
    have hg : PolyFn (fun z : α ⊕ Fin 2 → 𝓞 K => z (.inr 0) ^ 2 + z (.inr 1) ^ 2) := by fun_prop
    apply FF.and (chord Q (ha.reindex Sum.inl) (hb.reindex Sum.inl) (ht.reindex Sum.inl)
      (PolyFn.proj _) (PolyFn.proj _))
    simpa only [forall_and, sqSize, map_one, map_mul, map_pow, map_add] using
      (below (PolyFn.const 1) hg).and
        (below (hg.pow (places K)) (((hf.pow (places K)).mul hj).reindex Sum.inl))
  · intro z
    obtain ⟨L, hl, he⟩ := upper (fun v => ev v (j z))
    exact ⟨fun v => sqSize (a z) (b z) v * L, fun _ _ h v =>
      neighbor_bound hl (he v) (h.2 v).2⟩

lemma primitive (ha : PolyFn a) (hb : PolyFn b) :
    FF fun z => ∃ u w, Primitive (a z) (b z) u w := by
  apply ex_pair
  · have hf := (ha.pow 2).add (hb.pow 2)
    have hg : PolyFn (fun z : α ⊕ Fin 2 → 𝓞 K => z (.inr 0) ^ 2 + z (.inr 1) ^ 2) := by fun_prop
    unfold Primitive
    apply FF.and
    · exact FF.eq (((ha.reindex Sum.inl).mul (PolyFn.proj _)).add
        ((hb.reindex Sum.inl).mul (PolyFn.proj _))) (PolyFn.const 1)
    simpa only [forall_and, sqSize, map_one, map_mul, map_ofNat, map_pow, map_add] using
      (below (PolyFn.const 1) (hf.reindex Sum.inl)).and
        (below hg (((PolyFn.const 4).mul hf).reindex Sum.inl))
  · exact fun z => ⟨fun v => 4 * sqSize (a z) (b z) v, fun _ _ h v => (h.2 v).2⟩

lemma translates (S : Finset (EC K)) (hj : PolyFn j) (ha : PolyFn a) (hb : PolyFn b) :
    FF fun z => ∃ y, Cubic (a z) (b z) y ∧
      ∀ Q : S, Neighbor Q.val (j z) (a z) (b z) y := by
  apply FF.ex
  · apply FF.and
    · unfold Cubic
      have hf : PolyFn fun z => a z ^ 3 * b z - 25 * a z * b z ^ 3 := by fun_prop
      exact FF.eq ((PolyFn.proj _).pow 2) (hf.reindex Sum.inl)
    · apply FF.all
      intro Q
      exact neighbor Q.val (hj.reindex Sum.inl) (ha.reindex Sum.inl) (hb.reindex Sum.inl)
        (PolyFn.proj _)
  · intro z
    let d := a z ^ 3 * b z - 25 * a z * b z ^ 3
    apply (finite_bounds (fun v => √(ev v d))).subset
    intro y hy v
    exact Real.abs_le_sqrt (le_of_eq (by rw [← map_pow, show y ^ 2 = d from hy.1]))

/-- The window constraints compile into one finite-fold equation. -/
theorem window (S : Finset (EC K)) {f : (α → 𝓞 K) → 𝓞 K} (hj : PolyFn j) (hf : PolyFn f) :
    FF fun z => Window S (j z) (f z) := by
  let p := fun z (a b : 𝓞 K) => f z = a ^ 2 + b ^ 2 ∧ (∃ u w, Primitive a b u w) ∧
      ∃ y, Cubic a b y ∧ ∀ Q : S, Neighbor Q.val (j z) a b y
  have hh : FF fun z => ∃ a b, p z a b := by
    apply ex_pair
    · unfold p
      refine FF.and (FF.eq (hf.reindex Sum.inl) ?_)
        (FF.and (primitive (PolyFn.proj _) (PolyFn.proj _))
          (translates S (hj.reindex Sum.inl) (PolyFn.proj _) (PolyFn.proj _)))
      fun_prop
    · exact fun z => ⟨fun v => ev v (f z), fun _ _ h v => le_of_eq (congrArg (ev v) h.1.symm)⟩
  apply hh.congr
  intro z
  constructor
  · rintro ⟨a, b, he, ⟨u, w, hu⟩, t, ht, h⟩
    exact ⟨a, b, u, w, t, he, hu, ht, h⟩
  · rintro ⟨a, b, u, w, t, he, hu, ht, h⟩
    exact ⟨a, b, he, ⟨u, w, hu⟩, t, ht, h⟩

end FF

end TruthMines.Results.TotallyRealFiniteFold
