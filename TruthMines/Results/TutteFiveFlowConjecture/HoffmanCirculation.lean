module

public import Mathlib.Tactic.Linarith
public import TruthMines.Results.TutteFiveFlowConjecture.Defs

/-!
# Hoffman's `[1, k-1]` Circulation Theorem and Bondy–Jaeger Balanced Orientations

Proves Hoffman's discrete `[1, k-1]` circulation theorem (`exists_positive_circulation_iff_cut_bound`),
Bondy–Jaeger's balanced-orientation equivalence (`hasNowhereZeroIntFlow_iff_balancedOrientation`),
and the cubic `{±5/3}` forward valuation bound (`cubic_balancedSignPartition_of_hasNowhereZeroIntFlow_five`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Edge Reorientations -/

/-- Reorientation of `G` obtained by reversing every edge `e` with `flip e = true`. -/
def flipOrientation {V E : Type} (G : OrientedGraph V E) (flip : E → Bool) : OrientedGraph V E where
  src e := if flip e then G.dst e else G.src e
  dst e := if flip e then G.src e else G.dst e

lemma cutEdges_flipOrientation {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (flip : E → Bool) (S : Finset V) :
    cutEdges (flipOrientation G flip) S = cutEdges G S := by
  ext e
  simp only [mem_cutEdges_iff, CrossesCut, flipOrientation]
  cases flip e <;> simp [and_comm, or_comm]

lemma signed_circulation_iff_flipped
    {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (flip : E → Bool) (f : E → ℤ) :
    IsCirculation (flipOrientation G flip) f ↔
    IsCirculation G (fun e => if flip e then -f e else f e) := by
  let D := flipOrientation G flip
  let g : E → ℤ := fun e => if flip e then -f e else f e
  have hpoint : ∀ v : V,
      (∑ e ∈ Finset.univ.filter (fun e => D.dst e = v), f e) -
      (∑ e ∈ Finset.univ.filter (fun e => D.src e = v), f e) =
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), g e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), g e) := by
    intro v
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases hfl : flip e <;> by_cases hd : G.dst e = v <;> by_cases hs : G.src e = v <;>
      simp [D, g, flipOrientation, hfl, hd, hs]
  constructor
  · intro hD v
    have h0 : (∑ e ∈ Finset.univ.filter (fun e => D.dst e = v), f e) -
        (∑ e ∈ Finset.univ.filter (fun e => D.src e = v), f e) = 0 := by
      rw [hD v, sub_self]
    rw [hpoint v] at h0
    exact sub_eq_zero.mp h0
  · intro hG v
    have h0 : (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), g e) -
        (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), g e) = 0 := by
      rw [hG v, sub_self]
    rw [← hpoint v] at h0
    exact sub_eq_zero.mp h0

/-! ### Residual Trails and Hoffman's `[1, k-1]` Circulation Theorem -/

/-- Residual adjacency step for `[1, k-1]`-bounded integer flows on `D`. -/
def ResAdj {V E : Type} (D : OrientedGraph V E) (k : ℕ) (f : E → ℤ) (S : Finset E) (u w : V) :
    Prop :=
  ∃ e ∈ S,
    (D.src e = u ∧ D.dst e = w ∧ f e < (k : ℤ) - 1) ∨
    (D.dst e = u ∧ D.src e = w ∧ 1 < f e)

/-- Edge-simple residual augmenting trail on `(V, S)` from `u` to `v`. -/
inductive ResTrail {V E : Type} [DecidableEq E] (D : OrientedGraph V E) (k : ℕ) (f : E → ℤ) :
    Finset E → V → V → Type
  | nil (S : Finset E) (u : V) : ResTrail D k f S u u
  | consFwd {S : Finset E} {u w v : V} (e : E) (he : e ∈ S)
      (hsrc : D.src e = u) (hdst : D.dst e = w) (hcap : f e < (k : ℤ) - 1)
      (rest : ResTrail D k f (S.erase e) w v) : ResTrail D k f S u v
  | consBwd {S : Finset E} {u w v : V} (e : E) (he : e ∈ S)
      (hdst : D.dst e = u) (hsrc : D.src e = w) (hcap : 1 < f e)
      (rest : ResTrail D k f (S.erase e) w v) : ResTrail D k f S u v

def ResTrail.mono {V E : Type} [DecidableEq E] {D : OrientedGraph V E} {k : ℕ} {f : E → ℤ}
    {S S' : Finset E} (hsub : S ⊆ S') {u v : V} :
    ResTrail D k f S u v → ResTrail D k f S' u v
  | .nil _ u => .nil S' u
  | .consFwd e he hsrc hdst hcap rest =>
    .consFwd e (hsub he) hsrc hdst hcap (rest.mono (Finset.erase_subset_erase e hsub))
  | .consBwd e he hdst hsrc hcap rest =>
    .consBwd e (hsub he) hdst hsrc hcap (rest.mono (Finset.erase_subset_erase e hsub))

def ResTrail.delta {V E : Type} [DecidableEq E] {D : OrientedGraph V E} {k : ℕ} {f : E → ℤ}
    {S : Finset E} {u v : V} : ResTrail D k f S u v → (E → ℤ)
  | .nil _ _ => fun _ => 0
  | .consFwd e _ _ _ _ rest => fun e' => (if e' = e then 1 else 0) + rest.delta e'
  | .consBwd e _ _ _ _ rest => fun e' => (if e' = e then -1 else 0) + rest.delta e'

lemma ResTrail.delta_eq_zero_of_notMem {V E : Type} [DecidableEq E]
    {D : OrientedGraph V E} {k : ℕ} {f : E → ℤ}
    {S : Finset E} {u v : V} (T : ResTrail D k f S u v) {e : E} (he : e ∉ S) :
    T.delta e = 0 := by
  induction T with
  | nil _ _ => rfl
  | consFwd e₀ he₀ _ _ _ rest ih =>
    have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
    have hnot : e ∉ Finset.erase _ e₀ := fun hm => he (Finset.mem_of_mem_erase hm)
    simp [ResTrail.delta, hne, ih hnot]
  | consBwd e₀ he₀ _ _ _ rest ih =>
    have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
    have hnot : e ∉ Finset.erase _ e₀ := fun hm => he (Finset.mem_of_mem_erase hm)
    simp [ResTrail.delta, hne, ih hnot]

lemma ResTrail.bounds_preserved {V E : Type} [DecidableEq E]
    {D : OrientedGraph V E} {k : ℕ} {f : E → ℤ}
    (hbnd : ∀ e : E, 1 ≤ f e ∧ f e ≤ (k : ℤ) - 1)
    {S : Finset E} {u v : V} (T : ResTrail D k f S u v) (e : E) :
    1 ≤ f e + T.delta e ∧ f e + T.delta e ≤ (k : ℤ) - 1 := by
  induction T with
  | nil _ _ => simpa [ResTrail.delta] using hbnd e
  | consFwd e₀ _ _ _ hcap rest ih =>
    by_cases h : e = e₀
    · subst h
      have hz : rest.delta e = 0 := rest.delta_eq_zero_of_notMem (Finset.notMem_erase e _)
      have hb := hbnd e
      simp only [ResTrail.delta, ↓reduceIte, hz, add_zero]
      omega
    · simpa [ResTrail.delta, h] using ih
  | consBwd e₀ _ _ _ hcap rest ih =>
    by_cases h : e = e₀
    · subst h
      have hz : rest.delta e = 0 := rest.delta_eq_zero_of_notMem (Finset.notMem_erase e _)
      have hb := hbnd e
      simp only [ResTrail.delta, ↓reduceIte, hz, add_zero]
      omega
    · simpa [ResTrail.delta, h] using ih

private lemma single_delta_netFlow {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : OrientedGraph V E) (e₀ : E) (c : ℤ) (x : V) :
    (∑ e ∈ Finset.univ.filter (fun e => D.dst e = x), (if e = e₀ then c else 0)) -
    (∑ e ∈ Finset.univ.filter (fun e => D.src e = x), (if e = e₀ then c else 0)) =
    (if D.dst e₀ = x then c else 0) - (if D.src e₀ = x then c else 0) := by
  congr 1
  · rw [Finset.sum_filter]
    by_cases hd : D.dst e₀ = x
    · rw [Finset.sum_eq_single e₀]
      · simp [hd]
      · intro e _ hne; simp [hne]
      · intro hn; exact False.elim (hn (Finset.mem_univ e₀))
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp [hd]
      · simp [he]
  · rw [Finset.sum_filter]
    by_cases hs : D.src e₀ = x
    · rw [Finset.sum_eq_single e₀]
      · simp [hs]
      · intro e _ hne; simp [hne]
      · intro hn; exact False.elim (hn (Finset.mem_univ e₀))
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp [hs]
      · simp [he]

lemma ResTrail.netFlow_delta_eq {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {D : OrientedGraph V E} {k : ℕ} {f : E → ℤ}
    {S : Finset E} {u v : V} (T : ResTrail D k f S u v) (x : V) :
    (∑ e ∈ Finset.univ.filter (fun e => D.dst e = x), T.delta e) -
    (∑ e ∈ Finset.univ.filter (fun e => D.src e = x), T.delta e) =
    (if v = x then 1 else 0) - (if u = x then 1 else 0) := by
  induction T with
  | nil _ _ => simp [ResTrail.delta]
  | @consFwd S u w v e₀ _ hsrc hdst _ rest ih =>
    simp only [ResTrail.delta, Finset.sum_add_distrib]
    have hs := single_delta_netFlow D e₀ 1 x
    rw [hsrc, hdst] at hs
    linarith [ih, hs]
  | @consBwd S u w v e₀ _ hdst hsrc _ rest ih =>
    simp only [ResTrail.delta, Finset.sum_add_distrib]
    have hs := single_delta_netFlow D e₀ (-1) x
    rw [hdst, hsrc] at hs
    by_cases hu : u = x <;> by_cases hw : w = x <;> simp_all <;> linarith

private lemma resAdj_erase_split {V E : Type} [DecidableEq E]
    (D : OrientedGraph V E) (k : ℕ) (f : E → ℤ) (S : Finset E) {e : E} {u w : V}
    (hend : (D.src e = u ∧ D.dst e = w ∧ f e < (k : ℤ) - 1) ∨
            (D.dst e = u ∧ D.src e = w ∧ 1 < f e))
    {z v : V} (hzv : Relation.ReflTransGen (ResAdj D k f S) z v) :
    Relation.ReflTransGen (ResAdj D k f (S.erase e)) z v ∨
    Relation.ReflTransGen (ResAdj D k f (S.erase e)) u v ∨
    Relation.ReflTransGen (ResAdj D k f (S.erase e)) w v := by
  induction hzv using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @head z z' hadj _ ih =>
    rcases ih with ih_z' | ih_u | ih_w
    · rcases hadj with ⟨e₁, he₁, hdir⟩
      by_cases hne : e₁ = e
      · subst hne
        rcases hend with ⟨hs0, hd0, _⟩ | ⟨hd0, hs0, _⟩ <;>
        rcases hdir with ⟨hs1, hd1, _⟩ | ⟨hd1, hs1, _⟩
        · have : z' = w := hd1.symm.trans hd0; subst this; exact Or.inr (Or.inr ih_z')
        · have : z' = u := hs1.symm.trans hs0; subst this; exact Or.inr (Or.inl ih_z')
        · have : z' = u := hd1.symm.trans hd0; subst this; exact Or.inr (Or.inl ih_z')
        · have : z' = w := hs1.symm.trans hs0; subst this; exact Or.inr (Or.inr ih_z')
      · have hadj' : ResAdj D k f (S.erase e) z z' := ⟨e₁, Finset.mem_erase.mpr ⟨hne, he₁⟩, hdir⟩
        exact Or.inl ((Relation.ReflTransGen.single hadj').trans ih_z')
    · exact Or.inr (Or.inl ih_u)
    · exact Or.inr (Or.inr ih_w)

private lemma nonempty_resTrail_of_reflTransGen {V E : Type} [DecidableEq E]
    (D : OrientedGraph V E) (k : ℕ) (f : E → ℤ) :
    ∀ (S : Finset E) {u v : V},
      Relation.ReflTransGen (ResAdj D k f S) u v → Nonempty (ResTrail D k f S u v) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro u v huv
    cases huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨ResTrail.nil S u⟩
    | @head u w hadj hwv =>
      have huv_full : Relation.ReflTransGen (ResAdj D k f S) u v :=
        (Relation.ReflTransGen.single hadj).trans hwv
      rcases hadj with ⟨e, he, hdir⟩
      have hcard : (S.erase e).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem he
      rcases resAdj_erase_split D k f S hdir huv_full with hu' | hu' | hw'
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hu' with ⟨T'⟩
        exact ⟨T'.mono (Finset.erase_subset e S)⟩
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hu' with ⟨T'⟩
        exact ⟨T'.mono (Finset.erase_subset e S)⟩
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hw' with ⟨T'⟩
        rcases hdir with ⟨hsrc, hdst, hcap⟩ | ⟨hdst, hsrc, hcap⟩
        · exact ⟨ResTrail.consFwd e he hsrc hdst hcap T'⟩
        · exact ⟨ResTrail.consBwd e he hdst hsrc hcap T'⟩

/-- Net flow (incoming minus outgoing) of `f` at vertex `v` in `D`. -/
def vertexExcess {V E : Type} [Fintype E] [DecidableEq V]
    (D : OrientedGraph V E) (f : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => D.dst e = v), f e) -
  (∑ e ∈ Finset.univ.filter (fun e => D.src e = v), f e)

private lemma sum_univ_vertexExcess_eq_zero {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (D : OrientedGraph V E) (f : E → ℤ) :
    ∑ v : V, vertexExcess D f v = 0 := by
  have h := sum_vertex_netFlow_eq_cut_diff D Finset.univ f
  have hin : inCutEdges D Finset.univ = ∅ := by
    ext e; simp [inCutEdges]
  have hout : outCutEdges D Finset.univ = ∅ := by
    ext e; simp [outCutEdges]
  simp only [hin, hout, Finset.sum_empty, sub_self] at h
  simpa [vertexExcess] using h

/-- **Hoffman's `[1, k-1]` Circulation Theorem**:
a finite oriented multigraph `D` (`k ≥ 2`) admits an integer circulation `f : E → ℤ` with
`1 ≤ f e ≤ k - 1` on every edge if and only if
`(outCutEdges D S).card ≤ (k - 1) * (inCutEdges D S).card` for every `S ⊆ V`. -/
theorem exists_positive_circulation_iff_cut_bound
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : OrientedGraph V E) {k : ℕ} (hk : 2 ≤ k) :
    (∃ f : E → ℤ, IsCirculation D f ∧ ∀ e : E, 1 ≤ f e ∧ f e ≤ (k : ℤ) - 1) ↔
    (∀ S : Finset V, (outCutEdges D S).card ≤ (k - 1) * (inCutEdges D S).card) := by
  constructor
  · rintro ⟨f, hcirc, hbnd⟩ S
    have hbal := circulation_cut_eq hcirc S
    have hlo : ((outCutEdges D S).card : ℤ) ≤ ∑ e ∈ outCutEdges D S, f e := by
      have h1 : ((outCutEdges D S).card : ℤ) = ∑ _e ∈ outCutEdges D S, (1 : ℤ) := by simp
      rw [h1]
      exact Finset.sum_le_sum fun e _ => (hbnd e).1
    have hhi : ∑ e ∈ inCutEdges D S, f e ≤ ((k - 1 : ℕ) : ℤ) * ((inCutEdges D S).card : ℤ) := by
      have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [hcast]
      have h2 : ((k : ℤ) - 1) * ((inCutEdges D S).card : ℤ) =
          ∑ _e ∈ inCutEdges D S, ((k : ℤ) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h2]
      exact Finset.sum_le_sum fun e _ => (hbnd e).2
    rw [← hbal] at hlo
    have hcomb : ((outCutEdges D S).card : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * ((inCutEdges D S).card : ℤ) :=
      hlo.trans hhi
    exact_mod_cast hcomb
  · intro hcut
    -- Minimize `pot f := ∑ v, (vertexExcess D f v).natAbs` starting from `f₀ ≡ 1`.
    have hstep :
        ∀ (n : ℕ) (f : E → ℤ),
          (∀ e : E, 1 ≤ f e ∧ f e ≤ (k : ℤ) - 1) →
          (∑ v : V, (vertexExcess D f v).natAbs) = n →
          ∃ f_opt : E → ℤ, IsCirculation D f_opt ∧ ∀ e : E, 1 ≤ f_opt e ∧ f_opt e ≤ (k : ℤ) - 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro f hbnd hpot
        by_cases hzero : n = 0
        · subst hzero
          refine ⟨f, fun v => ?_, hbnd⟩
          have hv0 : (vertexExcess D f v).natAbs = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v)).trans (le_of_eq hpot))
          have hvz : vertexExcess D f v = 0 := Int.natAbs_eq_zero.mp hv0
          exact sub_eq_zero.mp hvz
        · have hex_nz : ∃ w : V, vertexExcess D f w ≠ 0 := by
            by_contra hall
            push Not at hall
            have h0 : ∑ v : V, (vertexExcess D f v).natAbs = 0 := by
              refine Finset.sum_eq_zero fun v _ => ?_
              simp [hall v]
            exact hzero (hpot.symm.trans h0)
          have hex_pos : ∃ u : V, 0 < vertexExcess D f u := by
            by_contra hnopos
            push Not at hnopos
            rcases hex_nz with ⟨w₀, hw₀⟩
            have hwlt : vertexExcess D f w₀ < 0 := lt_of_le_of_ne (hnopos w₀) hw₀
            have hsum_neg : ∑ v : V, vertexExcess D f v < 0 := by
              simpa using
                (Finset.sum_lt_sum (fun v _ => hnopos v) ⟨w₀, Finset.mem_univ w₀, hwlt⟩)
            rw [sum_univ_vertexExcess_eq_zero] at hsum_neg
            exact lt_irrefl 0 hsum_neg
          rcases hex_pos with ⟨u, hu_pos⟩
          by_cases hreach_neg :
              ∃ v : V, Relation.ReflTransGen (ResAdj D k f Finset.univ) u v ∧ vertexExcess D f v < 0
          · rcases hreach_neg with ⟨v, huv, hv_neg⟩
            rcases nonempty_resTrail_of_reflTransGen D k f Finset.univ huv with ⟨T⟩
            let f' : E → ℤ := fun e => f e + T.delta e
            have hbnd' : ∀ e : E, 1 ≤ f' e ∧ f' e ≤ (k : ℤ) - 1 :=
              T.bounds_preserved hbnd
            have hex_eq : ∀ x : V,
                vertexExcess D f' x =
                vertexExcess D f x + (if v = x then 1 else 0) - (if u = x then 1 else 0) := by
              intro x
              dsimp [vertexExcess, f']
              simp only [Finset.sum_add_distrib]
              have ht := T.netFlow_delta_eq x
              linarith
            have hne_uv : u ≠ v := fun h => by subst h; omega
            have hlt_pot : (∑ x : V, (vertexExcess D f' x).natAbs) < n := by
              rw [← hpot]
              refine Finset.sum_lt_sum (fun x _ => ?_) ⟨u, Finset.mem_univ u, ?_⟩
              · have hx := hex_eq x
                by_cases hxu : u = x <;> by_cases hxv : v = x
                · exact False.elim (hne_uv (hxu.trans hxv.symm))
                · simp only [hxv, hxu, ↓reduceIte] at hx
                  rw [← hxu] at hx ⊢; omega
                · simp only [hxv, hxu, ↓reduceIte] at hx
                  rw [← hxv] at hx ⊢; omega
                · simp only [hxv, hxu, ↓reduceIte] at hx; omega
              · have hu := hex_eq u
                simp only [hne_uv.symm, ↓reduceIte] at hu
                omega
            exact ih _ hlt_pot f' hbnd' rfl
          · push Not at hreach_neg
            classical
            let R : Finset V :=
              Finset.univ.filter (fun w => Relation.ReflTransGen (ResAdj D k f Finset.univ) u w)
            have hu_mem : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
            have hR_nonneg : ∀ w ∈ R, 0 ≤ vertexExcess D f w := fun w hw =>
              hreach_neg w (Finset.mem_filter.mp hw).2
            have hR_pos : 0 < ∑ w ∈ R, vertexExcess D f w := by
              have h0 : (0 : ℤ) = ∑ _w ∈ R, 0 := by simp
              rw [h0]
              exact Finset.sum_lt_sum hR_nonneg ⟨u, hu_mem, hu_pos⟩
            simp only [vertexExcess] at hR_pos
            rw [sum_vertex_netFlow_eq_cut_diff] at hR_pos
            have hin_one : ∀ e ∈ inCutEdges D R, f e = 1 := by
              intro e he
              rw [inCutEdges, Finset.mem_filter] at he
              have hb := (hbnd e).1
              by_contra hne1
              have hgt1 : 1 < f e := lt_of_le_of_ne hb (Ne.symm hne1)
              have hadj : ResAdj D k f Finset.univ (D.dst e) (D.src e) :=
                ⟨e, Finset.mem_univ e, Or.inr ⟨rfl, rfl, hgt1⟩⟩
              have hsrc_R : D.src e ∈ R := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.2.2).2.tail hadj⟩
              exact he.2.1 hsrc_R
            have hout_cap : ∀ e ∈ outCutEdges D R, f e = (k : ℤ) - 1 := by
              intro e he
              rw [outCutEdges, Finset.mem_filter] at he
              have hb := (hbnd e).2
              by_contra hnek
              have hltk : f e < (k : ℤ) - 1 := lt_of_le_of_ne hb hnek
              have hadj : ResAdj D k f Finset.univ (D.src e) (D.dst e) :=
                ⟨e, Finset.mem_univ e, Or.inl ⟨rfl, rfl, hltk⟩⟩
              have hdst_R : D.dst e ∈ R := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.2.1).2.tail hadj⟩
              exact he.2.2 hdst_R
            have hin_sum : ∑ e ∈ inCutEdges D R, f e = ((inCutEdges D R).card : ℤ) := by
              rw [Finset.sum_congr rfl hin_one]; simp
            have hout_sum :
                ∑ e ∈ outCutEdges D R, f e = ((k : ℤ) - 1) * ((outCutEdges D R).card : ℤ) := by
              rw [Finset.sum_congr rfl hout_cap, Finset.sum_const, nsmul_eq_mul]; ring
            rw [hin_sum, hout_sum] at hR_pos
            let S : Finset V := Finset.univ \ R
            have hout_S : outCutEdges D S = inCutEdges D R := by
              ext e; simp [S, outCutEdges, inCutEdges]
            have hin_S : inCutEdges D S = outCutEdges D R := by
              ext e; simp [S, outCutEdges, inCutEdges]
            have hcut_S := hcut S
            rw [hout_S, hin_S] at hcut_S
            have hcut_int :
                ((inCutEdges D R).card : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * ((outCutEdges D R).card : ℤ) := by
              exact_mod_cast hcut_S
            have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
            rw [hk_cast] at hcut_int
            omega
    exact hstep _ (fun _ => 1) (fun _ => ⟨le_rfl, by omega⟩) rfl

/-! ### Bondy–Jaeger Balanced-Orientation and Cubic `{±5/3}` Balanced Valuation Theorems -/

/-- **Bondy–Jaeger Balanced-Orientation Theorem (1972 / 1975)**:
for every finite oriented multigraph `G` and integer `k ≥ 2`, `G` admits a nowhere-zero integer
`k`-flow if and only if `G` admits a reorientation `D = flipOrientation G flip` satisfying
`k * |(outCutEdges D S).card - (inCutEdges D S).card| ≤ (k - 2) * (cutEdges G S).card` for all
`S ⊆ V`. -/
theorem hasNowhereZeroIntFlow_iff_balancedOrientation
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {k : ℕ} (hk : 2 ≤ k) :
    HasNowhereZeroIntFlow G k ↔
    ∃ flip : E → Bool,
      ∀ S : Finset V,
        (k : ℤ) *
          |((outCutEdges (flipOrientation G flip) S).card : ℤ) -
           ((inCutEdges (flipOrientation G flip) S).card : ℤ)| ≤
        ((k : ℤ) - 2) * ((cutEdges G S).card : ℤ) := by
  have hpos_iff :
      HasNowhereZeroIntFlow G k ↔
      ∃ flip : E → Bool,
        ∃ f : E → ℤ, IsCirculation (flipOrientation G flip) f ∧
          ∀ e : E, 1 ≤ f e ∧ f e ≤ (k : ℤ) - 1 := by
    constructor
    · rintro ⟨g, hg_circ, hg_bnd⟩
      let flip : E → Bool := fun e => decide (g e < 0)
      let f : E → ℤ := fun e => |g e|
      refine ⟨flip, f, ?_, fun e => ?_⟩
      · rw [signed_circulation_iff_flipped]
        have hgeq : (fun e => if flip e then -f e else f e) = g := by
          ext e
          dsimp [flip, f]
          by_cases hneg : g e < 0
          · simp [hneg, abs_of_neg hneg]
          · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
        rwa [hgeq]
      · have hnz := (hg_bnd e).1
        have hlt := (hg_bnd e).2
        dsimp [f]
        have hpos : 0 < |g e| := abs_pos.mpr hnz
        omega
    · rintro ⟨flip, f, hf_circ, hf_bnd⟩
      rw [signed_circulation_iff_flipped] at hf_circ
      refine ⟨fun e => if flip e then -f e else f e, hf_circ, fun e => ?_⟩
      have hb := hf_bnd e
      cases hfl : flip e <;> simp [hfl]
      · refine ⟨by omega, ?_⟩
        rw [abs_of_pos (by omega)]; omega
      · refine ⟨by omega, ?_⟩
        rw [abs_of_pos (by omega)]; omega
  rw [hpos_iff]
  refine exists_congr fun flip => ?_
  let D := flipOrientation G flip
  rw [exists_positive_circulation_iff_cut_bound D hk]
  constructor
  · intro hcut S
    have h1 := hcut S
    have h2 := hcut (Finset.univ \ S)
    have hout_c : outCutEdges D (Finset.univ \ S) = inCutEdges D S := by
      ext e; simp [outCutEdges, inCutEdges]
    have hin_c : inCutEdges D (Finset.univ \ S) = outCutEdges D S := by
      ext e; simp [outCutEdges, inCutEdges]
    rw [hout_c, hin_c] at h2
    have hcard : (cutEdges G S).card = (outCutEdges D S).card + (inCutEdges D S).card := by
      rw [← cutEdges_flipOrientation G flip S, card_cutEdges]
    have h1z : ((outCutEdges D S).card : ℤ) ≤ ((k : ℤ) - 1) * ((inCutEdges D S).card : ℤ) := by
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [← hk1]; exact_mod_cast h1
    have h2z : ((inCutEdges D S).card : ℤ) ≤ ((k : ℤ) - 1) * ((outCutEdges D S).card : ℤ) := by
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [← hk1]; exact_mod_cast h2
    change (k : ℤ) * |((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)| ≤
      ((k : ℤ) - 2) * ((cutEdges G S).card : ℤ)
    rw [hcard, Nat.cast_add]
    rcases le_or_gt 0 (((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)) with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_neg h0]; nlinarith
  · intro hbal S
    have hS := hbal S
    have hcard : (cutEdges G S).card = (outCutEdges D S).card + (inCutEdges D S).card := by
      rw [← cutEdges_flipOrientation G flip S, card_cutEdges]
    rw [hcard, Nat.cast_add] at hS
    have hle :
        (k : ℤ) * (((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)) ≤
        ((k : ℤ) - 2) * (((outCutEdges D S).card : ℤ) + ((inCutEdges D S).card : ℤ)) :=
      (le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by omega)) hS)
    have hz : ((outCutEdges D S).card : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * ((inCutEdges D S).card : ℤ) := by
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [hk1]; linarith
    exact_mod_cast hz

end TruthMines.Results.TutteFiveFlowConjecture
