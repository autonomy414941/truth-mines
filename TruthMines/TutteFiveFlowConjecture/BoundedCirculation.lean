import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.HoffmanCirculation

/-!
# Hoffman's General `[l(e), u(e)]` Lower/Upper-Bounded Integer Circulation Theorem

Proves Hoffman's general integer circulation criterion (`exists_bounded_circulation_iff_cut_le`)
for arbitrary edgewise integer lower and upper capacities `l, u : E → ℤ` satisfying `l e ≤ u e`:
a finite oriented multigraph `D` admits an integer circulation `h : E → ℤ` with
`l e ≤ h e ≤ u e` on every edge if and only if

  `∀ S : Finset V, ∑ e ∈ outCutEdges D S, l e ≤ ∑ e ∈ inCutEdges D S, u e`.

Unlike the uniform `[1, k-1]` specialization in `HoffmanCirculation.lean`, this theorem permits
mixed signed and zero-spanning intervals (`[-1, 1]`, `[0, 1]`, `[-1, 0]`, `[1, 1]`), providing
the exact necessary-and-sufficient engine for constructing residual circulations directly around
an arbitrary integer `4`-flow `f₀` (`F = f₀ + 2h` in `DoubleAugmentationFiveFlow.lean`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Residual adjacency step for `[l e, u e]`-bounded integer flows on `D`. -/
def BoundedResAdj {V E : Type} (D : OrientedGraph V E) (l u f : E → ℤ)
    (S : Finset E) (x y : V) : Prop :=
  ∃ e ∈ S,
    (D.src e = x ∧ D.dst e = y ∧ f e < u e) ∨
    (D.dst e = x ∧ D.src e = y ∧ l e < f e)

/-- Edge-simple residual augmenting trail on `(V, S)` for `[l, u]`-bounded flows. -/
inductive BoundedResTrail {V E : Type} [DecidableEq E]
    (D : OrientedGraph V E) (l u f : E → ℤ) : Finset E → V → V → Type
  | nil (S : Finset E) (x : V) : BoundedResTrail D l u f S x x
  | consFwd {S : Finset E} {x w y : V} (e : E) (he : e ∈ S)
      (hsrc : D.src e = x) (hdst : D.dst e = w) (hcap : f e < u e)
      (rest : BoundedResTrail D l u f (S.erase e) w y) : BoundedResTrail D l u f S x y
  | consBwd {S : Finset E} {x w y : V} (e : E) (he : e ∈ S)
      (hdst : D.dst e = x) (hsrc : D.src e = w) (hcap : l e < f e)
      (rest : BoundedResTrail D l u f (S.erase e) w y) : BoundedResTrail D l u f S x y

def BoundedResTrail.mono {V E : Type} [DecidableEq E]
    {D : OrientedGraph V E} {l u f : E → ℤ}
    {S S' : Finset E} (hsub : S ⊆ S') {x y : V} :
    BoundedResTrail D l u f S x y → BoundedResTrail D l u f S' x y
  | .nil _ x => .nil S' x
  | .consFwd e he hsrc hdst hcap rest =>
    .consFwd e (hsub he) hsrc hdst hcap (rest.mono (Finset.erase_subset_erase e hsub))
  | .consBwd e he hdst hsrc hcap rest =>
    .consBwd e (hsub he) hdst hsrc hcap (rest.mono (Finset.erase_subset_erase e hsub))

def BoundedResTrail.delta {V E : Type} [DecidableEq E]
    {D : OrientedGraph V E} {l u f : E → ℤ}
    {S : Finset E} {x y : V} : BoundedResTrail D l u f S x y → (E → ℤ)
  | .nil _ _ => fun _ => 0
  | .consFwd e _ _ _ _ rest => fun e' => (if e' = e then 1 else 0) + rest.delta e'
  | .consBwd e _ _ _ _ rest => fun e' => (if e' = e then -1 else 0) + rest.delta e'

lemma BoundedResTrail.delta_eq_zero_of_notMem {V E : Type} [DecidableEq E]
    {D : OrientedGraph V E} {l u f : E → ℤ}
    {S : Finset E} {x y : V} (T : BoundedResTrail D l u f S x y) {e : E} (he : e ∉ S) :
    T.delta e = 0 := by
  induction T with
  | nil _ _ => rfl
  | consFwd e₀ he₀ _ _ _ rest ih =>
    have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
    have hnot : e ∉ Finset.erase _ e₀ := fun hm => he (Finset.mem_of_mem_erase hm)
    simp [BoundedResTrail.delta, hne, ih hnot]
  | consBwd e₀ he₀ _ _ _ rest ih =>
    have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
    have hnot : e ∉ Finset.erase _ e₀ := fun hm => he (Finset.mem_of_mem_erase hm)
    simp [BoundedResTrail.delta, hne, ih hnot]

lemma BoundedResTrail.bounds_preserved {V E : Type} [DecidableEq E]
    {D : OrientedGraph V E} {l u f : E → ℤ}
    (hbnd : ∀ e : E, l e ≤ f e ∧ f e ≤ u e)
    {S : Finset E} {x y : V} (T : BoundedResTrail D l u f S x y) (e : E) :
    l e ≤ f e + T.delta e ∧ f e + T.delta e ≤ u e := by
  induction T with
  | nil _ _ => simpa [BoundedResTrail.delta] using hbnd e
  | consFwd e₀ _ _ _ hcap rest ih =>
    by_cases h : e = e₀
    · subst h
      have hz : rest.delta e = 0 := rest.delta_eq_zero_of_notMem (Finset.notMem_erase e _)
      have hb := hbnd e
      simp only [BoundedResTrail.delta, ↓reduceIte, hz, add_zero]
      omega
    · simpa [BoundedResTrail.delta, h] using ih
  | consBwd e₀ _ _ _ hcap rest ih =>
    by_cases h : e = e₀
    · subst h
      have hz : rest.delta e = 0 := rest.delta_eq_zero_of_notMem (Finset.notMem_erase e _)
      have hb := hbnd e
      simp only [BoundedResTrail.delta, ↓reduceIte, hz, add_zero]
      omega
    · simpa [BoundedResTrail.delta, h] using ih
private lemma single_delta_netFlow_bounded {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : OrientedGraph V E) (e₀ : E) (c : ℤ) (z : V) :
    (∑ e ∈ Finset.univ.filter (fun e => D.dst e = z), (if e = e₀ then c else 0)) -
    (∑ e ∈ Finset.univ.filter (fun e => D.src e = z), (if e = e₀ then c else 0)) =
    (if D.dst e₀ = z then c else 0) - (if D.src e₀ = z then c else 0) := by
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

lemma BoundedResTrail.netFlow_delta_eq {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {D : OrientedGraph V E} {l u f : E → ℤ}
    {S : Finset E} {x y : V} (T : BoundedResTrail D l u f S x y) (z : V) :
    (∑ e ∈ Finset.univ.filter (fun e => D.dst e = z), T.delta e) -
    (∑ e ∈ Finset.univ.filter (fun e => D.src e = z), T.delta e) =
    (if y = z then 1 else 0) - (if x = z then 1 else 0) := by
  induction T with
  | nil _ _ => simp [BoundedResTrail.delta]
  | @consFwd S x w y e₀ _ hsrc hdst _ rest ih =>
    simp only [BoundedResTrail.delta, Finset.sum_add_distrib]
    have hs := single_delta_netFlow_bounded D e₀ 1 z
    rw [hsrc, hdst] at hs
    linarith [ih, hs]
  | @consBwd S x w y e₀ _ hdst hsrc _ rest ih =>
    simp only [BoundedResTrail.delta, Finset.sum_add_distrib]
    have hs := single_delta_netFlow_bounded D e₀ (-1) z
    rw [hdst, hsrc] at hs
    by_cases hx : x = z <;> by_cases hw : w = z <;> simp_all <;> linarith

private lemma boundedResAdj_erase_split {V E : Type} [DecidableEq E]
    (D : OrientedGraph V E) (l u f : E → ℤ) (S : Finset E) {e : E} {x w : V}
    (hend : (D.src e = x ∧ D.dst e = w ∧ f e < u e) ∨
            (D.dst e = x ∧ D.src e = w ∧ l e < f e))
    {z y : V} (hzy : Relation.ReflTransGen (BoundedResAdj D l u f S) z y) :
    Relation.ReflTransGen (BoundedResAdj D l u f (S.erase e)) z y ∨
    Relation.ReflTransGen (BoundedResAdj D l u f (S.erase e)) x y ∨
    Relation.ReflTransGen (BoundedResAdj D l u f (S.erase e)) w y := by
  induction hzy using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @head z z' hadj _ ih =>
    rcases ih with ih_z' | ih_x | ih_w
    · rcases hadj with ⟨e₁, he₁, hdir⟩
      by_cases hne : e₁ = e
      · subst hne
        rcases hend with ⟨hs0, hd0, _⟩ | ⟨hd0, hs0, _⟩ <;>
        rcases hdir with ⟨hs1, hd1, _⟩ | ⟨hd1, hs1, _⟩
        · have : z' = w := hd1.symm.trans hd0; subst this; exact Or.inr (Or.inr ih_z')
        · have : z' = x := hs1.symm.trans hs0; subst this; exact Or.inr (Or.inl ih_z')
        · have : z' = x := hd1.symm.trans hd0; subst this; exact Or.inr (Or.inl ih_z')
        · have : z' = w := hs1.symm.trans hs0; subst this; exact Or.inr (Or.inr ih_z')
      · have hadj' : BoundedResAdj D l u f (S.erase e) z z' :=
          ⟨e₁, Finset.mem_erase.mpr ⟨hne, he₁⟩, hdir⟩
        exact Or.inl ((Relation.ReflTransGen.single hadj').trans ih_z')
    · exact Or.inr (Or.inl ih_x)
    · exact Or.inr (Or.inr ih_w)

private lemma nonempty_boundedResTrail_of_reflTransGen {V E : Type} [DecidableEq E]
    (D : OrientedGraph V E) (l u f : E → ℤ) :
    ∀ (S : Finset E) {x y : V},
      Relation.ReflTransGen (BoundedResAdj D l u f S) x y →
      Nonempty (BoundedResTrail D l u f S x y) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro x y hxy
    cases hxy using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨BoundedResTrail.nil S x⟩
    | @head x w hadj hwy =>
      have hxy_full : Relation.ReflTransGen (BoundedResAdj D l u f S) x y :=
        (Relation.ReflTransGen.single hadj).trans hwy
      rcases hadj with ⟨e, he, hdir⟩
      have hcard : (S.erase e).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem he
      rcases boundedResAdj_erase_split D l u f S hdir hxy_full with hx' | hx' | hw'
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hx' with ⟨T'⟩
        exact ⟨T'.mono (Finset.erase_subset e S)⟩
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hx' with ⟨T'⟩
        exact ⟨T'.mono (Finset.erase_subset e S)⟩
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hw' with ⟨T'⟩
        rcases hdir with ⟨hsrc, hdst, hcap⟩ | ⟨hdst, hsrc, hcap⟩
        · exact ⟨BoundedResTrail.consFwd e he hsrc hdst hcap T'⟩
        · exact ⟨BoundedResTrail.consBwd e he hdst hsrc hcap T'⟩
private lemma sum_univ_vertexExcess_zero {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (D : OrientedGraph V E) (f : E → ℤ) :
    ∑ v : V, vertexExcess D f v = 0 := by
  have h := sum_vertex_netFlow_eq_cut_diff D Finset.univ f
  have hin : inCutEdges D Finset.univ = ∅ := by
    ext e; simp [inCutEdges]
  have hout : outCutEdges D Finset.univ = ∅ := by
    ext e; simp [outCutEdges]
  simp only [hin, hout, Finset.sum_empty, sub_self] at h
  simpa [vertexExcess] using h

/-- **Hoffman's General `[l(e), u(e)]` Circulation Theorem (1960)**:
given lower and upper integer capacities `l, u : E → ℤ` with `l e ≤ u e` on every edge of a finite
oriented multigraph `D`, an integer circulation `h : E → ℤ` satisfying `l e ≤ h e ≤ u e` exists
if and only if `∑ e ∈ outCutEdges D S, l e ≤ ∑ e ∈ inCutEdges D S, u e` holds for every cut
`S ⊆ V`. -/
theorem exists_bounded_circulation_iff_cut_le
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : OrientedGraph V E) (l u : E → ℤ) (hlu : ∀ e : E, l e ≤ u e) :
    (∃ h : E → ℤ, IsCirculation D h ∧ ∀ e : E, l e ≤ h e ∧ h e ≤ u e) ↔
    (∀ S : Finset V, ∑ e ∈ outCutEdges D S, l e ≤ ∑ e ∈ inCutEdges D S, u e) := by
  constructor
  · rintro ⟨h, hcirc, hbnd⟩ S
    have hbal := circulation_cut_eq hcirc S
    calc
      ∑ e ∈ outCutEdges D S, l e ≤ ∑ e ∈ outCutEdges D S, h e :=
        Finset.sum_le_sum fun e _ => (hbnd e).1
      _ = ∑ e ∈ inCutEdges D S, h e := hbal.symm
      _ ≤ ∑ e ∈ inCutEdges D S, u e :=
        Finset.sum_le_sum fun e _ => (hbnd e).2
  · intro hcut
    have hstep :
        ∀ (n : ℕ) (f : E → ℤ),
          (∀ e : E, l e ≤ f e ∧ f e ≤ u e) →
          (∑ v : V, (vertexExcess D f v).natAbs) = n →
          ∃ h : E → ℤ, IsCirculation D h ∧ ∀ e : E, l e ≤ h e ∧ h e ≤ u e := by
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
          exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hv0)
        · have hex_nz : ∃ w : V, vertexExcess D f w ≠ 0 := by
            by_contra hall
            push Not at hall
            have h0 : ∑ v : V, (vertexExcess D f v).natAbs = 0 :=
              Finset.sum_eq_zero fun v _ => by simp [hall v]
            exact hzero (hpot.symm.trans h0)
          have hex_pos : ∃ x₀ : V, 0 < vertexExcess D f x₀ := by
            by_contra hnopos
            push Not at hnopos
            rcases hex_nz with ⟨w₀, hw₀⟩
            have hwlt : vertexExcess D f w₀ < 0 := lt_of_le_of_ne (hnopos w₀) hw₀
            have hsum_neg : ∑ v : V, vertexExcess D f v < 0 := by
              simpa using
                (Finset.sum_lt_sum (fun v _ => hnopos v) ⟨w₀, Finset.mem_univ w₀, hwlt⟩)
            rw [sum_univ_vertexExcess_zero] at hsum_neg
            exact lt_irrefl 0 hsum_neg
          rcases hex_pos with ⟨x₀, hx₀_pos⟩
          by_cases hreach_neg :
              ∃ y₀ : V, Relation.ReflTransGen (BoundedResAdj D l u f Finset.univ) x₀ y₀ ∧
                vertexExcess D f y₀ < 0
          · rcases hreach_neg with ⟨y₀, hxy, hy₀_neg⟩
            rcases nonempty_boundedResTrail_of_reflTransGen D l u f Finset.univ hxy with ⟨T⟩
            let f' : E → ℤ := fun e => f e + T.delta e
            have hbnd' : ∀ e : E, l e ≤ f' e ∧ f' e ≤ u e :=
              T.bounds_preserved hbnd
            have hex_eq : ∀ z : V,
                vertexExcess D f' z =
                vertexExcess D f z + (if y₀ = z then 1 else 0) - (if x₀ = z then 1 else 0) := by
              intro z
              dsimp [vertexExcess, f']
              simp only [Finset.sum_add_distrib]
              linarith [T.netFlow_delta_eq z]
            have hne_xy : x₀ ≠ y₀ := fun h => by subst h; omega
            have hlt_pot : (∑ z : V, (vertexExcess D f' z).natAbs) < n := by
              rw [← hpot]
              refine Finset.sum_lt_sum (fun z _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
              · have hz := hex_eq z
                by_cases hzx : x₀ = z <;> by_cases hzy : y₀ = z
                · exact False.elim (hne_xy (hzx.trans hzy.symm))
                · simp only [hzy, hzx, ↓reduceIte] at hz
                  rw [← hzx] at hz ⊢; omega
                · simp only [hzy, hzx, ↓reduceIte] at hz
                  rw [← hzy] at hz ⊢; omega
                · simp only [hzy, hzx, ↓reduceIte] at hz; omega
              · have hx := hex_eq x₀
                simp only [hne_xy.symm, ↓reduceIte] at hx
                omega
            exact ih _ hlt_pot f' hbnd' rfl
          · push Not at hreach_neg
            classical
            let R : Finset V :=
              Finset.univ.filter
                (fun w => Relation.ReflTransGen (BoundedResAdj D l u f Finset.univ) x₀ w)
            have hx₀_mem : x₀ ∈ R :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, Relation.ReflTransGen.refl⟩
            have hR_nonneg : ∀ w ∈ R, 0 ≤ vertexExcess D f w := fun w hw =>
              hreach_neg w (Finset.mem_filter.mp hw).2
            have hR_pos : 0 < ∑ w ∈ R, vertexExcess D f w := by
              have h0 : (0 : ℤ) = ∑ _w ∈ R, 0 := by simp
              rw [h0]
              exact Finset.sum_lt_sum hR_nonneg ⟨x₀, hx₀_mem, hx₀_pos⟩
            simp only [vertexExcess] at hR_pos
            rw [sum_vertex_netFlow_eq_cut_diff] at hR_pos
            have hin_low : ∀ e ∈ inCutEdges D R, f e = l e := by
              intro e he
              rw [inCutEdges, Finset.mem_filter] at he
              have hb := (hbnd e).1
              by_contra hnel
              have hgtl : l e < f e := lt_of_le_of_ne hb (Ne.symm hnel)
              have hadj : BoundedResAdj D l u f Finset.univ (D.dst e) (D.src e) :=
                ⟨e, Finset.mem_univ e, Or.inr ⟨rfl, rfl, hgtl⟩⟩
              have hsrc_R : D.src e ∈ R :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.2.2).2.tail hadj⟩
              exact he.2.1 hsrc_R
            have hout_upp : ∀ e ∈ outCutEdges D R, f e = u e := by
              intro e he
              rw [outCutEdges, Finset.mem_filter] at he
              have hb := (hbnd e).2
              by_contra hneu
              have hltu : f e < u e := lt_of_le_of_ne hb hneu
              have hadj : BoundedResAdj D l u f Finset.univ (D.src e) (D.dst e) :=
                ⟨e, Finset.mem_univ e, Or.inl ⟨rfl, rfl, hltu⟩⟩
              have hdst_R : D.dst e ∈ R :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.2.1).2.tail hadj⟩
              exact he.2.2 hdst_R
            rw [Finset.sum_congr rfl hin_low, Finset.sum_congr rfl hout_upp] at hR_pos
            let S : Finset V := Finset.univ \ R
            have hout_S : outCutEdges D S = inCutEdges D R := by
              ext e; simp [S, outCutEdges, inCutEdges]
            have hin_S : inCutEdges D S = outCutEdges D R := by
              ext e; simp [S, outCutEdges, inCutEdges]
            have hcut_S := hcut S
            rw [hout_S, hin_S] at hcut_S
            linarith
    exact hstep _ l (fun e => ⟨le_rfl, hlu e⟩) rfl

end TruthMines.TutteFiveFlowConjecture
