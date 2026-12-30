module

public import TruthMines.Results.LocalCarving.Representatives

@[expose] public section

noncomputable section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

variable {V L C B : Type} [Fintype L]

/-- The closed neighbourhood under all possible opposite incidences,
restricted to the current test. -/
def expand (s : L → V → V) (τ : V → C) (U A : Finset V) :=
  U.filter fun v => v ∈ A ∨ ∃ i u, u ∈ A ∧ Opposite s τ i u v

def Within (s : L → V → V) (χ : V → B) (r n : ℕ) (p : V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∃ y ∈ ball s n p, Agree s χ (r+1-n) u y

variable {s : L → V → V} {τ : V → C} {χ : V → B} {r n k m : ℕ} {p : V}

private theorem stay_expand (s : L → V → V) (τ : V → C) {U A : Finset V} (h : A ⊆ U) :
    A ⊆ expand s τ U A := fun _ hu => mem_filter.mpr ⟨h hu, .inl hu⟩

private theorem within_next (hτ : ∀ u v, τ u = τ v → Agree s χ r u v)
    {A : Finset V} (U : Finset V) (hA : Within s χ r n p A) (hn : n < r) :
    Within s χ r (n+1) p (expand s τ U A) := by
  intro v hv
  rcases (mem_filter.mp hv).2 with h | ⟨i,u,hu,h⟩
  · obtain ⟨y,hy,ha⟩ := hA v h
    exact ⟨y, stay _ hy, agree_le (by omega) ha⟩
  obtain ⟨y,hy,ha⟩ := hA u hu
  have he : r+1-n = (r+1-(n+1))+1 := by omega
  rw [he] at ha
  exact ⟨s i y, step s hy i, agree_via (agree_le (by omega) (hτ _ _ h.1)) (ha.2 i)⟩

private theorem assignments (hχ : Separate s (r+1) χ)
    (hτ : ∀ u v, τ u = τ v → Agree s χ r u v)
    {A : Finset V} (hA : Within s χ r n p A) (hn : n ≤ r) :
    ∃ f : V → V, ∀ i u v, u ∈ A → v ∈ A → Opposite s τ i u v → s i (f u) = f v := by
  have hw (x : V) : ∃ y, x ∈ A → y ∈ ball s n p ∧ Agree s χ 1 x y := by
    by_cases h : x ∈ A
    · obtain ⟨y,hy,ha⟩ := hA x h
      exact ⟨y, fun _ => ⟨hy, agree_le (by omega) ha⟩⟩
    exact ⟨x, fun h' => False.elim (h h')⟩
  let f (x : V) := Classical.choose (hw x)
  have hf (x : V) (h : x ∈ A) : f x ∈ ball s n p ∧ Agree s χ 1 x (f x) :=
    Classical.choose_spec (hw x) h
  refine ⟨f,?_⟩
  intro i u v hu hv h
  obtain ⟨h₁,h₂⟩ := hf u hu
  obtain ⟨h₃,h₄⟩ := hf v hv
  have hL : χ (s i u) = χ (s i (f u)) := h₂.2 i
  have hM : χ (s i u) = χ v := agree_le (Nat.zero_le r) (hτ _ _ h.1)
  have hR : χ v = χ (f v) := h₄.1
  apply hχ p _ _ (enlarge s (by omega) p (step s h₁ i)) (enlarge s (by omega) p h₃)
  exact hL.symm.trans (hM.trans hR)

/-- A thin outer layer appears within logarithmic radius, even though
the relation of possible matches need not have bounded degree. -/
theorem small_layer (hτ : ∀ u v, τ u = τ v → Agree s χ r u v)
    (hr : k * m ^ r < (m+1)^r)
    (U : Finset V) (hk : #U ≤ k) (hp : p ∈ U) :
    ∃ n ≤ r, ∃ A ⊆ U, p ∈ A ∧ Within s χ r n p A ∧
      m * (#(expand s τ U A) - #A) ≤ #A := by
  by_contra h
  have key (n : ℕ) (hn : n ≤ r) :
      ∃ A ⊆ U, p ∈ A ∧ Within s χ r n p A ∧ (m+1)^n ≤ #A * m^n := by
    induction n with
    | zero =>
      refine ⟨{p}, singleton_subset_iff.mpr hp, mem_singleton_self _, ?_, by simp⟩
      intro x hx
      have e := mem_singleton.mp hx
      subst x
      exact ⟨p, at_start _ _ _, agree_self _ _ _ _⟩
    | succ n ih =>
      obtain ⟨A,hA,hpA,ha,hs⟩ := ih (by omega)
      let D := expand s τ U A
      have hl : A ⊆ D := stay_expand s τ hA
      have he : #A < m * (#D - #A) := Nat.lt_of_not_le fun hh =>
        h ⟨n, by omega, A, hA, hpA, ha, hh⟩
      have hge : #A * (m+1) ≤ #D * m := by
        rw [Nat.mul_sub, Nat.mul_comm m, Nat.mul_comm m] at he
        rw [Nat.mul_add, Nat.mul_one]
        omega
      refine ⟨D, filter_subset _ _, hl hpA, within_next hτ U ha (by omega), ?_⟩
      rw [pow_succ, pow_succ]
      calc
        _ ≤ #A * m^n * (m+1) := Nat.mul_le_mul_right _ hs
        _ = #A * (m+1) * m^n := by rw [Nat.mul_right_comm]
        _ ≤ #D * m * m^n := Nat.mul_le_mul_right _ hge
        _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm m]
  obtain ⟨A,ha,_,_,ht⟩ := key r le_rfl
  exact hr.not_ge (ht.trans (Nat.mul_le_mul_right _ ((card_le_card ha).trans hk)))

theorem partial_representatives (hχ : Separate s (r+1) χ)
    (hτ : ∀ u v, τ u = τ v → Agree s χ r u v)
    (hr : k * m ^ r < (m+1)^r) (U : Finset V) (hk : #U ≤ k) :
    ∃ T ⊆ U, m * (#U - #T) ≤ #U ∧
      ∃ f : V → V, ∀ i u v, u ∈ T → v ∈ T → Opposite s τ i u v → s i (f u) = f v := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases eq_empty_or_nonempty U with rfl | ⟨p,hp⟩
    · exact ⟨∅,Subset.rfl,by simp,id,fun _ _ _ h => False.elim (notMem_empty _ h)⟩
    obtain ⟨n,hn,A,hA,hpA,ha,hs⟩ := small_layer hτ hr U hk hp
    obtain ⟨f,hf⟩ := assignments hχ hτ ha hn
    let D := expand s τ U A
    have had : A ⊆ D := stay_expand s τ hA
    have hd : D ⊆ U := filter_subset _ _
    obtain ⟨T,hT,ht,g,hg⟩ :=
      ih (U \ D) (sdiff_ssubset hd ⟨_,had hpA⟩) ((card_le_card sdiff_subset).trans hk)
    have hcl (i : L) (u v : V) (hu : u ∈ A) (hv : v ∈ T) (h : Opposite s τ i u v) : False :=
      (mem_sdiff.mp (hT hv)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hT hv)).1,.inr ⟨i,u,hu,h⟩⟩)
    have hdis : Disjoint A T :=
      disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp (hT hv)).2 (had hu)
    refine ⟨A ∪ T, union_subset hA (hT.trans sdiff_subset), ?_,
      fun x => if x ∈ A then f x else g x, ?_⟩
    · have hc := card_le_card hT
      have h₁ := card_le_card had
      have h₂ := card_le_card hd
      have h₃ := card_sdiff_of_subset hd
      change m * (#D - #A) ≤ #A at hs
      rw [card_union_of_disjoint hdis,
        show #U - (#A + #T) = (#D - #A) + (#(U \ D) - #T) by omega, Nat.mul_add]
      omega
    intro i u v hu hv h
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · simp only [hu, hv, ite_true]
      exact hf i u v hu hv h
    · exact False.elim (hcl i u v hu hv h)
    · exact False.elim (hcl i v u hv hu ⟨h.2,h.1⟩)
    · have h₁ := disjoint_right.mp hdis hu
      have h₂ := disjoint_right.mp hdis hv
      simp only [h₁,h₂,ite_false]
      exact hg i u v hu hv h

end TruthMines.Results.LocalCarving
