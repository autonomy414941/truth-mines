module

public import TruthMines.Results.CliqueFreeLists.Reserve

/-!
# Converting the two potential bounds to a list coloring
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

variable {V : Type*}

open CliqueFreeFractional

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r m : ℕ} {a b s : ℝ} {f : V → ℕ}

variable {L : Law (Independent G S)} {w : V → ℝ}

variable {K : Type*} {H : V → Finset K} {R D : Finset K} {i : K} {t : ℝ}

open Real

/-- A partial list coloring with palette D on U. -/
def Paint (G : SimpleGraph V) (H : V → Finset K) (U : Finset V) (D : Finset K) : Prop :=
  ∃ g : V → K, (∀ x ∈ U, g x ∈ H x ∩ D) ∧
    ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → g x ≠ g y

theorem greedy (seed : V → K) (strict : Strict G f U)
    (small : ∀ x ∈ U, #(back G f U x) < #(H x ∩ D)) : Paint G H U D := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h | hn
    · exact ⟨seed,by simp [h],by simp [h]⟩
    obtain ⟨z,hz,last⟩ := U.exists_max_image f hn
    have sub := erase_subset z U
    obtain ⟨g,good,proper⟩ := ih _ (erase_ssubset hz) (strict.restrict sub)
      (fun x hx => lt_of_le_of_lt (card_le_card (back_mono G f sub x)) (small x (sub hx)))
    have insuff : ¬ H z ∩ D ⊆ (back G f U z).image g :=
      fun h => (small z hz).not_ge ((card_le_card h).trans card_image_le)
    obtain ⟨i,hi,avoid⟩ := Finset.not_subset.mp insuff
    have safe (x : V) (hx : x ∈ U) (e : G.Adj z x) : g x ≠ i := by
      intro eq
      exact avoid (mem_image.mpr ⟨x,mem_back.mpr ⟨hx,e,
        lt_of_le_of_ne (last _ hx) (strict x hx z hz e.symm)⟩,eq⟩)
    refine ⟨fun x => if x = z then i else g x,?_,?_⟩
    · intro x hx
      dsimp only
      split
      next eq => exact eq.symm ▸ hi
      next ne => exact good x (mem_erase.mpr ⟨ne,hx⟩)
    intro x hx y hy e
    dsimp only
    by_cases ex : x = z
    · subst x
      simp only [ite_true,ite_eq_right e.ne.symm]
      exact (safe y hy e).symm
    rw [ite_eq_right ex]
    split
    next eq => subst y; exact safe x hx e.symm
    next ne => exact proper x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ne,hy⟩) e

theorem Paint.extend {I : Finset V} (ind : Independent G S I) (fresh : i ∉ D)
    (rest : Paint G H (left H U i I) D) : Paint G H U (insert i D) := by
  obtain ⟨g,good,proper⟩ := rest
  have other (x : V) (hx : x ∈ U) (e : ¬(i ∈ H x ∧ x ∈ I)) : g x ≠ i :=
    fun eq => fresh (eq ▸ (mem_inter.mp (good x (mem_filter.mpr ⟨hx,e⟩))).2)
  refine ⟨fun x => if i ∈ H x ∧ x ∈ I then i else g x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next h => exact mem_inter.mpr ⟨h.1,mem_insert_self _ _⟩
    next h =>
      have a := mem_inter.mp (good x (mem_filter.mpr ⟨hx,h⟩))
      exact mem_inter.mpr ⟨a.1,mem_insert_of_mem a.2⟩
  intro x hx y hy e
  dsimp only
  split
  next ax =>
    split
    next ay => exact (G.isIndepSet_iff.mp ind.2 ax.2 ay.2 e.ne e).elim
    next ay => exact (other y hy ay).symm
  next ax =>
    split
    next _ => exact other x hx ax
    next ay => exact proper x (mem_filter.mpr ⟨hx,ax⟩) y (mem_filter.mpr ⟨hy,ay⟩) e

theorem solve (seed : V → K) (law : Spread S d m b L) (h : Rates d m b s)
    (strict : Strict G f S) (bound : Bound G f S d) (sub : U ⊆ S) (dis : Disjoint R D)
    (ok : penalty G f H d b s t S R D U < 1) : Paint G H U (R ∪ D) := by
  induction R using Finset.induction_on generalizing D U with
  | empty =>
    rw [empty_union]
    exact greedy seed (strict.restrict sub) (fun _ hx => finish_bound h ok (sub hx))
  | @insert i R fresh ih =>
    obtain ⟨new,dis⟩ := disjoint_insert_left.mp dis
    rw [insert_union]
    rcases choice law h bound sub fresh new ok with save | ⟨I,ind,spend⟩
    · rw [← union_insert]
      exact ih sub (disjoint_insert_right.mpr ⟨fresh,dis⟩) save
    exact Paint.extend ind (by simp [fresh,new])
      (ih ((left_sub _ _ _ _).trans sub) dis spend)

end TruthMines.Results.CliqueFreeLists
