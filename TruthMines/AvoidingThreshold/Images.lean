import TruthMines.CernyCubicResetBound.PinFranklAndAvoiding

/-!
# Comparing images to shorten an avoiding word

Fix a state `q`. Only the part of an image from which `q` can still be
reached matters. If prepending a word removes several such points,
a short path from the removed set to `q` forces a collision in the
original image, as long as the longer word still covers `q`.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.AvoidingThreshold

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {q : Q} {T : ℕ}

/-- A path from a set to a reachable target needs at most one step per missing state. -/
lemma steer (A : Automaton Q α) (q : Q) (X : Finset Q)
    (hx : ∃ x ∈ X, ∃ u, A.eval x u = q) :
    ∃ u : List α, u.length + #X ≤ Fintype.card Q ∧ q ∈ A.image X u := by
  by_cases hq : q ∈ X
  · exact ⟨[], by simpa using card_le_univ X, by simpa⟩
  have hex : ∃ x ∈ X, ∃ a : α, A.step x a ∉ X := by
    by_contra! h
    obtain ⟨x,hx,u,hu⟩ := hx
    apply hq
    rw [← hu]
    clear hu
    induction u generalizing x with
    | nil => exact hx
    | cons a u ih => exact ih _ (h x hx a)
  obtain ⟨x,hx',a,ha⟩ := hex
  have he : #(insert (A.step x a) X) = #X+1 := card_insert_of_notMem ha
  have hsub : X ⊆ insert (A.step x a) X := subset_insert _ _
  have hx'' := hx.imp fun _ h => And.intro (hsub h.1) h.2
  obtain ⟨u,hu,hy⟩ := steer A q _ hx''
  rw [he] at hu
  obtain ⟨y,hy,hyq⟩ := A.mem_image.mp hy
  rcases mem_insert.mp hy with rfl | hy
  · exact ⟨a :: u, by rw [List.length_cons]; omega, A.mem_image.mpr ⟨x,hx',hyq⟩⟩
  · exact ⟨u, by omega, A.mem_image.mpr ⟨y,hy,hyq⟩⟩
termination_by Fintype.card Q - #X
decreasing_by
  have := card_le_univ (insert (A.step x a) X)
  omega

/-- The points of the current image that can still reach `q`. -/
noncomputable def live (A : Automaton Q α) (q : Q) (w : List α) : Finset Q :=
  open Classical in (A.image univ w).filter fun x => ∃ u, A.eval x u = q

lemma mem_live {w : List α} {x : Q} :
    x ∈ live A q w ↔ x ∈ A.image univ w ∧ ∃ u, A.eval x u = q := by
  classical
  exact mem_filter

private lemma live_append (A : Automaton Q α) (q : Q) (v w : List α) :
    live A q (v ++ w) ⊆ A.image (live A q v) w := by
  intro x hx
  obtain ⟨h, u, hu⟩ := mem_live.mp hx
  rw [A.image_append] at h
  obtain ⟨y,hy,rfl⟩ := A.mem_image.mp h
  exact A.mem_image.mpr ⟨y,mem_live.mpr ⟨hy,w ++ u,by simpa⟩,rfl⟩

lemma live_card_append (A : Automaton Q α) (q : Q) (v w : List α) :
    #(live A q (v ++ w)) ≤ #(live A q v) :=
  (card_le_card (live_append A q v w)).trans (A.card_image_le _ _)

/-- While every word of length at most `T` covers `q`, the dimension
argument of Szykuła gives a rank drop in at most `n` more letters. -/
lemma drop (h : ∀ w : List α, w.length ≤ T → q ∈ A.image univ w)
    (ha : ∃ w, q ∉ A.image univ w) (v : List α) (hv : v.length + Fintype.card Q ≤ T) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧ #(live A q (v ++ u)) < #(live A q v) := by
  let S := live A q v
  have hq : q ∈ S := mem_live.mpr ⟨h v (by omega),[],rfl⟩
  have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  let f : (Q → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj q
  have hdim : Module.finrank ℚ (LinearMap.ker f) ≤ Fintype.card Q - 1 := by
    have hs : Function.Surjective f := fun y => ⟨fun _ => y,rfl⟩
    have hh := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_pi] at hh
    omega
  by_contra! hno
  have hcard : ∀ u : List α, u.length ≤ Fintype.card Q - 1 + 1 → (A.image S u).card = #S := by
    intro u hu
    exact le_antisymm (A.card_image_le _ _)
      ((hno u (by omega)).trans (card_le_card (live_append A q v u)))
  have hmem : ∀ u : List α, u.length ≤ Fintype.card Q - 1 + 1 →
      indicatorVec (A.image S u) - indicatorVec S ∈ LinearMap.ker f := by
    intro u hu
    have hh := h (v ++ u) (by rw [List.length_append]; omega)
    have hq' : q ∈ A.image S u := live_append A q v u (mem_live.mpr ⟨hh,[],rfl⟩)
    change indicatorVec (A.image S u) q - indicatorVec S q = 0
    simp [indicatorVec,hq,hq']
  obtain ⟨u,hu⟩ := ha
  have hh := A.subspace_stabilization_obstruction S _ _ hdim hcard hmem u
  change (∑ x ∈ univ.filter (fun x => A.eval x u = q), indicatorVec S x) -
    indicatorVec S q = 0 at hh
  have he : univ.filter (fun x => A.eval x u = q) = ∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun hx => hu (A.mem_image.mpr ⟨x,hx⟩)
  simp [he,indicatorVec,hq] at hh

/-- A shorter route to a rank drop. Each additional point lost by
prepending `v` saves one step in the bound for the suffix `u`. -/
lemma compare_images (h : ∀ z : List α, z.length ≤ T → q ∈ A.image univ z)
    (v w : List α) (hvw : v.length + w.length + Fintype.card Q ≤ T)
    (hlt : #(live A q v) < #(live A q w)) :
    ∃ u : List α, u.length + #(live A q w) ≤ Fintype.card Q + #(live A q v) ∧
      #(live A q (w ++ u)) < #(live A q w) := by
  let X := live A q w \ live A q (v ++ w)
  have hsub : live A q (v ++ w) ⊆ live A q w := by
    intro y hy
    exact mem_live.mpr ⟨A.image_univ_append_subset v w (mem_live.mp hy).1,(mem_live.mp hy).2⟩
  have hc : #X + #(live A q (v ++ w)) = #(live A q w) := card_sdiff_add_card_eq_card hsub
  have hv := live_card_append A q v w
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #X)
  obtain ⟨u,hu,he⟩ := steer A q X ⟨x,hx,(mem_live.mp (mem_sdiff.mp hx).1).2⟩
  refine ⟨u,by omega,?_⟩
  have hq := h (v ++ w ++ u) (by simp only [List.length_append]; omega)
  have hy := live_append A q (v ++ w) u (mem_live.mpr ⟨hq,[],rfl⟩)
  obtain ⟨p,hp,hpu⟩ := A.mem_image.mp he
  obtain ⟨r,hr,hru⟩ := A.mem_image.mp hy
  apply lt_of_le_of_lt (card_le_card (live_append A q w u))
  apply lt_of_le_of_ne (A.card_image_le _ _)
  intro heq
  have hpr : p = r := injOn_of_card_image_eq heq (mem_sdiff.mp hp).1 (hsub hr)
    (hpu.trans hru.symm)
  exact (mem_sdiff.mp hp).2 (hpr ▸ hr)

end TruthMines.AvoidingThreshold
