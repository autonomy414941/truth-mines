module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.Faces

/-!
# Strands of contours on the triangular lattice

A contour `η` is a set of edges of the triangular lattice, or of the dual hexagonal lattice. Its
strands are the connected components of the graph `strandGraph η` on the faces.

* `exists_source_ne`: if `η` has finitely many edges, a strand which contains a face with an odd
  number of edges of `η` contains another one;
* `eq_of_leaves`: a graph with at most two edges at each vertex has at most two end points in each
  component;
* `IsDisc D S`: the set `D` of faces with the set `S` of vertices is a triangulated disc. The
  essential condition is that contours without sources come from colourings;
* `joined_side`: the sites on one side of a strand of the interface between two colours are joined
  by a path of this colour;
* `IsDisc.exists_colouring`: a strand of the interface is itself the interface of a colouring, which
  is constant on paths of one colour.

No embedded curves are used. Planarity enters through the exactness condition of `IsDisc`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open Face

/-! ## Leaves -/

private theorem eq_of_leaves_aux {W : Type*} {H : SimpleGraph W}
    (h2 : ∀ w a b c, H.Adj w a → H.Adj w b → H.Adj w c → a = b ∨ b = c ∨ a = c) {y z : W}
    (hy : ∀ a b, H.Adj y a → H.Adj y b → a = b) (hz : ∀ a b, H.Adj z a → H.Adj z b → a = b)
    {w : W} (p : H.Walk w y) : ∀ (q : H.Walk w z) (w' : W), p.IsPath → q.IsPath → H.Adj w w' →
      w' ∉ p.support → w' ∉ q.support → y = z := by
  induction p with
  | nil =>
    intro q w' _ _ hw _ hq'
    cases q with
    | nil => rfl
    | cons h q => exact absurd (by simp [hy _ _ hw h]) hq'
  | @cons w w₁ y h p ih =>
    intro q w' hp hq hw hp' hq'
    cases q with
    | nil => exact absurd (by simp [hz _ _ hw h]) hp'
    | @cons _ w₂ _ h' q =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp hq
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp' hq'
      rcases h2 w w' w₁ w₂ hw h h' with rfl | rfl | rfl
      · exact absurd p.start_mem_support hp'.2
      · exact ih hy q w hp.1 hq.1 h.symm hp.2 hq.2
      · exact absurd q.start_mem_support hq'.2

/-- If every vertex of a graph has at most two neighbours, then a component contains at most two
vertices with at most one neighbour. -/
theorem eq_of_leaves {W : Type*} {H : SimpleGraph W}
    (h2 : ∀ w a b c, H.Adj w a → H.Adj w b → H.Adj w c → a = b ∨ b = c ∨ a = c) {x y z : W}
    (hx : ∀ a b, H.Adj x a → H.Adj x b → a = b) (hy : ∀ a b, H.Adj y a → H.Adj y b → a = b)
    (hz : ∀ a b, H.Adj z a → H.Adj z b → a = b) (hxy : H.Reachable x y) (hxz : H.Reachable x z)
    (hne : x ≠ y) (hne' : x ≠ z) : y = z := by
  classical
  obtain ⟨p, hp⟩ := hxy.exists_isPath
  obtain ⟨q, hq⟩ := hxz.exists_isPath
  cases p with
  | nil => exact absurd rfl hne
  | cons h p =>
    cases q with
    | nil => exact absurd rfl hne'
    | cons h' q =>
      obtain rfl := hx _ _ h h'
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp hq
      exact eq_of_leaves_aux h2 hy hz p q x hp.1 hq.1 h.symm hp.2 hq.2

/-! ## Strands -/

/-- The value of a contour on an edge does not depend on the side from which it is read. -/
def IsContour (η : ZMod 3 → Face → ZMod 2) : Prop := ∀ k f, η k (f.nbr k) = η k f

/-- Two faces are adjacent if the edge between them belongs to the contour `η`. -/
def strandGraph (η : ZMod 3 → Face → ZMod 2) : SimpleGraph Face where
  Adj f g := ∃ k, f.nbr k = g ∧ η k f = 1 ∧ η k g = 1
  symm := ⟨by rintro f _ ⟨k, rfl, h, h'⟩; exact ⟨k, nbr_nbr f k, h', h⟩⟩
  loopless := ⟨by rintro f ⟨k, h, -⟩; exact nbr_ne f k h⟩

theorem zmod_two_ne_zero {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by revert x; decide

theorem zmod_two_eq_add_one {x y : ZMod 2} (h : x ≠ y) : x = y + 1 := by revert x y; decide

section

variable {η η' : ZMod 3 → Face → ZMod 2} {f g x y : Face} {k : ZMod 3}

theorem IsContour.strandGraph_adj (hη : IsContour η) :
    (strandGraph η).Adj f (f.nbr k) ↔ η k f = 1 :=
  ⟨fun ⟨_, h, h', _⟩ ↦ nbr_injective f h ▸ h', fun h ↦ ⟨k, rfl, h, (hη k f).trans h⟩⟩

theorem IsContour.reachable_nbr (hη : IsContour η) (h : (strandGraph η).Reachable x f)
    (hk : η k f ≠ 0) : (strandGraph η).Reachable x (f.nbr k) :=
  h.trans (hη.strandGraph_adj.2 (zmod_two_ne_zero.1 hk)).reachable

theorem IsContour.reachable_nbr_iff (hη : IsContour η) (hk : η k f ≠ 0) :
    (strandGraph η).Reachable x (f.nbr k) ↔ (strandGraph η).Reachable x f :=
  ⟨fun h ↦ by simpa using hη.reachable_nbr h (k := k) (by rwa [hη]), fun h ↦ hη.reachable_nbr h hk⟩

theorem IsContour.add (hη : IsContour η) (hη' : IsContour η') : IsContour (η + η') :=
  fun k f ↦ by simp [hη k f, hη' k f]

theorem source_add (η η' : ZMod 3 → Face → ZMod 2) (f : Face) :
    source (η + η') f = source η f + source η' f := by simp [source, Finset.sum_add_distrib]

/-- The faces of a set which is closed under the edges of `η` have an even number of sources. -/
theorem IsContour.sum_source (hη : IsContour η) {C : Finset Face}
    (hC : ∀ f ∈ C, ∀ k, η k f ≠ 0 → f.nbr k ∈ C) : ∑ f ∈ C, source η f = 0 := by
  classical
  simp only [source]
  rw [← Finset.sum_product', ← Finset.sum_filter_ne_zero]
  refine Finset.sum_involution (fun p _ ↦ (p.1.nbr p.2, p.2)) (fun p _ ↦ ?_) (fun p _ _ h ↦ ?_)
    (fun p hp ↦ ?_) fun p _ ↦ ?_
  · simp only [hη p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · exact nbr_ne _ _ (congrArg Prod.fst h)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    exact ⟨hC _ hp.1 _ hp.2, by rw [hη]; exact hp.2⟩
  · simp

/-- A strand of a finite contour which contains a source contains another one. -/
theorem IsContour.exists_source_ne (hη : IsContour η) (hfin : {f | ∃ k, η k f ≠ 0}.Finite)
    (hx : source η x ≠ 0) :
    ∃ y ≠ x, (strandGraph η).Reachable x y ∧ source η y ≠ 0 := by
  classical
  by_contra! h
  have hC : {f | (strandGraph η).Reachable x f}.Finite := by
    refine (hfin.insert x).subset fun f hf ↦ ?_
    obtain ⟨w⟩ := hf.symm
    cases w with
    | nil => exact .inl rfl
    | cons h _ => exact .inr (let ⟨k, _, h, _⟩ := h; ⟨k, by simp [h]⟩)
  have h₁ := hη.sum_source (C := hC.toFinset) fun f hf k hk ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hf ⊢
    exact hη.reachable_nbr hf hk
  rw [Finset.sum_eq_single x (fun y hy hne ↦ h y hne (by simpa using hy))
    fun h ↦ absurd (hC.mem_toFinset.2 .rfl) h] at h₁
  exact hx h₁

open Classical in
/-- The part of a contour which belongs to the strand of the face `x`. -/
noncomputable def strandContour (η : ZMod 3 → Face → ZMod 2) (x : Face) (k : ZMod 3) (f : Face) :
    ZMod 2 := if (strandGraph η).Reachable x f then η k f else 0

open Classical in
theorem IsContour.strandContour (hη : IsContour η) (x : Face) : IsContour (strandContour η x) := by
  intro k f
  by_cases h : η k f = 0
  · simp [TriangularLattice.strandContour, hη k f, h]
  · simp only [TriangularLattice.strandContour, hη k f]
    exact if_congr (hη.reachable_nbr_iff h) rfl rfl

open Classical in
theorem source_strandContour (η : ZMod 3 → Face → ZMod 2) (x f : Face) :
    source (strandContour η x) f = if (strandGraph η).Reachable x f then source η f else 0 := by
  by_cases h : (strandGraph η).Reachable x f <;> simp [source, strandContour, h]

/-- An even number of edges in a face is `0` or `2`. -/
theorem two_of_source_eq_zero (h : source η f = 0) {j k l : ZMod 3} (hj : η j f = 1)
    (hk : η k f = 1) (hl : η l f = 1) : j = k ∨ k = l ∨ j = l := by
  by_contra! hne
  have h₁ : k = j + 1 ∧ l = j + 2 ∨ k = j + 2 ∧ l = j + 1 := by
    clear hj hk hl h
    revert j k l; decide
  rw [source, sum_zmod_three _ j] at h
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hj, hk, hl] at h <;> exact absurd h (by decide)

end

/-! ## Triangulated discs -/

/-- The set `D` of faces with the set `S` of vertices is a triangulated disc: every edge of the
lattice between vertices is a side of a face, a face outside `D` has at most one side in common with
`D`, and every contour with an even number of edges in each face of `D` comes from a colouring. -/
structure IsDisc (D : Finset Face) (S : Set (ℤ × ℤ)) : Prop where
  vert_mem : ∀ f ∈ D, ∀ k, f.vert k ∈ S
  outer : ∀ f ∉ D, ∀ k l, f.nbr k ∈ D → f.nbr l ∈ D → k = l
  side : ∀ x ∈ S, ∀ y ∈ S, triangular.Adj x y → ∃ f ∈ D, ∃ k,
    f.vert k = x ∧ f.vert (k + 1) = y ∨ f.vert k = y ∧ f.vert (k + 1) = x
  exact : ∀ η : ZMod 3 → Face → ZMod 2, IsContour η → (∀ f ∈ D, source η f = 0) →
    ∃ c : ℤ × ℤ → ZMod 2, ∀ f ∈ D, ∀ k, η k f = disagree c k f

/-- The interface of a colouring: the edges of the faces of `D` whose endpoints have different
colours. -/
def interface (D : Finset Face) (c : ℤ × ℤ → ZMod 2) (k : ZMod 3) (f : Face) : ZMod 2 :=
  if f ∈ D ∨ f.nbr k ∈ D then disagree c k f else 0

section

variable {D : Finset Face} {S : Set (ℤ × ℤ)} {c c' : ℤ × ℤ → ZMod 2} {f g o : Face} {k l : ZMod 3}

theorem isContour_interface (D : Finset Face) (c : ℤ × ℤ → ZMod 2) : IsContour (interface D c) :=
  fun k f ↦ by simp only [interface, nbr_nbr, disagree_nbr, or_comm]

theorem interface_of_mem (hf : f ∈ D) : interface D c k f = disagree c k f := by
  simp [interface, hf]

theorem interface_of_nbr_mem (hf : f.nbr k ∈ D) : interface D c k f = disagree c k f := by
  simp [interface, hf]

theorem interface_eq_one (h : interface D c k f = 1) :
    (f ∈ D ∨ f.nbr k ∈ D) ∧ disagree c k f = 1 := by
  unfold interface at h
  split_ifs at h with h' <;> simp_all

theorem source_interface (hf : f ∈ D) : source (interface D c) f = 0 := by
  rw [← source_disagree c f]
  exact Finset.sum_congr rfl fun k _ ↦ interface_of_mem hf

theorem IsDisc.source_outer (hD : IsDisc D S) (hf : f ∉ D) (hk : f.nbr k ∈ D) :
    source (interface D c) f = disagree c k f := by
  rw [source, Finset.sum_eq_single k (fun l _ hl ↦ ?_) (by simp), interface_of_nbr_mem hk]
  by_contra h
  exact hl (hD.outer f hf l k
    ((interface_eq_one (zmod_two_ne_zero.1 h)).1.resolve_left hf) hk)

theorem finite_interface (D : Finset Face) (c : ℤ × ℤ → ZMod 2) :
    {f | ∃ k, interface D c k f ≠ 0}.Finite := by
  classical
  refine (D ∪ D.biUnion fun f ↦ Finset.univ.image f.nbr).finite_toSet.subset ?_
  rintro f ⟨k, h⟩
  have h := (interface_eq_one (zmod_two_ne_zero.1 h)).1
  simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
    Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
  exact h.imp_right fun h ↦ ⟨_, h, k, nbr_nbr f k⟩

/-- A site is an endpoint of the side of `f` with direction `k`. -/
def IsEnd (f : Face) (k : ZMod 3) (x : ℤ × ℤ) : Prop := x = f.vert k ∨ x = f.vert (k + 1)

theorem isEnd_nbr {x : ℤ × ℤ} : IsEnd (f.nbr k) k x ↔ IsEnd f k x := by
  simp [IsEnd, or_comm]

theorem IsDisc.isEnd_mem (hD : IsDisc D S) (h : f ∈ D ∨ f.nbr k ∈ D) {x : ℤ × ℤ}
    (hx : IsEnd f k x) : x ∈ S := by
  rcases h with h | h
  · rcases hx with rfl | rfl <;> exact hD.vert_mem _ h _
  · rcases isEnd_nbr.2 hx with rfl | rfl <;> exact hD.vert_mem _ h _

/-- An edge of the interface has an endpoint of each colour. -/
theorem exists_isEnd (h : disagree c k f = 1) (ε : ZMod 2) : ∃ x, IsEnd f k x ∧ c x = ε := by
  unfold disagree at h
  by_cases h' : c (f.vert k) = ε
  · exact ⟨_, .inl rfl, h'⟩
  · refine ⟨_, .inr rfl, ?_⟩
    generalize c (f.vert k) = a at *
    generalize c (f.vert (k + 1)) = b at *
    revert a b ε; decide

theorem adj_of_ne {i j : ZMod 3} (h : i ≠ j) : triangular.Adj (f.vert i) (f.vert j) := by
  rcases show j = i + 1 ∨ i = j + 1 by revert i j; decide with rfl | rfl
  · exact adj_vert f i
  · exact (adj_vert f j).symm

/-- The sites of `S` of the colour `ε` with a neighbour in `S` of the other colour. -/
def boundarySites (S : Set (ℤ × ℤ)) (c : ℤ × ℤ → ZMod 2) (ε : ZMod 2) : Set (ℤ × ℤ) :=
  {z ∈ S | c z = ε ∧ ∃ w ∈ S, triangular.Adj z w ∧ c w ≠ c z}

theorem IsDisc.mem_boundarySites (hD : IsDisc D S) (hk : interface D c k f = 1) {x : ℤ × ℤ}
    (hx : IsEnd f k x) : x ∈ boundarySites S c (c x) := by
  obtain ⟨hf, h⟩ := interface_eq_one hk
  refine ⟨hD.isEnd_mem hf hx, rfl, ?_⟩
  have h' : c (f.vert k) ≠ c (f.vert (k + 1)) := fun h' ↦ by
    rw [disagree, h', CharTwo.add_self_eq_zero] at h
    exact absurd h (by decide)
  rcases hx with rfl | rfl
  · exact ⟨_, hD.isEnd_mem hf (.inr rfl), adj_vert f k, h'.symm⟩
  · exact ⟨_, hD.isEnd_mem hf (.inl rfl), (adj_vert f k).symm, h'⟩

/-- The endpoints of one colour of two edges of the interface in the same face are equal or
adjacent. -/
theorem IsDisc.joined_face (hD : IsDisc D S) (hk : interface D c k f = 1)
    (hl : interface D c l f = 1) {ε : ZMod 2} {x y : ℤ × ℤ} (hx : IsEnd f k x) (hy : IsEnd f l y)
    (hcx : c x = ε) (hcy : c y = ε) : Joined (boundarySites S c ε) x y := by
  have hxS := hcx ▸ hD.mem_boundarySites hk hx
  have hyS := hcy ▸ hD.mem_boundarySites hl hy
  obtain ⟨i, rfl⟩ : ∃ i, x = f.vert i := hx.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨j, rfl⟩ : ∃ j, y = f.vert j := hy.elim (⟨_, ·⟩) (⟨_, ·⟩)
  by_cases h : i = j
  · subst h
    exact .refl hxS
  · exact .of_adj (adj_of_ne h) hxS hyS

/-- **The sides of a strand.** The endpoints of one colour of the edges of a strand of the interface
are joined by a path of this colour along the strand. -/
theorem IsDisc.joined_boundarySites (hD : IsDisc D S)
    (hof : (strandGraph (interface D c)).Reachable o f)
    (hk : interface D c k o = 1) (hl : interface D c l f = 1) {ε : ZMod 2} {x y : ℤ × ℤ}
    (hx : IsEnd o k x) (hy : IsEnd f l y) (hcx : c x = ε) (hcy : c y = ε) :
    Joined (boundarySites S c ε) x y := by
  obtain ⟨w⟩ := hof
  induction w generalizing k x with
  | nil => exact hD.joined_face hk hl hx hy hcx hcy
  | cons h w ih =>
    obtain ⟨m, rfl, hm, hm'⟩ := h
    obtain ⟨z, hz, hcz⟩ := exists_isEnd (interface_eq_one hm).2 ε
    exact (hD.joined_face hk hm hx hz hcx hcz).trans (ih hm' hl (isEnd_nbr.2 hz) hy hcz)

theorem IsDisc.joined_side (hD : IsDisc D S) (hof : (strandGraph (interface D c)).Reachable o f)
    (hk : interface D c k o = 1) (hl : interface D c l f = 1) {ε : ZMod 2} {x y : ℤ × ℤ}
    (hx : IsEnd o k x) (hy : IsEnd f l y) (hcx : c x = ε) (hcy : c y = ε) :
    Joined {z ∈ S | c z = ε} x y :=
  (hD.joined_boundarySites hof hk hl hx hy hcx hcy).mono subset_rfl fun _ h ↦ ⟨h.1, h.2.1⟩

/-- A face outside a disc has at most one neighbour along the interface. -/
theorem IsDisc.leaf (hD : IsDisc D S) (hf : f ∉ D) {a b : Face}
    (ha : (strandGraph (interface D c)).Adj f a) (hb : (strandGraph (interface D c)).Adj f b) :
    a = b := by
  obtain ⟨k, rfl, hk, -⟩ := ha
  obtain ⟨l, rfl, hl, -⟩ := hb
  rw [hD.outer f hf k l ((interface_eq_one hk).1.resolve_left hf)
    ((interface_eq_one hl).1.resolve_left hf)]

/-- A strand of the interface has at most two ends. -/
theorem IsDisc.eq_of_ends (hD : IsDisc D S) (ho : o ∉ D) (hf : f ∉ D) (hg : g ∉ D)
    (hof : (strandGraph (interface D c)).Reachable o f)
    (hog : (strandGraph (interface D c)).Reachable o g) (hne : o ≠ f) (hne' : o ≠ g) : f = g := by
  refine eq_of_leaves (fun w a b d ha hb hd ↦ ?_) (fun _ _ ↦ hD.leaf ho) (fun _ _ ↦ hD.leaf hf)
    (fun _ _ ↦ hD.leaf hg) hof hog hne hne'
  by_cases hw : w ∈ D
  · obtain ⟨k, rfl, hk, -⟩ := ha
    obtain ⟨l, rfl, hl, -⟩ := hb
    obtain ⟨m, rfl, hm, -⟩ := hd
    exact (two_of_source_eq_zero (source_interface hw) hk hl hm).imp (congrArg _)
      (Or.imp (congrArg _) (congrArg _))
  · exact .inl (hD.leaf hw ha hb)

/-- A colouring which only changes across the interface of `c` is constant on paths of one
colour. -/
theorem IsDisc.eq_of_joined (hD : IsDisc D S)
    (h : ∀ f ∈ D, ∀ k, disagree c k f = 0 → disagree c' k f = 0) {ε : ZMod 2} {x y : ℤ × ℤ}
    (hxy : Joined {z ∈ S | c z = ε} x y) : c' x = c' y := by
  obtain ⟨hx, h'⟩ := connectedIn_iff.1 hxy
  clear hxy
  induction h' with
  | refl => rfl
  | @tail a b hab hb ih =>
    have ha : a ∈ {z ∈ S | c z = ε} :=
      (connectedIn_iff.2 ⟨hx, hab⟩ : ConnectedIn triangular Set.univ _ x a).right_mem
    refine ih.trans ?_
    obtain ⟨f, hf, k, h₁⟩ := hD.side a ha.1 b hb.2.1 (openGraph_adj.1 hb.1).1
    have h₂ := h f hf k
    have h₃ : c a = c b := ha.2.trans hb.2.2.symm
    unfold disagree at h₂
    rcases h₁ with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;> rw [h₁, h₁'] at h₂ <;>
    · have := h₂ (by rw [h₃]; exact CharTwo.add_self_eq_zero _)
      grind

/-- A strand of the interface is the interface of a colouring in `D`. This colouring is constant on
paths of one colour. -/
theorem IsDisc.exists_colouring (hD : IsDisc D S) (c : ℤ × ℤ → ZMod 2) (o : Face) :
    ∃ c' : ℤ × ℤ → ZMod 2,
      (∀ f ∈ D, ∀ k, strandContour (interface D c) o k f = disagree c' k f) ∧
      ∀ ε x y, Joined {z ∈ S | c z = ε} x y → c' x = c' y := by
  obtain ⟨c', hc'⟩ := hD.exact _ ((isContour_interface D c).strandContour o) fun f hf ↦ by
    rw [source_strandContour, source_interface hf, ite_self]
  refine ⟨c', hc', fun ε x y ↦ hD.eq_of_joined fun f hf k h ↦ ?_⟩
  rw [← hc' f hf k, strandContour, interface_of_mem hf, h, ite_self]

/-- If the sites of each of the two colours in a disc are connected, then the interface is a single
strand, and hence the sites of one colour with a neighbour of the other colour are connected. -/
theorem IsDisc.joined_boundarySites_of_connected (hD : IsDisc D S)
    (h : ∀ ε, ∀ x ∈ S, ∀ y ∈ S, c x = ε → c y = ε → Joined {z ∈ S | c z = ε} x y) {ε : ZMod 2}
    {x y : ℤ × ℤ} (hx : x ∈ boundarySites S c ε) (hy : y ∈ boundarySites S c ε) :
    Joined (boundarySites S c ε) x y := by
  -- The edges of `x` and `y` to neighbours of the other colour are sides of faces.
  have key {x : ℤ × ℤ} (hx : x ∈ boundarySites S c ε) : ∃ w ∈ S, c w = ε + 1 ∧
      ∃ f ∈ D, ∃ k, interface D c k f = 1 ∧ (f.vert k = x ∧ f.vert (k + 1) = w ∨
        f.vert k = w ∧ f.vert (k + 1) = x) := by
    obtain ⟨hxS, hcx, w, hw, hxw, hcw⟩ := hx
    have hcw : c w = ε + 1 := zmod_two_eq_add_one (hcx ▸ hcw)
    obtain ⟨f, hf, k, h⟩ := hD.side x hxS w hw hxw
    refine ⟨w, hw, hcw, f, hf, k, ?_, h⟩
    rw [interface_of_mem hf, disagree]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, hcx, hcw] <;> clear * - <;>
      revert ε <;> decide
  obtain ⟨w, hw, hcw, f, hf, k, hk, hx'⟩ := key hx
  obtain ⟨w', hw', hcw', f', hf', k', hk', hy'⟩ := key hy
  obtain ⟨c', hc', hconst⟩ := hD.exists_colouring c f
  have h₁ : c' x = c' y := hconst ε _ _ (h ε x hx.1 y hy.1 hx.2.1 hy.2.1)
  have h₂ : c' w = c' w' := hconst (ε + 1) _ _ (h _ w hw w' hw' hcw hcw')
  have h₃ : disagree c' k' f' = 1 := by
    have h₄ := hc' f hf k
    rw [strandContour, ite_eq_left (.refl _), hk] at h₄
    rw [h₄]
    rcases hx' with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hy' with ⟨h'', h'''⟩ | ⟨h'', h'''⟩ <;>
      simp only [disagree, h, h', h'', h''', h₁, h₂, add_comm]
  have hff' : (strandGraph (interface D c)).Reachable f f' := by
    rw [← hc' f' hf', strandContour] at h₃
    split_ifs at h₃ with h
    · exact h
    · exact absurd h₃ (by decide)
  exact hD.joined_boundarySites hff' hk hk' (hx'.imp (·.1.symm) (·.2.symm))
    (hy'.imp (·.1.symm) (·.2.symm)) hx.2.1 hy.2.1

end

end TruthMines.Core.Probability.StatMech.TriangularLattice
