module

public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.Honeycomb

/-!
# Walks on the honeycomb lattice as lists of labels

A walk is given by its first vertex and the list of the labels of its edges, with the last edge
first. The translations and the point reflections of the lattice preserve the labels, so whether a
walk is self-avoiding depends only on the list (`nodup_trail_iff`), and one can cut, join and
reverse walks as lists.

`winding` is the total turning of a walk in units of `π / 3`, read from its last edge to its first
one. This is for walks without backtracking, that is, consecutive labels are different
(`turning_trail`). Equal consecutive labels contribute `0`. The two consequences of the theorem of
turning tangents for walks are:

* `winding_loop`: the winding of a loop at the end of a self-avoiding walk from a point which sees
  the loop in a half-plane;
* `abs_winding_le_three`: the winding of a self-avoiding walk is at most `3` in absolute value if
  each end point sees the walk in the half-plane which is symmetric around the edge at this end
  point.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open Real HoneycombVertex

/-! ### Trails -/

/-- The last vertex of the walk from `v` with labels `l`. The last label is the first one of the
list. -/
def walkEnd (v : HoneycombVertex) : List (Fin 3) → HoneycombVertex
  | [] => v
  | i :: l => step i (walkEnd v l)

/-- The vertices of the walk from `v` with labels `l`, with the last vertex first. -/
def trail (v : HoneycombVertex) : List (Fin 3) → List HoneycombVertex
  | [] => [v]
  | i :: l => step i (walkEnd v l) :: trail v l

theorem trail_eq_cons (v : HoneycombVertex) (l : List (Fin 3)) :
    ∃ t, trail v l = walkEnd v l :: t := by
  cases l <;> exact ⟨_, rfl⟩

theorem walkEnd_mem_trail (v : HoneycombVertex) (l : List (Fin 3)) : walkEnd v l ∈ trail v l := by
  obtain ⟨t, h⟩ := trail_eq_cons v l
  simp [h]

theorem length_trail (v : HoneycombVertex) (l : List (Fin 3)) :
    (trail v l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [trail, ih]

theorem walkEnd_append (v : HoneycombVertex) (l₁ l₂ : List (Fin 3)) :
    walkEnd v (l₁ ++ l₂) = walkEnd (walkEnd v l₂) l₁ := by
  induction l₁ with
  | nil => rfl
  | cons i l ih => simp [walkEnd, ih]

theorem trail_concat (v : HoneycombVertex) (l : List (Fin 3)) (j : Fin 3) :
    trail v (l ++ [j]) = trail (step j v) l ++ [v] := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [trail, ih, walkEnd_append, walkEnd]

theorem getLast_trail (v : HoneycombVertex) (l : List (Fin 3)) (h : trail v l ≠ []) :
    (trail v l).getLast h = v := by
  cases l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i => simp [trail_concat]

theorem getLast_map_trail {v x : HoneycombVertex} {l : List (Fin 3)} {t : List HoneycombVertex}
    (h : trail v l = x :: t) :
    (x.toPlane :: t.map toPlane).getLast (List.cons_ne_nil _ _) = v.toPlane := by
  have h₁ : (x.toPlane :: t.map toPlane).getLast (List.cons_ne_nil _ _) =
      ((x :: t).map toPlane).getLast (by simp) := rfl
  have h₂ := getLast_trail v l (by simp [h])
  simp only [h] at h₂
  rw [h₁, List.getLast_map, h₂]

/-- The vertices of the walk after its first one. -/
theorem exists_trail_append (v : HoneycombVertex) (l₁ l₂ : List (Fin 3)) :
    ∃ t, trail (walkEnd v l₂) l₁ = t ++ [walkEnd v l₂] ∧ trail v (l₁ ++ l₂) = t ++ trail v l₂ := by
  induction l₁ with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨t, h₁, h₂⟩ := ih
    exact ⟨step i (walkEnd (walkEnd v l₂) l) :: t, by simp [trail, h₁],
      by simp [trail, h₂, walkEnd_append]⟩

theorem trail_subset_append_left (v : HoneycombVertex) (l₁ l₂ : List (Fin 3)) :
    trail (walkEnd v l₂) l₁ ⊆ trail v (l₁ ++ l₂) := by
  obtain ⟨t, h₁, h₂⟩ := exists_trail_append v l₁ l₂
  rw [h₁, h₂]
  exact List.append_subset.2 ⟨List.subset_append_left _ _,
    List.subset_append_of_subset_right _ (by simp [walkEnd_mem_trail])⟩

theorem trail_subset_append_right (v : HoneycombVertex) (l₁ l₂ : List (Fin 3)) :
    trail v l₂ ⊆ trail v (l₁ ++ l₂) := by
  obtain ⟨t, -, h₂⟩ := exists_trail_append v l₁ l₂
  exact h₂ ▸ List.subset_append_right _ _

theorem trail_reverse (v : HoneycombVertex) (l : List (Fin 3)) :
    trail (walkEnd v l) l.reverse = (trail v l).reverse := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, trail_concat, walkEnd, step_step, ih, trail, List.reverse_cons]

theorem walkEnd_reverse (v : HoneycombVertex) (l : List (Fin 3)) :
    walkEnd (walkEnd v l) l.reverse = v := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.reverse_cons, walkEnd_append, walkEnd, walkEnd, walkEnd, step_step, ih]

theorem mem_trail_iff {v w : HoneycombVertex} {l : List (Fin 3)} :
    w ∈ trail v l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ w = walkEnd v l₂ := by
  constructor
  · induction l with
    | nil => intro h; exact ⟨[], [], rfl, by simpa [trail, walkEnd] using h⟩
    | cons i l ih =>
      intro h
      rcases List.mem_cons.1 h with h | h
      · exact ⟨[], i :: l, rfl, h⟩
      · obtain ⟨l₁, l₂, rfl, h'⟩ := ih h
        exact ⟨i :: l₁, l₂, rfl, h'⟩
  · rintro ⟨l₁, l₂, rfl, rfl⟩
    exact trail_subset_append_right v l₁ l₂ (walkEnd_mem_trail v l₂)

/-- A relation holds along a trail if it holds for the edges between vertices of the trail. -/
theorem isChain_trail {R : HoneycombVertex → HoneycombVertex → Prop} {v : HoneycombVertex}
    (l : List (Fin 3)) (h : ∀ i, ∀ w ∈ trail v l, step i w ∈ trail v l → R (step i w) w) :
    (trail v l).IsChain R := by
  induction l with
  | nil => simp [trail]
  | cons i l ih =>
    have h₁ := ih fun j w hw hw' ↦ h j w (.tail _ hw) (.tail _ hw')
    have h₂ := h i _ (.tail _ (walkEnd_mem_trail v l)) (.head _)
    obtain ⟨t, ht⟩ := trail_eq_cons v l
    rw [ht] at h₁
    rw [trail, ht, List.isChain_cons_cons]
    exact ⟨h₂, h₁⟩

/-! ### Symmetries -/

/-- The first vertex of the walks: the point `1`, where the edge from `0` with label `0` ends. -/
def walkOrigin : HoneycombVertex := ⟨1, 0, 0, .inr rfl⟩

/-- The symmetry of the lattice which preserves the labels of the edges and maps `walkOrigin` to
`v`: a translation or a point reflection. -/
def frame (v w : HoneycombVertex) : HoneycombVertex where
  x := v.x + (2 * (v.x + v.y + v.z) - 1) * (w.x - 1)
  y := v.y + (2 * (v.x + v.y + v.z) - 1) * w.y
  z := v.z + (2 * (v.x + v.y + v.z) - 1) * w.z
  sum_eq := by
    have h₁ := v.sum_eq
    have h₂ := w.sum_eq
    rcases h₁ with h₁ | h₁ <;> rw [h₁] <;> omega

theorem frame_walkOrigin (v : HoneycombVertex) : frame v walkOrigin = v := by
  ext <;> simp [frame, walkOrigin]

theorem frame_step (v w : HoneycombVertex) (i : Fin 3) :
    frame v (step i w) = step i (frame v w) := by
  rcases v.sum_eq with h₁ | h₁ <;> fin_cases i <;> ext <;> simp only [frame, step, h₁] <;>
    linarith

theorem frame_injective (v : HoneycombVertex) : Function.Injective (frame v) := by
  intro w w' h
  rcases v.sum_eq with h₁ | h₁ <;> simp only [frame, h₁, HoneycombVertex.ext_iff] at h ⊢ <;> omega

theorem frame_walkEnd (v w : HoneycombVertex) (l : List (Fin 3)) :
    frame v (walkEnd w l) = walkEnd (frame v w) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [walkEnd, walkEnd, frame_step, ih]

theorem map_frame_trail (v w : HoneycombVertex) (l : List (Fin 3)) :
    (trail w l).map (frame v) = trail (frame v w) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [trail, trail, List.map_cons, ih, frame_step, frame_walkEnd]

theorem trail_eq_map (v : HoneycombVertex) (l : List (Fin 3)) :
    trail v l = (trail walkOrigin l).map (frame v) := by
  rw [map_frame_trail, frame_walkOrigin]

/-! ### Self-avoiding walks -/

/-- The walks with labels `l` visit no vertex twice. -/
def IsSelfAvoiding (l : List (Fin 3)) : Prop := (trail walkOrigin l).Nodup

theorem nodup_trail_iff (v : HoneycombVertex) {l : List (Fin 3)} :
    (trail v l).Nodup ↔ IsSelfAvoiding l := by
  rw [trail_eq_map, List.nodup_map_iff (frame_injective v), IsSelfAvoiding]

theorem isSelfAvoiding_nil : IsSelfAvoiding [] := by simp [IsSelfAvoiding, trail]

theorem IsSelfAvoiding.reverse {l : List (Fin 3)} (h : IsSelfAvoiding l) :
    IsSelfAvoiding l.reverse := by
  rw [← nodup_trail_iff (walkEnd walkOrigin l), trail_reverse, List.nodup_reverse]
  exact h

theorem IsSelfAvoiding.of_append {l₁ l₂ : List (Fin 3)} (h : IsSelfAvoiding (l₁ ++ l₂)) :
    IsSelfAvoiding l₁ ∧ IsSelfAvoiding l₂ := by
  obtain ⟨t, h₁, h₂⟩ := exists_trail_append walkOrigin l₁ l₂
  have h₃ := h
  rw [IsSelfAvoiding, h₂] at h₃
  refine ⟨?_, h₃.of_append_right⟩
  rw [← nodup_trail_iff (walkEnd walkOrigin l₂), h₁]
  obtain ⟨t', h₄⟩ := trail_eq_cons walkOrigin l₂
  rw [h₄, ← List.singleton_append, ← List.append_assoc] at h₃
  exact h₃.of_append_left

theorem IsSelfAvoiding.isChain_ne {l : List (Fin 3)} (h : IsSelfAvoiding l) :
    l.IsChain (· ≠ ·) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h₁ := ih (h.of_append (l₁ := [i])).2
    cases l with
    | nil => simp
    | cons j l =>
      refine List.isChain_cons_cons.2 ⟨?_, h₁⟩
      rintro rfl
      rw [IsSelfAvoiding, trail, walkEnd, step_step] at h
      exact (List.nodup_cons.1 h).1 (.tail _ (walkEnd_mem_trail _ _))

/-! ### The winding of a walk -/

/-- The total turning along the list `l` of labels, in units of `π / 3`, if consecutive labels are
different (`turning_trail`). Equal consecutive labels, which belong to a step back along the same
edge, contribute `0`. The last edge of a walk is the first one of its list, so this is the turning
of the reversed walk. -/
def winding : List (Fin 3) → ℤ
  | i :: j :: l => labelTurn i j + winding (j :: l)
  | _ => 0

theorem turning_trail (v : HoneycombVertex) (l : List (Fin 3)) (h : l.IsChain (· ≠ ·)) :
    turning ((trail v l).map toPlane) = winding l * (π / 3) := by
  induction l with
  | nil => simp [trail, turning, winding]
  | cons i l ih =>
    cases l with
    | nil => simp [trail, turning, winding]
    | cons j l =>
      rw [List.isChain_cons_cons] at h
      have h₁ := ih h.2
      have h₂ := turnAngle_step h.1 (step j (walkEnd v l))
      rw [step_step] at h₂
      obtain ⟨t, ht⟩ := trail_eq_cons v l
      rw [trail, ht] at h₁
      rw [trail, trail, ht, winding]
      simp only [List.map_cons, turning, walkEnd] at h₁ ⊢
      rw [h₁, h₂]
      push_cast
      ring

theorem simplePath_trail {v : HoneycombVertex} (l : List (Fin 3)) (h : (trail v l).Nodup) :
    SimplePath ((trail v l).map toPlane) := by
  induction l with
  | nil => simp [trail, SimplePath]
  | cons i l ih =>
    have h₁ := ih (List.nodup_cons.1 h).2
    cases l with
    | nil => simp [trail, SimplePath]
    | cons j l =>
      have hij : i ≠ j :=
        (List.isChain_cons_cons.1 ((nodup_trail_iff v).1 h).isChain_ne).1
      have h₂ := corner_step hij (step j (walkEnd v l))
      rw [step_step] at h₂
      simp only [trail, List.nodup_cons, List.mem_cons, not_or, walkEnd] at h
      have h₃ : (trail v l).IsChain fun p q ↦ Separated (step i (step j (walkEnd v l))).toPlane
          (step j (walkEnd v l)).toPlane p.toPlane q.toPlane := by
        refine isChain_trail l fun k w hw hw' ↦ ?_
        have ne₁ {x} (hx : x ∈ trail v l) : x ≠ step j (walkEnd v l) := fun e ↦ h.2.1 (e ▸ hx)
        have ne₂ {x} (hx : x ∈ trail v l) : x ≠ step i (step j (walkEnd v l)) :=
          fun e ↦ h.1.2 (e ▸ hx)
        exact (separated_edges (ne₁ hw) (ne₂ hw) (ne₁ hw') (ne₂ hw')).swap_left.swap_right
      rw [← List.isChain_map (R := Separated _ _) toPlane] at h₃
      obtain ⟨t, ht⟩ := trail_eq_cons v l
      rw [trail, ht] at h₁
      rw [ht] at h₃
      rw [trail, trail, ht]
      exact ⟨h₂, h₃, h₁⟩

/-- **The winding of a loop** at the end `v` of a self-avoiding walk `p` from `s`. The loop leaves
`v` along the edge `j` and comes back along the edge `i`. If `s` sees the loop in a half-plane, the
walk `p` is outside of the loop, and this determines the winding. -/
theorem winding_loop {s : HoneycombVertex} {p q : List (Fin 3)} {i j : Fin 3} {u : ℂ}
    (h : (trail s (q ++ [j] ++ p)).Nodup) (hij : i ≠ j)
    (hq : walkEnd s (i :: (q ++ [j] ++ p)) = walkEnd s p)
    (hu : ∀ w ∈ trail (step j (walkEnd s p)) q, 0 < planeDot u (w.toPlane - s.toPlane)) :
    winding (i :: (q ++ [j])) = -(5 * labelTurn i j) := by
  obtain ⟨v, hv⟩ : ∃ v, v = walkEnd s p := ⟨_, rfl⟩
  obtain ⟨t, ht₁, ht₂⟩ := exists_trail_append s (q ++ [j]) p
  rw [← hv] at hq hu ht₁
  rw [trail_concat] at ht₁
  obtain rfl := List.append_cancel_right ht₁
  rw [ht₂, List.nodup_append'] at h
  obtain ⟨hQ, hP, hd⟩ := h
  have hw : walkEnd v (q ++ [j]) = step i v := by
    rw [walkEnd, walkEnd_append, ← hv] at hq
    rw [← hq, step_step, hq]
  have hw' : walkEnd (step j v) q = step i v := by simpa [walkEnd_append, walkEnd] using hw
  -- the loop has at least three vertices
  obtain ⟨k, q, rfl⟩ : ∃ k q', q = k :: q' := by
    cases q with
    | nil => exact absurd (step_left_injective hw').symm hij
    | cons k q' => exact ⟨k, q', rfl⟩
  obtain ⟨l, hd'⟩ := trail_eq_cons (step j v) q
  obtain ⟨d, hd''⟩ : ∃ d, d = walkEnd (step j v) q := ⟨_, rfl⟩
  rw [← hd''] at hd'
  have hQ' : trail (step j v) (k :: q) = step i v :: d :: l := by
    rw [trail, hd', ← hw', walkEnd]
  have hvP : v ∈ trail s p := hv ▸ walkEnd_mem_trail s p
  have hvQ : v ∉ trail (step j v) (k :: q) := fun h ↦ hd h hvP
  have hiQ : step i v ∈ trail (step j v) (k :: q) := by simp [hQ']
  have hjQ : step j v ∈ trail (step j v) (k :: q) := by
    simpa [walkEnd] using trail_subset_append_right (step j v) (k :: q) []
      (walkEnd_mem_trail _ _)
  have hik : i ≠ k := by
    rintro rfl
    refine hvQ ?_
    have : d = v := by rw [← step_step i v, ← hw', walkEnd, step_step, hd'']
    simp [hQ', this]
  have hQ₂ : (trail v (k :: q ++ [j])).Nodup := by
    rw [trail_concat]
    exact List.nodup_append'.2 ⟨hQ, by simp, by simpa using hvQ⟩
  have hne : (i :: (k :: q ++ [j])).IsChain (· ≠ ·) :=
    List.isChain_cons_cons.2 ⟨hik, ((nodup_trail_iff v).1 hQ₂).isChain_ne⟩
  have ht := turning_trail v _ hne
  obtain ⟨P, hP'⟩ := trail_eq_cons s p
  rw [← hv] at hP'
  have eP : (trail s p).map toPlane = v.toPlane :: P.map toPlane := by rw [hP']; rfl
  have eQ : (trail (step j v) (k :: q)).map toPlane =
      (step i v).toPlane :: d.toPlane :: l.map toPlane := by rw [hQ']; rfl
  have key := turning_loop (u := u) (v := v.toPlane) (c := (step i v).toPlane) (d := d.toPlane)
    (z := (step j v).toPlane) (l := l.map toPlane) (P := P.map toPlane) ?_ ?_ ?_
    (corner_step hij v) ?_ ?_ ?_
  · rw [turnAngle_loop hij] at key
    have e : (trail v (i :: (k :: q ++ [j]))).map toPlane =
        v.toPlane :: (step i v).toPlane :: d.toPlane :: (l.map toPlane ++ [v.toPlane]) := by
      rw [trail, trail_concat, hQ', hw, step_step]
      simp
    rw [e, key] at ht
    have hπ : π / 3 ≠ 0 := by positivity
    exact_mod_cast (mul_right_cancel₀ hπ ht).symm
  · exact getLast_map_trail (x := step i v) (t := d :: l) hQ'
  · have := simplePath_trail (v := step j v) (i :: k :: q) (by
      rw [trail, hw', step_step]
      exact List.nodup_cons.2 ⟨hvQ, hQ⟩)
    rwa [trail, hw', step_step, hQ'] at this
  · have := simplePath_trail (v := v) (k :: q ++ [j]) hQ₂
    rw [trail_concat, hQ'] at this
    simpa using this
  · rw [← eP, List.isChain_map]
    refine isChain_trail p fun m w hw₁ hw₂ ↦ ?_
    rw [← eQ, List.isChain_map]
    refine isChain_trail (k :: q) fun n x hx₁ hx₂ ↦ ?_
    have ne {x y} (hx : x ∈ trail (step j v) (k :: q)) (hy : y ∈ trail s p) : x ≠ y :=
      fun e ↦ hd hx (e ▸ hy)
    exact (separated_edges (ne hx₁ hw₁) (ne hx₁ hw₂) (ne hx₂ hw₁) (ne hx₂ hw₂)).swap_left.swap_right
  · rw [← eP, List.isChain_map]
    refine isChain_trail p fun m w hw₁ hw₂ ↦ ?_
    have ne {x y} (hx : x ∈ trail (step j v) (k :: q)) (hy : y ∈ trail s p) : y ≠ x :=
      fun e ↦ hd hx (e ▸ hy)
    exact (separated_chord hij (ne hiQ hw₁) (ne hjQ hw₁) (ne hiQ hw₂) (ne hjQ hw₂)).swap_right
  · intro x hx
    rw [← eQ, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rw [getLast_map_trail hP']
    exact hu w hw

/-- The winding of a self-avoiding walk is at most `3` in absolute value if its two end points see
the walk in the half-planes which are symmetric around the last and the first edge. -/
theorem abs_winding_le_three {s w : HoneycombVertex} {i j : Fin 3} {q : List (Fin 3)}
    (h : (trail s (i :: (q ++ [j]))).Nodup) (hw : walkEnd s (i :: (q ++ [j])) = w)
    (h₁ : ∀ x ∈ trail (step j s) q,
      0 < planeDot ((step j s).toPlane - s.toPlane) (x.toPlane - s.toPlane))
    (h₂ : 0 ≤ planeDot ((step j s).toPlane - s.toPlane) (w.toPlane - s.toPlane))
    (h₃ : ∀ x ∈ trail (step j s) q,
      0 < planeDot ((step i w).toPlane - w.toPlane) (x.toPlane - w.toPlane))
    (h₄ : 0 ≤ planeDot ((step i w).toPlane - w.toPlane) (s.toPlane - w.toPlane)) :
    |winding (i :: (q ++ [j]))| ≤ 3 := by
  obtain ⟨t, ht⟩ := trail_eq_cons (step j s) q
  have hq : walkEnd (step j s) q = step i w := by
    rw [← hw, walkEnd, step_step, walkEnd_append]; rfl
  rw [hq] at ht
  have e : trail s (i :: (q ++ [j])) = w :: step i w :: (t ++ [s]) := by
    rw [trail, trail_concat, ht, ← hw]; rfl
  have hne := ((nodup_trail_iff s).1 h).isChain_ne
  have h₅ := simplePath_trail _ h
  have h₆ := turning_trail s _ hne
  have hws : w.toPlane ≠ s.toPlane := by
    intro h'
    rw [toPlane_injective h'] at e
    rw [e] at h
    exact (List.nodup_cons.1 h).1 (by simp)
  have e' : (trail s (i :: (q ++ [j]))).map toPlane =
      w.toPlane :: (step i w).toPlane :: (t.map toPlane ++ [s.toPlane]) := by
    rw [e]; simp
  have hmem {P : ℂ → Prop} (hP : ∀ x ∈ trail (step j s) q, P x.toPlane) :
      ∀ x ∈ (step i w).toPlane :: t.map toPlane, P x := by
    intro x hx
    rw [show (step i w).toPlane :: t.map toPlane = (trail (step j s) q).map toPlane by rw [ht]; rfl,
      List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hP y hy
  have key := abs_turning_le_pi (z := (step j s).toPlane)
    (getLast_map_trail ht) hws (e' ▸ h₅)
    (hmem h₁) h₂ (hmem h₃) h₄
  rw [← e', h₆, abs_mul, abs_of_pos (show (0 : ℝ) < π / 3 by positivity)] at key
  have h₇ : |(winding (i :: (q ++ [j])) : ℝ)| ≤ 3 := by
    have := Real.pi_pos
    by_contra! h'
    nlinarith
  exact_mod_cast h₇

/-- The winding is given modulo `6` by the last label and the type of the last vertex. -/
theorem exists_winding_eq (s : HoneycombVertex) (hs : s.x + s.y + s.z = 0) (l : List (Fin 3))
    (h : (l ++ [0]).IsChain (· ≠ ·)) :
    ∃ (i : Fin 3) (l' : List (Fin 3)) (k : ℤ), l ++ [0] = i :: l' ∧
      winding (l ++ [0]) = 3 - 2 * (i : ℕ) - 3 * ((walkEnd s (l ++ [0])).x +
        (walkEnd s (l ++ [0])).y + (walkEnd s (l ++ [0])).z) + 6 * k := by
  induction l with
  | nil => exact ⟨0, [], 0, rfl, by simp [walkEnd, sum_step, hs, winding]⟩
  | cons i l ih =>
    obtain ⟨j, l', k, h₁, h₂⟩ := ih (h.tail)
    have hij : i ≠ j := by
      rw [List.cons_append, h₁] at h
      exact (List.isChain_cons_cons.1 h).1
    obtain ⟨e, he⟩ : (6 : ℤ) ∣ labelTurn i j + 2 * ((i : ℕ) : ℤ) - 2 * ((j : ℕ) : ℤ) - 3 := by
      refine Int.dvd_of_emod_eq_zero ?_
      revert hij
      clear h h₁ h₂ ih
      revert i j
      decide
    refine ⟨i, l ++ [0], k + e + 1 - ((walkEnd s (l ++ [0])).x + (walkEnd s (l ++ [0])).y +
      (walkEnd s (l ++ [0])).z), rfl, ?_⟩
    rw [List.cons_append, walkEnd, sum_step]
    conv_lhs => rw [h₁]
    rw [winding, ← h₁, h₂]
    linarith

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
