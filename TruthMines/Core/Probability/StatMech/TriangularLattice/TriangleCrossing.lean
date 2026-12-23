module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.Regularity

/-!
# Crossings of a triangle and separation probabilities

`triangleCrossing n k` is the event that an open path in the triangle `{0 ≤ b ≤ a ≤ n}` joins the
side `b = 0` to the part `{(j, j) | k ≤ j}` of the side `a = b`. With the boundary colours `0` on
these two parts of the boundary and `1` on the other two parts, the crossing determines how the
interfaces join the four ends of the parts. By a switching argument, the probability of the crossing
is a boundary value of the separation probability (`measureReal_triangleCrossing`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval Face

variable {N n j k : ℤ} {p : I} {ω : Set (ℤ × ℤ)} {η : ZMod 3 → Face → ZMod 2} {o : Face}
  {x y z : ℤ × ℤ}

/-- An open path in the triangle `{0 ≤ b ≤ a ≤ n}` joins the side `b = 0` to the part
`{(j, j) | k ≤ j}` of the side `a = b`. -/
def triangleCrossing (n k : ℤ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ x y, x.2 = 0 ∧ (y.1 = y.2 ∧ k ≤ y.1) ∧ Joined (triangleSites n ∩ ω) x y}

theorem finite_triangleSites (n : ℤ) : (triangleSites n).Finite :=
  (finite_box (0, 0) (n, n)).subset fun x hx ↦ mem_box.2 (by
    have := mem_triangleSites.1 hx
    omega)

theorem measurableSet_triangleCrossing (n k : ℤ) : MeasurableSet (triangleCrossing n k) :=
  measurableSet_of_finite (finite_triangleSites n) (dependsOn_of_inter fun ω ↦ by
    simp only [triangleCrossing, Set.mem_ofPred_eq, ← Set.inter_assoc, Set.inter_self])

/-! ## Faces outside the triangle -/

/-- With sources at the gates and at another face `o` outside the triangle, the event
`Separated N 0 o` says that `o` and the gate `0` belong to the same strand. -/
theorem separated_iff_of_outer {β : ℤ × ℤ → ZMod 2} (ho : o ∉ triangleFaces N)
    (hog : ∀ j, o ≠ gate N j) (hβ : source (interface (triangleFaces N) β) = pointSource N o)
    (hη : η ∈ contours (triangleFaces N) (pointSource N o)) :
    gate N 0 ∈ strand η o ↔ Separated N 0 o η := by
  have hs (j : ZMod 3) : pointSource N o (gate N j) ≠ 0 := by
    simp [pointSource, Pi.single_apply, (gate_injective N).eq_iff, (hog _).symm]
  have hso : pointSource N o o ≠ 0 := by simp [pointSource, hog]
  constructor
  · intro h
    obtain ⟨c, hc, -⟩ := exists_colouring_of_contour (β := β) (hβ ▸ hη)
    have hc := interface_eq_of_contour hη hc
    have h₁ : gate N (0 + 1) ∉ strand η o := fun h₁ ↦ by
      subst hc
      exact absurd ((isDisc_triangle N).eq_of_ends ho (gate_notMem N 0) (gate_notMem N _) h h₁
        (hog _) (hog _)) ((gate_injective N).ne (by decide))
    exact (dualJoined_of_mem_strand hη h).symm.mono subset_rfl fun f hf hf' ↦
      h₁ (mem_strand_trans hf (mem_strand_comm.1 hf'))
  · intro h
    have h₀ : gate N 0 ∉ strand η (gate N (0 + 1)) := h.left_mem
    have h₁ : o ∉ strand η (gate N (0 + 1)) := h.right_mem
    have h₂ : gate N 2 ∈ strand η (gate N (0 + 1)) := by
      obtain ⟨y, hy, hyK, hys⟩ := exists_mem_strand_ne hη (hs (0 + 1))
      rcases pointSource_ne_zero hys with ⟨j, rfl⟩ | rfl
      · obtain rfl | rfl | rfl := zmod_three_eq j
        exacts [absurd hyK h₀, absurd rfl hy, hyK]
      · exact absurd hyK h₁
    obtain ⟨y, hy, hyK, hys⟩ := exists_mem_strand_ne hη hso
    rcases pointSource_ne_zero hys with ⟨j, rfl⟩ | rfl
    · obtain rfl | rfl | rfl := zmod_three_eq j
      exacts [hyK, absurd (mem_strand_comm.1 hyK) h₁,
        absurd (mem_strand_trans h₂ (mem_strand_comm.1 hyK)) h₁]
    · exact absurd rfl hy

/-- A face outside the triangle and its neighbour in the triangle are separated from the arc at the
same time. -/
theorem separated_outer_iff {i k : ZMod 3} (hN : 0 < N) (ho : o ∉ triangleFaces N)
    (hk : o.nbr k ∈ triangleFaces N) (hs : arcSource N i o = 0) (hi : o ≠ gate N i) :
    Separated N i o (arcInterface N i ω) ↔ Separated N i (o.nbr k) (arcInterface N i ω) := by
  have hoK := notMem_strand_of_outer (ω := ω) hN ho hs
  constructor
  · intro h
    obtain ⟨-, h'⟩ := connectedIn_iff.1 h.symm
    rcases Relation.ReflTransGen.cases_head h' with h' | ⟨g, ⟨hog, hg⟩, h'⟩
    · exact absurd h' hi
    · obtain ⟨⟨l, rfl, hl⟩, -⟩ := openGraph_adj.1 hog
      obtain rfl := (isDisc_triangle N).outer o ho l k (hl.resolve_left ho) hk
      exact (connectedIn_iff.2 ⟨hg, h'⟩).symm
  · exact fun h ↦ h.trans (DualJoined.of_nbr (.inr hk) hoK h.right_mem).symm

/-! ## Boundary colours with four arcs -/

/-- The boundary colour is `1` on the side `a = N` and at the sites `(i, i)` with `i ≤ j`. -/
noncomputable def splitColour (N j : ℤ) (x : ℤ × ℤ) : ZMod 2 :=
  if x.1 = N ∧ 1 ≤ x.2 ∨ x.1 = x.2 ∧ x.1 ≤ j then 1 else 0

theorem splitColour_eq_one (h : x.1 = N ∧ 1 ≤ x.2 ∨ x.1 = x.2 ∧ x.1 ≤ j) : splitColour N j x = 1 :=
  ite_eq_left h

theorem splitColour_eq_zero : splitColour N j x = 0 ↔
    ¬ (x.1 = N ∧ 1 ≤ x.2 ∨ x.1 = x.2 ∧ x.1 ≤ j) := by
  unfold splitColour
  split_ifs with h <;> simp [h]

theorem source_interface_splitColour (hj : 0 ≤ j) (hjN : j + 1 < N) :
    source (interface (triangleFaces N) (splitColour N j)) = pointSource N ⟨j, j, false⟩ := by
  have hD := isDisc_triangle N
  have ho : (⟨j, j, false⟩ : Face) ∉ triangleFaces N := by simp [mem_down]
  have hok : Face.nbr ⟨j, j, false⟩ 2 ∈ triangleFaces N := by simp [mem_up]; omega
  funext f
  by_cases hf : f ∈ triangleFaces N
  · rw [source_interface hf]
    by_contra h
    rcases pointSource_ne_zero (Ne.symm h) with ⟨m, rfl⟩ | rfl
    exacts [gate_notMem N m hf, ho hf]
  by_cases hk : ∃ k, f.nbr k ∈ triangleFaces N
  · obtain ⟨k, hk⟩ := hk
    rw [hD.source_outer hf hk]
    obtain ⟨g, rfl⟩ : ∃ g : Face, f = g.nbr k := ⟨_, (nbr_nbr f k).symm⟩
    rw [nbr_nbr] at hk
    rw [disagree_nbr]
    obtain ⟨a, b, _ | _⟩ := g
    · exact absurd (nbr_mem_of_down hk k) hf
    · have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
      have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
      have h₃ : (0 + 1 : ZMod 3) = 1 := rfl
      have h₄ : (0 + 2 : ZMod 3) = 2 := rfl
      rw [mem_up] at hk
      simp only [disagree, splitColour, pointSource, sum_zmod_three _ 0, h₃, h₄, Pi.add_apply,
        Pi.single_apply]
      obtain rfl | rfl | rfl := zmod_three_eq k <;>
        simp [mem_down, h₁, h₂] at hf ⊢ <;> clear hD ho hok h₁ h₂ h₃ h₄ <;> grind
  · have h₁ : source (interface (triangleFaces N) (splitColour N j)) f = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [interface, ite_eq_right (not_or.2 ⟨hf, fun h ↦ hk ⟨k, h⟩⟩)]
    rw [h₁]
    by_contra h
    rcases pointSource_ne_zero (Ne.symm h) with ⟨m, rfl⟩ | rfl
    exacts [hk ⟨m, nbr_gate_mem (by omega) m⟩, hk ⟨2, hok⟩]

/-- The colour `0` joins the side `b = 0` to the sites `(i, i)` with `j < i` if and only if the
interface joins the gate `0` to the edge between `(j, j)` and `(j + 1, j + 1)`. -/
theorem mem_strand_iff_joined (hj : 0 ≤ j) (hjN : j + 1 < N) :
    gate N 0 ∈ strand (interface (triangleFaces N) (colouring N (splitColour N j) ω))
      ⟨j, j, false⟩ ↔ ∃ x y : ℤ × ℤ, (x.2 = 0 ∧ 1 ≤ x.1) ∧ (y.1 = y.2 ∧ j < y.1) ∧
        Joined {z ∈ triangleSites N | colouring N (splitColour N j) ω z = 0} x y := by
  classical
  set c := colouring N (splitColour N j) ω with hcdef
  have hD := isDisc_triangle N
  have hok : Face.nbr ⟨j, j, false⟩ 2 ∈ triangleFaces N := by simp [mem_up]; omega
  have hgk : (gate N 0).nbr 0 ∈ triangleFaces N := nbr_gate_mem (by omega) 0
  have hc₀ {x : ℤ × ℤ} (hx : x ∉ innerSites N)
      (h : ¬ (x.1 = N ∧ 1 ≤ x.2 ∨ x.1 = x.2 ∧ x.1 ≤ j)) : c x = 0 := by
    rw [hcdef, colouring_of_notMem hx, splitColour_eq_zero.2 h]
  have hc₁ {t : ℤ} (h : t ≤ j) : c (t, t) = 1 := by
    rw [hcdef, colouring_of_notMem (by simp [mem_innerSites]), splitColour_eq_one (.inr ⟨rfl, h⟩)]
  have hbot {t : ℤ} (h : 1 ≤ t) : c (t, 0) = 0 :=
    hc₀ (by simp [mem_innerSites]) (by simp only; omega)
  have hdiag {t : ℤ} (h : j < t) (h' : t < N) : c (t, t) = 0 :=
    hc₀ (by simp [mem_innerSites]) (by simp only; omega)
  -- The interface starts at both edges.
  have ho : interface (triangleFaces N) c 2 ⟨j, j, false⟩ = 1 := by
    rw [interface_of_nbr_mem hok, disagree, show (2 + 1 : ZMod 3) = 0 from rfl, vert_down_two,
      vert_down_zero, hc₁ le_rfl, hdiag (by omega) hjN, add_zero]
  constructor
  · intro h
    have hg : interface (triangleFaces N) c 0 (gate N 0) = 1 := by
      rw [interface_of_nbr_mem hgk, disagree, zero_add, gate_zero, vert_down_zero, vert_down_one,
        zero_add, neg_add_cancel, hbot le_rfl, hc₁ hj, zero_add]
    exact ⟨(1, 0), (j + 1, j + 1), ⟨rfl, le_rfl⟩, ⟨rfl, by simp⟩, (hD.joined_side h ho hg (.inr rfl)
      (.inl (by simp)) (hdiag (by omega) hjN) (hbot le_rfl)).symm⟩
  · rintro ⟨x, y, hx, hy, h⟩
    by_contra hg
    obtain ⟨c', hc', hconst⟩ := hD.exists_colouring c ⟨j, j, false⟩
    have hyS := mem_triangleSites.1 h.right_mem.1
    have hxS := mem_triangleSites.1 h.left_mem.1
    have hyN : y.1 < N := by
      by_contra hyN
      have := h.right_mem.2
      rw [hcdef, colouring_of_notMem (by rw [mem_innerSites]; omega),
        splitColour_eq_one (.inl (by omega))] at this
      exact absurd this (by decide)
    -- The four parts of the boundary are connected.
    have h₁ : c' (1, 0) = c' x := by
      obtain ⟨a, b⟩ := x
      obtain ⟨rfl, hx⟩ := hx
      exact hconst 0 _ _ (Joined.row (fun t ht ht' ↦
        ⟨mem_triangleSites.2 (by simp only at *; omega), hbot ht⟩) hx)
    have h₂ : c' (j + 1, j + 1) = c' y := by
      obtain ⟨a, b⟩ := y
      obtain ⟨hab, hy⟩ := hy
      obtain rfl : a = b := hab
      exact hconst 0 _ _ (Joined.diagonal (fun t ht ht' ↦ ⟨mem_triangleSites.2 (by
        simp only at *; omega), hdiag (by omega) (by simp only at *; omega)⟩) hy)
    have h₃ : c' (0, 0) = c' (j, j) :=
      hconst 1 _ _ (Joined.diagonal (fun t ht ht' ↦ ⟨mem_triangleSites.2 (by simp only; omega),
        hc₁ ht'⟩) hj)
    have hη := isContour_interface (triangleFaces N) c
    -- The strand of the second edge does not contain the first one.
    have h₄ : c' (1, 0) = c' (0, 0) := by
      have h₀ : disagree c' 0 (gate N 0) = 0 := by
        rw [← disagree_nbr, ← hc' _ hgk 0]
        refine (hη.strandContour _ _ _).trans ?_
        rw [strandContour]
        exact ite_eq_right hg
      simpa using CharTwo.add_eq_zero.1 h₀
    have h₅ : c' (j, j) + c' (j + 1, j + 1) = 1 := by
      have h₀ : disagree c' 2 ⟨j, j, false⟩ = 1 := by
        rw [← disagree_nbr, ← hc' _ hok 2]
        refine (hη.strandContour _ _ _).trans ?_
        rw [strandContour, ite_eq_left (SimpleGraph.Reachable.refl _), ho]
      simpa [disagree, show (2 + 1 : ZMod 3) = 0 from rfl] using h₀
    rw [h₂, ← hconst 0 x y h, ← h₁, h₄, h₃, CharTwo.add_self_eq_zero] at h₅
    exact absurd h₅ (by decide)

/-- A path of the colour `0` between these parts of the boundary is a closed crossing of the
triangle of the interior sites. -/
theorem joined_iff_triangleCrossing (hk : 0 ≤ k) :
    (∃ x y : ℤ × ℤ, (x.2 = 0 ∧ 1 ≤ x.1) ∧ (y.1 = y.2 ∧ k + 1 < y.1) ∧
      Joined {z ∈ triangleSites (n + 3) | colouring (n + 3) (splitColour (n + 3) (k + 1)) ω z = 0}
        x y) ↔ translation (2, 1) ⁻¹' ωᶜ ∈ triangleCrossing n k := by
  set T := {z ∈ triangleSites (n + 3) |
    colouring (n + 3) (splitColour (n + 3) (k + 1)) ω z = 0} with hT
  have hinner {z : ℤ × ℤ} (hz : z ∈ innerSites (n + 3)) : z ∈ T ↔ z ∈ ωᶜ := by
    rw [hT, Set.mem_ofPred_eq, colouring_eq_zero hz]
    refine and_iff_right ?_
    rw [mem_innerSites] at hz
    rw [mem_triangleSites]
    omega
  have houter {z : ℤ × ℤ} (hz : z ∈ triangleSites (n + 3)) (hz' : z ∉ innerSites (n + 3)) :
      z ∈ T ↔ ¬ (z.1 = n + 3 ∧ 1 ≤ z.2 ∨ z.1 = z.2 ∧ z.1 ≤ k + 1) := by
    rw [hT, Set.mem_ofPred_eq, colouring_of_notMem hz', splitColour_eq_zero]
    exact and_iff_right hz
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    -- Remove the sites on the boundary at both ends.
    obtain ⟨a, ha, b, hab, h⟩ := h.exists_last_exit (C := {z : ℤ × ℤ | z.2 = 0}) hx.1 fun h₀ ↦ by
      have : y.2 = 0 := h₀
      omega
    obtain ⟨⟨hbT, hbT'⟩, hb₀⟩ := h.left_mem
    have hab := triangular_adj.1 (openGraph_adj.1 hab).1
    have haS := mem_triangleSites.1 ha.1.1
    have ha₀ : a.2 = 0 := ha.2
    have hb₀ : b.2 ≠ 0 := hb₀
    have hbS := mem_triangleSites.1 hbT
    have hb : ¬ b.1 = b.2 := fun hb ↦
      (houter hbT (by rw [mem_innerSites]; omega)).1 ⟨hbT, hbT'⟩ (.inr (by omega))
    obtain ⟨a', ha', b', hab', h⟩ := h.symm.exists_last_exit (C := {z : ℤ × ℤ | z.1 = z.2}) hy.1 hb
    have hmem {z : ℤ × ℤ} (hz : z ∈ (T \ {z | z.2 = 0}) \ {z | z.1 = z.2}) :
        z ∈ innerSites (n + 3) := by
      obtain ⟨⟨hzT, hz₀⟩, hz₁⟩ := hz
      have hzS := mem_triangleSites.1 hzT.1
      have hz₀ : z.2 ≠ 0 := hz₀
      have hz₁ : z.1 ≠ z.2 := hz₁
      by_contra hz
      have := (houter hzT.1 hz).1 hzT
      rw [mem_innerSites] at hz
      omega
    have hab' := triangular_adj.1 (openGraph_adj.1 hab').1
    have hb'i := mem_innerSites.1 (hmem h.left_mem)
    have ha₁ : a'.1 = a'.2 := ha'.2
    have ha₂ : ¬ a'.1 ≤ k + 1 := fun h₂ ↦
      (houter ha'.1.1.1 (by rw [mem_innerSites]; omega)).1 ha'.1.1 (.inr ⟨ha₁, h₂⟩)
    refine ⟨(translation (2, 1)).symm b, (translation (2, 1)).symm b', ?_, ?_,
      Joined.map (translation (2, 1)).symm h.symm fun z hz ↦ ⟨?_, ?_⟩⟩
    · change b.2 - 1 = 0
      omega
    · change b'.1 - 2 = b'.2 - 1 ∧ k ≤ b'.1 - 2
      omega
    · have := mem_innerSites.1 (hmem hz)
      change 0 ≤ z.2 - 1 ∧ z.2 - 1 ≤ z.1 - 2 ∧ z.1 - 2 ≤ n
      omega
    · change translation (2, 1) ((translation (2, 1)).symm z) ∈ ωᶜ
      rw [RelIso.apply_symm_apply]
      exact (hinner (hmem hz)).1 hz.1.1
  · rintro ⟨x, y, hx, hy, h⟩
    have hxS := mem_triangleSites.1 h.left_mem.1
    have hyS := mem_triangleSites.1 h.right_mem.1
    have h' : Joined T (translation (2, 1) x) (translation (2, 1) y) :=
      h.map (translation (2, 1)) fun z hz ↦ (hinner (by
        have := mem_triangleSites.1 hz.1
        rw [mem_innerSites]
        simp only [translation_apply]
        omega)).2 hz.2
    refine ⟨(x.1 + 2, 0), (y.1 + 2, y.1 + 2), ⟨rfl, by simp only; omega⟩,
      ⟨rfl, by simp only; omega⟩,
      ((Joined.of_adj ?_ ?_ h'.left_mem).trans h').trans (Joined.of_adj ?_ h'.right_mem ?_)⟩
    · simp [triangular_adj, hx]
    · refine (houter (mem_triangleSites.2 ?_) (by simp [mem_innerSites])).2 ?_ <;>
        simp only <;> omega
    · simp [triangular_adj]; omega
    · refine (houter (mem_triangleSites.2 ?_) (by simp [mem_innerSites])).2 ?_ <;>
        simp only <;> omega

/-- **Crossing probabilities are boundary values of the separation probability.** Let `p = 1 / 2`
and `0 ≤ k ≤ n`. The probability of the crossing is the separation probability of the face at
`(k + 1, k + 1)` in the triangle of size `n + 3`. -/
theorem measureReal_triangleCrossing (hp : (p : ℝ) = 1 / 2) (hk : 0 ≤ k) (hkn : k ≤ n) :
    setBer(Set.univ, p).real (triangleCrossing n k) =
      separation p (n + 3) 0 ⟨k + 1, k + 1, true⟩ := by
  have hN : 0 < n + 3 := by omega
  set o : Face := ⟨k + 1, k + 1, false⟩
  have ho : o ∉ triangleFaces (n + 3) := by simp [o, mem_down]
  have hog (j : ZMod 3) : o ≠ gate (n + 3) j := by
    obtain rfl | rfl | rfl := zmod_three_eq j <;> simp [o] <;> omega
  have hs := source_interface_splitColour (N := n + 3) (j := k + 1) (by omega) (by omega)
  have hv : o.nbr 2 = ⟨k + 1, k + 1, true⟩ := rfl
  have hA := measurableSet_preimage (translation (2, 1)) (measurableSet_triangleCrossing n k)
  rw [← measureReal_preimage (translation (2, 1)) (measurableSet_triangleCrossing n k),
    ← measureReal_compl_mem hp hA, separation, ← hv]
  have h₁ := measureReal_interface hp (N := n + 3) (splitColour (n + 3) (k + 1))
    fun η ↦ gate (n + 3) 0 ∈ strand η o
  simp only [o, mem_strand_iff_joined (show 0 ≤ k + 1 by omega) (show k + 1 + 1 < n + 3 by omega),
    joined_iff_triangleCrossing hk] at h₁
  refine h₁.trans ?_
  have h₂ : {ω | Separated (n + 3) 0 (o.nbr 2) (arcInterface (n + 3) 0 ω)} =
      {ω | Separated (n + 3) 0 o (arcInterface (n + 3) 0 ω)} := Set.ext fun ω ↦
    (separated_outer_iff hN ho (by rw [hv, mem_up]; omega) (by simp only [arcSource, Pi.add_apply,
      Pi.single_apply, hog, ite_false, add_zero]) (hog 0)).symm
  rw [h₂]
  rw [measureReal_arcInterface hp hN 0 fun η ↦ Separated (n + 3) 0 o η, card_separated, hs]
  refine congrArg (fun m : ℕ ↦ (m : ℝ) / _) (Nat.card_congr (Equiv.subtypeEquivRight fun η ↦ ?_))
  exact and_congr_right fun hη ↦ separated_iff_of_outer ho hog hs hη

end TruthMines.Core.Probability.StatMech.TriangularLattice
