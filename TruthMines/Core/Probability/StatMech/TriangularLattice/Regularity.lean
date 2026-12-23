module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.Observable
public import TruthMines.Core.Probability.StatMech.TriangularLattice.OneArm

/-!
# Regularity of the separation probabilities

A face near the strand which joins two gates is the origin of a path of each colour to these gates.
One of the two paths is an arm, and the one-arm estimate shows that this is unlikely.

* `exists_separation_sub_le`: the separation probabilities are equicontinuous, uniformly in the size
  of the triangle;
* `exists_armProbability_le`: `armProbability N c f` tends to zero for `N → ∞`, uniformly over the
  faces `f` whose neighbours belong to the triangle;
* `separation_eq_zero`: the function `h i` vanishes on the arc `i`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval Face

variable {N r R : ℤ} {f g v w : Face} {i j k m : ZMod 3} {p : I} {ω : Set (ℤ × ℤ)}
  {x y z x₀ : ℤ × ℤ} {ε : ZMod 2}

/-! ## The boundary -/

/-- The corners of the triangle. The gate `i` lies at the corner `i`. -/
def corner (N : ℤ) : ZMod 3 → ℤ × ℤ := ![(0, 0), (N, 0), (N, N)]

@[simp] theorem corner_zero : corner N 0 = (0, 0) := rfl
@[simp] theorem corner_one : corner N 1 = (N, 0) := rfl
@[simp] theorem corner_two : corner N 2 = (N, N) := rfl

theorem exists_mem_arc (hN : 0 < N) (hx : x ∈ triangleSites N) (hx' : x ∉ innerSites N) :
    ∃ j, x ∈ arc N j := by
  rw [mem_triangleSites] at hx
  rw [mem_innerSites] at hx'
  by_cases h₀ : x.1 = N ∧ 1 ≤ x.2
  · exact ⟨0, h₀⟩
  · by_cases h₁ : x.1 = x.2 ∧ x.1 < N
    · exact ⟨1, h₁⟩
    · exact ⟨2, mem_arc_two.2 (by omega)⟩

/-- The edge at a gate leads from one arc to the next one. -/
theorem vert_gate_mem_arc (hN : 0 < N) (j : ZMod 3) :
    (gate N j).vert j ∈ arc N (j + 2) ∧ (gate N j).vert (j + 1) ∈ arc N (j + 1) := by
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  have h₃ : (1 + 2 : ZMod 3) = 0 := rfl
  have h₄ : (2 + 2 : ZMod 3) = 1 := rfl
  obtain rfl | rfl | rfl := zmod_three_eq j <;>
    simp [h₁, h₂, h₃, h₄, mem_arc_zero, mem_arc_one, mem_arc_two] <;> omega

theorem hexNorm_gate_sub_corner (N : ℤ) (j : ZMod 3) (hy : IsEnd (gate N j) j y) :
    hexNorm (y - corner N j) ≤ 1 := by
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  rcases hy with rfl | rfl <;> obtain rfl | rfl | rfl := zmod_three_eq j <;>
    simp [h₁, h₂, hexNorm_le_iff]

theorem notMem_innerSites_of_mem_arc (hx : x ∈ arc N j) : x ∉ innerSites N := by
  rw [mem_innerSites]
  obtain rfl | rfl | rfl := zmod_three_eq j <;>
    simp only [mem_arc_zero, mem_arc_one, mem_arc_two] at hx <;> omega

theorem Joined.diagonal {S : Set (ℤ × ℤ)} {a a' : ℤ} (h : ∀ t, a ≤ t → t ≤ a' → (t, t) ∈ S)
    (ha : a ≤ a') : Joined S (a, a) (a', a') := by
  obtain ⟨n, rfl⟩ := Int.le.dest ha
  clear ha
  induction n with
  | zero => simpa using ConnectedIn.refl (h a le_rfl (by omega))
  | succ n ih =>
    exact (ih fun t h₁ h₂ ↦ h t h₁ (by omega)).trans (Joined.of_adj
      (by simp [triangular_adj]; omega)
      (h _ (by omega) (by omega)) (h _ (by omega) le_rfl))

/-- The arcs are connected. -/
theorem joined_arc (hx : x ∈ arc N j) (hx' : x ∈ triangleSites N) (hy : y ∈ arc N j)
    (hy' : y ∈ triangleSites N) : Joined (triangleSites N ∩ arc N j) x y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  rw [mem_triangleSites] at hx' hy'
  obtain rfl | rfl | rfl := zmod_three_eq j
  · rw [mem_arc_zero] at hx hy
    obtain ⟨rfl, hx⟩ := hx
    obtain ⟨rfl, hy⟩ := hy
    have key {s t : ℤ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ a') :
        Joined (triangleSites a' ∩ arc a' 0) (a', s) (a', t) :=
      Joined.column (fun u h h' ↦ ⟨mem_triangleSites.2 (by simp only; omega),
        mem_arc_zero.2 ⟨rfl, by simp only; omega⟩⟩) hst
    rcases le_total b b' with h | h
    exacts [key hx h hy'.2.1, (key hy h hx'.2.1).symm]
  · rw [mem_arc_one] at hx hy
    simp only at hx hy hx' hy'
    obtain ⟨rfl, hx⟩ := hx
    obtain ⟨rfl, hy⟩ := hy
    have key {s t : ℤ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < N) :
        Joined (triangleSites N ∩ arc N 1) (s, s) (t, t) :=
      Joined.diagonal (fun u h h' ↦ ⟨mem_triangleSites.2 (by simp only; omega),
        mem_arc_one.2 ⟨rfl, by simp only; omega⟩⟩) hst
    rcases le_total a a' with h | h
    exacts [key hx'.1 h hy, (key hy'.1 h hx).symm]
  · rw [mem_arc_two] at hx hy
    simp only at hx hy hx' hy'
    obtain ⟨rfl, hx⟩ := hx
    obtain ⟨rfl, hy⟩ := hy
    have key {s t : ℤ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ N) :
        Joined (triangleSites N ∩ arc N 2) (s, 0) (t, 0) :=
      Joined.row (fun u h h' ↦ ⟨mem_triangleSites.2 (by simp only; omega),
        mem_arc_two.2 ⟨rfl, by simp only; omega⟩⟩) hst
    rcases le_total a a' with h | h
    exacts [key hx h hy'.2.2, (key hy h hx'.2.2).symm]

/-- Two arcs come near to each other only at a corner. -/
theorem hexNorm_sub_corner_le (hz : z ∈ arc N i) (hzS : z ∈ triangleSites N) (hw : y ∈ arc N j)
    (hwS : y ∈ triangleSites N) (hij : i ≠ j) (hzR : hexNorm (z - x₀) ≤ R)
    (hwR : hexNorm (y - x₀) ≤ R) :
    hexNorm (x₀ - corner N (i + 1)) ≤ 3 * R ∨ hexNorm (x₀ - corner N (i + 2)) ≤ 3 * R := by
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  have h₃ : (1 + 2 : ZMod 3) = 0 := rfl
  have h₄ : (2 + 2 : ZMod 3) = 1 := rfl
  rw [mem_triangleSites] at hzS hwS
  simp only [hexNorm_le_iff, Prod.fst_sub, Prod.snd_sub] at hzR hwR ⊢
  obtain rfl | rfl | rfl := zmod_three_eq i <;> obtain rfl | rfl | rfl := zmod_three_eq j <;>
    simp only [mem_arc_zero, mem_arc_one, mem_arc_two] at hz hw <;>
    simp only [zero_add, h₁, h₂, h₃, h₄, corner_zero, corner_one, corner_two] <;>
    first | exact absurd rfl hij | (left; omega) | (right; omega)

/-! ## Paths from the strand to the gates -/

theorem arcInterface_of_outer (hN : 0 < N) (i : ZMod 3) (ω : Set (ℤ × ℤ)) (hf : f ∉ triangleFaces N)
    (hk : f.nbr k ∈ triangleFaces N) : arcInterface N i ω k f = arcSource N i f := by
  rw [← (arcInterface_mem hN i ω).2.2, arcInterface, (isDisc_triangle N).source_outer hf hk,
    interface_of_nbr_mem hk]

theorem arcSource_gate (N : ℤ) (i : ZMod 3) : arcSource N i (gate N i) = 0 ∧
    arcSource N i (gate N (i + 1)) = 1 ∧ arcSource N i (gate N (i + 2)) = 1 := by
  simp only [arcSource, Pi.add_apply, Pi.single_apply, (gate_injective N).eq_iff]
  revert i; decide

/-- The strand which joins two gates contains no other face outside the triangle. -/
theorem notMem_strand_of_outer (hN : 0 < N) (hf : f ∉ triangleFaces N) (hs : arcSource N i f = 0) :
    f ∉ strand (arcInterface N i ω) (gate N (i + 1)) := by
  refine notMem_strand (fun k ↦ ?_) fun h ↦ ?_
  · by_contra hk
    refine hk ?_
    rw [arcInterface_of_outer hN i ω hf
      (((arcInterface_mem hN i ω).2.1 k f hk).resolve_left hf), hs]
  · rw [← h, (arcSource_gate N i).2.1] at hs
    exact absurd hs (by decide)

/-- An edge of the strand is the origin of a path of each colour to a gate. -/
theorem exists_joined_of_mem_strand (hN : 0 < N) (hf : f ∈ triangleFaces N)
    (h : f ∈ strand (arcInterface N i ω) (gate N (i + 1))) (ε : ZMod 2) :
    ∃ k y, IsEnd (gate N (i + 1)) (i + 1) y ∧
      Joined {z ∈ triangleSites N | colouring N (arcColour N i) ω z = ε} (f.vert k) y := by
  obtain ⟨k, hk⟩ : ∃ k, arcInterface N i ω k f ≠ 0 := by
    by_contra! h'
    have := mem_strand_comm.1 h
    rw [strand_eq_singleton h'] at this
    exact gate_notMem N (i + 1) (Set.mem_singleton_iff.1 this ▸ hf)
  have hk := zmod_two_ne_zero.1 hk
  have hg : arcInterface N i ω (i + 1) (gate N (i + 1)) = 1 := by
    rw [arcInterface_of_outer hN i ω (gate_notMem N _) (nbr_gate_mem hN _),
      (arcSource_gate N i).2.1]
  obtain ⟨x, hx, hcx⟩ := exists_isEnd (interface_eq_one hk).2 ε
  obtain ⟨y, hy, hcy⟩ := exists_isEnd (interface_eq_one hg).2 ε
  have := ((isDisc_triangle N).joined_side h hg hk hy hx hcy hcx).symm
  rcases hx with rfl | rfl
  exacts [⟨_, y, hy, this⟩, ⟨_, y, hy, this⟩]

/-- A path which leaves a hexagon contains an arm. -/
theorem mem_arm_of_joined {V : Set (ℤ × ℤ)} (h : Joined V y z)
    (hV : ∀ v ∈ V, hexNorm (v - x₀) ≤ R → v ∈ ω) (hy : hexNorm (y - x₀) ≤ r) (hrR : r ≤ R)
    (hz : R ≤ hexNorm (z - x₀)) : translation x₀ ⁻¹' ω ∈ arm r R := by
  have h' : Joined {v | translation x₀ v ∈ V} (y - x₀) (z - x₀) :=
    Joined.map (T := {v | translation x₀ v ∈ V}) (translation x₀).symm h fun v hv ↦ by
      change translation x₀ ((translation x₀).symm v) ∈ V
      rwa [RelIso.apply_symm_apply]
  obtain ⟨a, b, ha, hb, hab⟩ := h'.exists_slab (fun _ _ ↦ hexNorm_le_of_adj) hy hrR hz
  refine ⟨a, b, ha, hb, hab.mono subset_rfl fun v hv ↦ ⟨hv.2, hV _ hv.1 ?_⟩⟩
  have : translation x₀ v - x₀ = v := by ext <;> simp
  rw [this]
  exact hv.2.2

/-- The strand which joins the gates `i + 1` and `i + 2` comes near to a given site, which is not
near to these gates, only if there is an arm. -/
theorem measureReal_strand_le (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) (hr : 0 < r) (hrR : r ≤ R)
    (h₁ : 3 * R < hexNorm (x₀ - corner N (i + 1))) (h₂ : 3 * R < hexNorm (x₀ - corner N (i + 2))) :
    setBer(Set.univ, p).real {ω | ∃ w ∈ triangleFaces N, (∀ k, hexNorm (w.vert k - x₀) ≤ r) ∧
      w ∈ strand (arcInterface N i ω) (gate N (i + 1))} ≤ setBer(Set.univ, p).real (arm r R) := by
  -- All boundary sites near `x₀` have the same colour.
  obtain ⟨ε, hε⟩ : ∃ ε, ∀ z ∈ triangleSites N, z ∉ innerSites N → hexNorm (z - x₀) ≤ R →
      arcColour N i z = ε := by
    by_cases h : ∃ z ∈ triangleSites N, z ∈ arc N i ∧ hexNorm (z - x₀) ≤ R
    · obtain ⟨y, hyS, hy, hyR⟩ := h
      refine ⟨1, fun z hz hz' hzR ↦ ?_⟩
      obtain ⟨j, hj⟩ := exists_mem_arc hN hz hz'
      obtain rfl : i = j := by
        by_contra hij
        rcases hexNorm_sub_corner_le hy hyS hj hz hij hyR hzR with h | h <;> omega
      simp [arcColour, hj]
    · exact ⟨0, fun z hz hz' hzR ↦ by simpa [arcColour] using fun h' ↦ h ⟨z, hz, h', hzR⟩⟩
  -- The gate is not near to `x₀`.
  have hfar {y : ℤ × ℤ} (hy : IsEnd (gate N (i + 1)) (i + 1) y) : R ≤ hexNorm (y - x₀) := by
    have h₃ := hexNorm_le_iff.1 (hexNorm_gate_sub_corner N _ hy)
    by_contra! h₄
    have h₄ := hexNorm_le_iff.1 h₄.le
    refine absurd h₁ (not_lt.2 (hexNorm_le_iff.2 ?_))
    simp only [Prod.fst_sub, Prod.snd_sub] at h₃ h₄ ⊢
    omega
  -- The path of the other colour is an arm.
  have key (ω : Set (ℤ × ℤ)) (h : ∃ w ∈ triangleFaces N, (∀ k, hexNorm (w.vert k - x₀) ≤ r) ∧
      w ∈ strand (arcInterface N i ω) (gate N (i + 1))) :
      ∃ k y, ∃ w : Face, hexNorm (w.vert k - x₀) ≤ r ∧ R ≤ hexNorm (y - x₀) ∧
        Joined {z ∈ triangleSites N | colouring N (arcColour N i) ω z = ε + 1} (w.vert k) y := by
    obtain ⟨w, hw, hwr, hwK⟩ := h
    obtain ⟨k, y, hy, h⟩ := exists_joined_of_mem_strand hN hw hwK (ε + 1)
    exact ⟨k, y, w, hwr k, hfar hy, h⟩
  have hinner {ω : Set (ℤ × ℤ)} {z : ℤ × ℤ} (hz : z ∈ triangleSites N)
      (hzc : colouring N (arcColour N i) ω z = ε + 1) (hzR : hexNorm (z - x₀) ≤ R) :
      z ∈ innerSites N := by
    by_contra h
    rw [colouring_of_notMem h, hε z hz h hzR] at hzc
    exact absurd hzc (by clear * - ; revert ε; decide)
  have hA := measurableSet_preimage (translation x₀) (measurableSet_arm r R)
  rw [← measureReal_preimage (translation x₀) (measurableSet_arm r R)]
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := by clear * - ; revert ε; decide
  · refine measureReal_mono fun ω hω ↦ ?_
    obtain ⟨k, y, w, hw, hy, h⟩ := key ω hω
    exact mem_arm_of_joined h (fun v hv hvR ↦
      (colouring_eq_one (hinner hv.1 hv.2 hvR)).1 (by simpa using hv.2)) hw hrR hy
  · rw [← measureReal_compl_mem hp hA]
    refine measureReal_mono fun ω hω ↦ ?_
    obtain ⟨k, y, w, hw, hy, h⟩ := key ω hω
    exact mem_arm_of_joined h (fun v hv hvR ↦
      (colouring_eq_zero (hinner hv.1 hv.2 hvR)).1 (hv.2.trans (by decide))) hw hrR hy

/-! ## Equicontinuity -/

/-- If the strand does not meet the coordinate box between two faces, then both of them are
separated from the arc, or none. -/
theorem Separated.of_box {η : ZMod 3 → Face → ZMod 2} (hf : f ∈ triangleFaces N)
    (hg : g ∈ triangleFaces N) (h : Separated N i f η) (h' : ¬ Separated N i g η) :
    ∃ w ∈ triangleFaces N, ((min f.a g.a ≤ w.a ∧ w.a ≤ max f.a g.a) ∧
      min f.b g.b ≤ w.b ∧ w.b ≤ max f.b g.b) ∧ w ∈ strand η (gate N (i + 1)) := by
  by_contra! hbox
  exact h' (h.trans ((dualJoined_box hf hg).mono subset_rfl fun w hw ↦ hbox w hw.1 hw.2))

/-- The vertices of a face are near to its base point. -/
theorem hexNorm_vert_sub_le (h₁ : -r ≤ w.a - x₀.1 ∧ w.a - x₀.1 ≤ r)
    (h₂ : -r ≤ w.b - x₀.2 ∧ w.b - x₀.2 ≤ r) (hr : 0 < r) (k : ZMod 3) :
    hexNorm (w.vert k - x₀) ≤ 3 * r := by
  rw [hexNorm_le_iff]
  obtain ⟨a, b, _ | _⟩ := w <;> obtain rfl | rfl | rfl := zmod_three_eq k <;>
    simp only [vert_up_zero, vert_up_one, vert_up_two, vert_down_zero, vert_down_one,
      vert_down_two, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ ⊢ <;> omega

theorem measurableSet_separated (N : ℤ) (i : ZMod 3) (v : Face) :
    MeasurableSet {ω | Separated N i v (arcInterface N i ω)} :=
  measurableSet_arcInterface N i _

/-- Away from two corners the separation probability has small oscillation. -/
theorem abs_separation_sub_le_of_far (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) (hr : 0 < r)
    (hrR : 3 * r ≤ R) (hf : f ∈ triangleFaces N) (hg : g ∈ triangleFaces N)
    (ha : |f.a - g.a| ≤ r) (hb : |f.b - g.b| ≤ r)
    (h₁ : 3 * R < hexNorm ((f.a, f.b) - corner N (i + 1)))
    (h₂ : 3 * R < hexNorm ((f.a, f.b) - corner N (i + 2))) :
    |separation p N i f - separation p N i g| ≤ setBer(Set.univ, p).real (arm (3 * r) R) := by
  refine le_trans ?_ (measureReal_strand_le hp hN (by omega) hrR h₁ h₂)
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (measurableSet_separated N i f).nullMeasurableSet
    (measurableSet_separated N i g).nullMeasurableSet).trans (measureReal_mono fun ω hω ↦ ?_)
  rw [abs_le] at ha hb
  have key {w : Face} (hw : (min f.a g.a ≤ w.a ∧ w.a ≤ max f.a g.a) ∧
      min f.b g.b ≤ w.b ∧ w.b ≤ max f.b g.b) (k : ZMod 3) :
      hexNorm (w.vert k - (f.a, f.b)) ≤ 3 * r :=
    hexNorm_vert_sub_le (by simp only; omega) (by simp only; omega) hr k
  rcases hω with ⟨hω, hω'⟩ | ⟨hω, hω'⟩
  · obtain ⟨w, hw, hw', h⟩ := Separated.of_box hf hg hω hω'
    exact ⟨w, hw, key hw', h⟩
  · obtain ⟨w, hw, hw', h⟩ := Separated.of_box hg hf hω hω'
    exact ⟨w, hw, key (by omega), h⟩

/-- Near the corner `j` the function `h j` is close to `1`. -/
theorem one_sub_separation_le (hp : (p : ℝ) = 1 / 2) (hr : 0 < r) (hrR : 3 * r ≤ R)
    (hRN : 3 * R < N) (hf : f ∈ triangleFaces N) (h : hexNorm ((f.a, f.b) - corner N j) ≤ r) :
    1 - separation p N j f ≤ setBer(Set.univ, p).real (arm (3 * r) R) := by
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  have h₃ : (1 + 2 : ZMod 3) = 0 := rfl
  have h₄ : (2 + 2 : ZMod 3) = 1 := rfl
  have hN : 0 < N := by omega
  have hfar (m : ZMod 3) (hm : m ≠ j) : 3 * R < hexNorm (corner N j - corner N m) := by
    refine hRN.trans_le (not_lt.1 fun h ↦ ?_)
    have := hexNorm_le_iff.1 (Int.le_sub_one_of_lt h)
    obtain rfl | rfl | rfl := zmod_three_eq j <;> obtain rfl | rfl | rfl := zmod_three_eq m <;>
      first | exact absurd rfl hm | simp at this
  refine le_trans ?_ (measureReal_strand_le (i := j) (x₀ := corner N j) hp hN (by omega) hrR
    (hfar _ (by clear * -; revert j; decide)) (hfar _ (by clear * -; revert j; decide)))
  rw [separation, ← probReal_compl_eq_one_sub (measurableSet_separated N j f)]
  refine measureReal_mono fun ω hω ↦ ?_
  have hg := nbr_gate_mem hN j
  have hK := notMem_strand_of_outer (ω := ω) hN (gate_notMem N j) (arcSource_gate N j).1
  have hbox : ∃ w ∈ triangleFaces N, ((min ((gate N j).nbr j).a f.a ≤ w.a ∧
      w.a ≤ max ((gate N j).nbr j).a f.a) ∧ min ((gate N j).nbr j).b f.b ≤ w.b ∧
        w.b ≤ max ((gate N j).nbr j).b f.b) ∧
          w ∈ strand (arcInterface N j ω) (gate N (j + 1)) := by
    by_contra! h'
    exact hω ((DualJoined.of_nbr (.inr hg) hK (h' _ hg (by omega))).trans
      ((dualJoined_box hg hf).mono subset_rfl fun w hw ↦ h' w hw.1 hw.2))
  obtain ⟨w, hw, hw', hwK⟩ := hbox
  refine ⟨w, hw, hexNorm_vert_sub_le ?_ ?_ hr, hwK⟩ <;>
    rw [hexNorm_le_iff] at h <;> clear hfar hK hwK hω hg <;>
    obtain rfl | rfl | rfl := zmod_three_eq j <;> simp at h hw' ⊢ <;> omega

theorem separation_add_le (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) (hv : v ∈ triangleFaces N)
    (hij : i ≠ j) : separation p N i v + separation p N j v ≤ 1 := by
  have h := sum_separation_le_one hp hN hv
  rw [sum_zmod_three _ i] at h
  have h₁ := separation_nonneg p N (i + 1) v
  have h₂ := separation_nonneg p N (i + 2) v
  rcases zmod_three_cases j i with rfl | rfl | rfl
  exacts [absurd rfl hij, by linarith, by linarith]

/-- **Equicontinuity.** The separation probabilities change little between faces at a distance which
is small compared to the size of the triangle. -/
theorem exists_separation_sub_le {ε : ℝ} (hε : 0 < ε) : ∃ M : ℤ, 1 ≤ M ∧ ∀ p : I, (p : ℝ) = 1 / 2 →
    ∀ N r : ℤ, 0 < r → M * r ≤ N → ∀ i, ∀ f ∈ triangleFaces N, ∀ g ∈ triangleFaces N,
      |f.a - g.a| ≤ r → |f.b - g.b| ≤ r → |separation p N i f - separation p N i g| ≤ ε := by
  obtain ⟨Λ, hΛ, harm⟩ := one_arm_triangular hε
  refine ⟨100 * (Λ * Λ), by nlinarith, fun p hp N r hr hMN i f hf g hg ha hb ↦ ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Λ * r := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Λ * s := ⟨_, rfl⟩
  have hrs : r ≤ s := by nlinarith
  have hst : s ≤ t := by nlinarith
  have hNt : 100 * t ≤ N := by rw [ht, hs]; linarith
  -- Near the corner `j ≠ i` both probabilities are small.
  have hnear {j : ZMod 3} (hij : i ≠ j) (h : hexNorm ((f.a, f.b) - corner N j) ≤ 3 * (3 * s)) :
      |separation p N i f - separation p N i g| ≤ ε := by
    have key {w : Face} (hw : w ∈ triangleFaces N)
        (h : hexNorm ((w.a, w.b) - corner N j) ≤ 11 * s) : separation p N i w ≤ ε := by
      have h₁ := one_sub_separation_le (R := 33 * t) hp (by omega) (by omega) (by omega) hw h
      have h₂ := harm p hp (3 * (11 * s)) (33 * t) (by omega) (by rw [ht]; linarith)
      have h₃ := separation_add_le hp (by omega) hw hij
      linarith
    have hg' : hexNorm ((g.a, g.b) - corner N j) ≤ 11 * s := by
      rw [abs_le] at ha hb
      rw [hexNorm_le_iff] at h ⊢
      simp only [Prod.fst_sub, Prod.snd_sub] at h ⊢
      omega
    rw [abs_le]
    have h₁ := key hf (h.trans (by omega))
    have h₂ := key hg hg'
    have h₃ := separation_nonneg p N i f
    have h₄ := separation_nonneg p N i g
    constructor <;> linarith
  by_cases h₁ : hexNorm ((f.a, f.b) - corner N (i + 1)) ≤ 3 * (3 * s)
  · exact hnear (by clear * -; revert i; decide) h₁
  by_cases h₂ : hexNorm ((f.a, f.b) - corner N (i + 2)) ≤ 3 * (3 * s)
  · exact hnear (by clear * -; revert i; decide) h₂
  · exact (abs_separation_sub_le_of_far hp (by omega) hr (by omega) hf hg ha hb (not_le.1 h₁)
      (not_le.1 h₂)).trans (harm p hp _ _ (by omega) (by rw [hs]; linarith))

/-- The numbers `armProbability N c f` tend to zero for `N → ∞`, uniformly over the faces `f` whose
neighbours belong to the triangle. -/
theorem exists_armProbability_le {ε : ℝ} (hε : 0 < ε) : ∃ M : ℤ, 1 ≤ M ∧ ∀ N : ℤ, M ≤ N →
    ∀ c, ∀ f ∈ triangleFaces N, (∀ j, f.nbr j ∈ triangleFaces N) → armProbability N c f ≤ ε := by
  obtain ⟨Λ, hΛ, harm⟩ := one_arm_triangular hε
  refine ⟨100 * Λ, by omega, fun N hMN c f hf hf' ↦ ?_⟩
  have hN : 0 < N := by omega
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  -- The face is near to at most one corner.
  obtain ⟨i, hi₁, hi₂⟩ : ∃ i, 3 * (3 * Λ) < hexNorm ((f.a, f.b) - corner N (i + 1)) ∧
      3 * (3 * Λ) < hexNorm ((f.a, f.b) - corner N (i + 2)) := by
    have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
    have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
    have h₃ : (1 + 2 : ZMod 3) = 0 := rfl
    have h₄ : (2 + 2 : ZMod 3) = 1 := rfl
    by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp only [← not_le, hexNorm_le_iff] at h₀ h₁ h₂
    simp [*] at h₀ h₁ h₂
    omega
  have h := measureReal_separated_sdiff (p := p) rfl hN hf hf' i (i + c)
  rw [add_sub_cancel_left] at h
  rw [← h]
  refine le_trans (measureReal_mono fun ω hω ↦ ?_) ((measureReal_strand_le (r := 3) (R := 3 * Λ) rfl
    hN (by norm_num) (by omega) hi₁ hi₂).trans (harm p rfl _ _ (by norm_num) (by linarith)))
  exact ⟨f, hf, fun k ↦ hexNorm_vert_sub_le (r := 1) (by simp) (by simp) one_pos k,
    ((separated_nbr_iff hf).1 hω).2⟩

/-! ## Boundary values -/

/-- A face with a vertex on the arc `i` is not separated from this arc. -/
theorem not_separated_of_mem_arc (hN : 0 < N) (hv : v ∈ triangleFaces N) (hk : v.vert k ∈ arc N i) :
    ¬ Separated N i v (arcInterface N i ω) := by
  classical
  intro h
  have hD := isDisc_triangle N
  set K := strand (arcInterface N i ω) (gate N (i + 1)) with hKdef
  have hη := arcInterface_mem hN i ω
  obtain ⟨c', hc', hconst⟩ := hD.exists_colouring (colouring N (arcColour N i) ω) (gate N (i + 1))
  -- The auxiliary colouring is constant on faces which do not belong to the strand.
  have hedge {f : Face} (hf : f ∉ K) {k : ZMod 3} (hk : f ∈ triangleFaces N ∨
      f.nbr k ∈ triangleFaces N) : c' (f.vert k) = c' (f.vert (k + 1)) := by
    have h₀ : strandContour (arcInterface N i ω) (gate N (i + 1)) k f = 0 := by
      rw [strandContour]
      exact ite_eq_right hf
    have h₁ : disagree c' k f = 0 := by
      rcases hk with hk | hk
      · rw [← hc' f hk k]; exact h₀
      · rw [← disagree_nbr, ← hc' _ hk k]
        exact (hη.1.strandContour _ _ _).trans h₀
    exact CharTwo.add_eq_zero.1 h₁
  -- It is constant on each arc.
  have harc {j : ZMod 3} {x y : ℤ × ℤ} (hx : x ∈ arc N j) (hx' : x ∈ triangleSites N)
      (hy : y ∈ arc N j) (hy' : y ∈ triangleSites N) : c' x = c' y := by
    refine hconst (if j = i then 1 else 0) x y ((joined_arc hx hx' hy hy').mono subset_rfl ?_)
    rintro z ⟨hz, hz'⟩
    exact ⟨hz, by rw [colouring_of_notMem (notMem_innerSites_of_mem_arc hz'), arcColour_of_mem hz']⟩
  -- Follow the path from the gate `i`.
  obtain ⟨hgK, h'⟩ := connectedIn_iff.1 h
  have hpath : v ∉ K ∧ ∀ k, (v ∈ triangleFaces N ∨ v.nbr k ∈ triangleFaces N) →
      c' (v.vert k) = c' ((gate N i).vert i) ∧ c' (v.vert (k + 1)) = c' ((gate N i).vert i) := by
    clear h hk hv
    induction h' with
    | refl =>
      refine ⟨hgK, fun k hk ↦ ?_⟩
      have hk := hk.resolve_left (gate_notMem N i)
      obtain rfl := hD.outer _ (gate_notMem N i) k i hk (nbr_gate_mem hN i)
      exact ⟨rfl, (hedge hgK (.inr hk)).symm⟩
    | @tail f g _ hfg ih =>
      obtain ⟨⟨k, rfl, hfg'⟩, -⟩ := openGraph_adj.1 hfg.1
      have hgK' := hfg.2
      obtain ⟨-, ih⟩ := ih
      obtain ⟨h₁, h₂⟩ := ih k hfg'
      refine ⟨hgK', fun l hl ↦ ?_⟩
      by_cases hg : f.nbr k ∈ triangleFaces N
      · have h₃ : c' ((f.nbr k).vert k) = c' ((gate N i).vert i) := by rw [vert_nbr, h₂]
        have h₄ : c' ((f.nbr k).vert (k + 1)) = c' ((gate N i).vert i) := by
          rw [vert_nbr_add_one, h₁]
        have h₅ : c' ((f.nbr k).vert (k + 2)) = c' ((gate N i).vert i) := by
          have := hedge hgK' (k := k + 1) (.inl hg)
          rw [add_assoc] at this
          exact this.symm.trans h₄
        have hall (m : ZMod 3) : c' ((f.nbr k).vert m) = c' ((gate N i).vert i) := by
          rcases zmod_three_cases m k with rfl | rfl | rfl
          exacts [h₃, h₄, h₅]
        exact ⟨hall _, hall _⟩
      · have hf := hfg'.resolve_right hg
        obtain rfl := hD.outer _ hg l k (hl.resolve_left hg) (by rwa [nbr_nbr])
        rw [vert_nbr, vert_nbr_add_one]
        exact ⟨h₂, h₁⟩
  have hvc := (hpath.2 k (.inl hv)).1
  -- The strand starts between the arcs `i` and `i + 2`.
  have hS {j : ZMod 3} {x : ℤ × ℤ} (hx : IsEnd (gate N j) j x) : x ∈ triangleSites N :=
    hD.isEnd_mem (.inr (nbr_gate_mem hN j)) hx
  obtain ⟨h₁, h₂⟩ := vert_gate_mem_arc hN (i + 1)
  rw [add_assoc, show (1 + 2 : ZMod 3) = 0 from rfl, add_zero] at h₁
  rw [add_assoc, show (1 + 1 : ZMod 3) = 2 from rfl] at h₂
  have h₃ := harc hk (hD.vert_mem v hv k) h₁ (hS (.inl rfl))
  have h₄ := harc (vert_gate_mem_arc hN i).1 (hS (.inl rfl)) h₂ 
    (hS (j := i + 1) (.inr (by rw [add_assoc, show (1 + 1 : ZMod 3) = 2 from rfl])))
  have h₅ : disagree c' (i + 1) (gate N (i + 1)) = 1 := by
    have := (hη.1.strandContour (gate N (i + 1))) (i + 1) (gate N (i + 1))
    rw [← disagree_nbr, ← hc' _ (nbr_gate_mem hN _)]
    refine this.trans ?_
    rw [strandContour, ite_eq_left (SimpleGraph.Reachable.refl _),
      arcInterface_of_outer hN i ω (gate_notMem N _) (nbr_gate_mem hN _), (arcSource_gate N i).2.1]
  rw [disagree, ← h₃, hvc, add_assoc, show (1 + 1 : ZMod 3) = 2 from rfl, ← h₄,
    CharTwo.add_self_eq_zero] at h₅
  exact absurd h₅ (by decide)

theorem separation_eq_zero (hN : 0 < N) (hv : v ∈ triangleFaces N) (hk : v.vert k ∈ arc N i) :
    separation p N i v = 0 := by
  simp [separation, not_separated_of_mem_arc hN hv hk]

end TruthMines.Core.Probability.StatMech.TriangularLattice
