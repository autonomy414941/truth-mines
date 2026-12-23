module

public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.Bridges

/-!
# The decomposition of self-avoiding walks into bridges

Following Hammersley and Welsh, a self-avoiding walk on the honeycomb lattice is cut into two walks
in half-planes, and a walk in a half-plane is cut into bridges of decreasing widths. Together with
the bound for bridges at the critical fugacity, this shows that the generating function of the
self-avoiding walks is finite below the critical fugacity (`walkSum_isSelfAvoiding_ne_top`).

The decomposition is not unique here. Up to two edges between the pieces are left free, which only
changes the constants.

References: J. M. Hammersley and D. J. A. Welsh, *Further results on the rate of convergence to the
connective constant of the hypercubical lattice*, Quart. J. Math. Oxford 13 (1962) 108–110;
H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals √(2+√2)*,
Ann. of Math. 175 (2012) 1653–1665, Section 3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open Real HoneycombVertex Finset ENNReal

/-! ### Levels -/

/-- The level of a vertex. It is constant along the edges with label `0`. -/
def level (v : HoneycombVertex) : ℤ := -(v.y + v.z)

theorem level_step_zero (v : HoneycombVertex) : level (step 0 v) = level v := rfl

theorem level_step_of_sum_eq_zero {v : HoneycombVertex} (hv : v.x + v.y + v.z = 0) {i : Fin 3}
    (hi : i ≠ 0) : level (step i v) = level v - 1 := by
  fin_cases i <;> simp [level, step, hv] at hi ⊢ <;> ring

theorem level_step_of_sum_eq_one {v : HoneycombVertex} (hv : v.x + v.y + v.z = 1) {i : Fin 3}
    (hi : i ≠ 0) : level (step i v) = level v + 1 := by
  fin_cases i <;> simp [level, step, hv] at hi ⊢ <;> ring

theorem level_frame_of_sum_eq_one {v : HoneycombVertex} (hv : v.x + v.y + v.z = 1)
    (w : HoneycombVertex) : level (frame v w) = level v + level w := by
  simp only [level, frame, hv]; ring

theorem level_frame_of_sum_eq_zero {v : HoneycombVertex} (hv : v.x + v.y + v.z = 0)
    (w : HoneycombVertex) : level (frame v w) = level v - level w := by
  simp only [level, frame, hv]; ring

theorem frame_mem_trail {v : HoneycombVertex} {l : List (Fin 3)} {w : HoneycombVertex}
    (hw : w ∈ trail walkOrigin l) : frame v w ∈ trail v l := by
  have := List.mem_map_of_mem (f := frame v) hw
  rwa [← trail_eq_map] at this

/-- A walk in the half-plane of the vertices with level at least `0`. -/
def IsHalfPlaneWalk (l : List (Fin 3)) : Prop :=
  IsSelfAvoiding l ∧ ∀ v ∈ trail walkOrigin l, 0 ≤ level v

/-- A walk between the levels `0` and `T`. -/
def IsLevelWalk (T : ℕ) (l : List (Fin 3)) : Prop :=
  IsSelfAvoiding l ∧ ∀ v ∈ trail walkOrigin l, 0 ≤ level v ∧ level v ≤ T

theorem isLevelWalk_nil (T : ℕ) : IsLevelWalk T [] :=
  ⟨isSelfAvoiding_nil, by simp [trail, level, walkOrigin]⟩

/-! ### The first and the last vertex with a property -/

theorem exists_last_vertex {P : HoneycombVertex → Prop} {s : HoneycombVertex} {l : List (Fin 3)}
    (h : ∃ v ∈ trail s l, P v) : ∃ a b, l = a ++ b ∧ P (walkEnd s b) ∧
      ∀ a₁ a₂, a = a₁ ++ a₂ → a₂ ≠ [] → ¬ P (walkEnd s (a₂ ++ b)) := by
  induction l with
  | nil =>
    obtain ⟨v, hv, hP⟩ := h
    obtain rfl : v = s := by simpa [trail] using hv
    exact ⟨[], [], rfl, hP, fun a₁ a₂ h h' ↦ absurd (List.append_eq_nil_iff.1 h.symm).2 h'⟩
  | cons i l ih =>
    by_cases hi : P (walkEnd s (i :: l))
    · exact ⟨[], i :: l, rfl, hi, fun a₁ a₂ h h' ↦ absurd (List.append_eq_nil_iff.1 h.symm).2 h'⟩
    · obtain ⟨v, hv, hP⟩ := h
      rcases List.mem_cons.1 hv with rfl | hv
      · exact absurd hP hi
      · obtain ⟨a, b, rfl, hb, hab⟩ := ih ⟨v, hv, hP⟩
        refine ⟨i :: a, b, rfl, hb, fun a₁ a₂ h h' ↦ ?_⟩
        cases a₁ with
        | nil => rw [List.nil_append] at h; rwa [← h]
        | cons j a₁ => exact hab a₁ a₂ (List.cons.inj h).2 h'

theorem exists_first_vertex {P : HoneycombVertex → Prop} {s : HoneycombVertex} {l : List (Fin 3)}
    (h : ∃ v ∈ trail s l, P v) : ∃ a b, l = a ++ b ∧ P (walkEnd s b) ∧
      ∀ b₁ b₂, b = b₁ ++ b₂ → b₁ ≠ [] → ¬ P (walkEnd s b₂) := by
  induction l with
  | nil =>
    obtain ⟨v, hv, hP⟩ := h
    obtain rfl : v = s := by simpa [trail] using hv
    exact ⟨[], [], rfl, hP, fun a₁ a₂ h h' ↦ absurd (List.append_eq_nil_iff.1 h.symm).1 h'⟩
  | cons i l ih =>
    by_cases hl : ∃ v ∈ trail s l, P v
    · obtain ⟨a, b, rfl, hb, hab⟩ := ih hl
      exact ⟨i :: a, b, rfl, hb, hab⟩
    · obtain ⟨v, hv, hP⟩ := h
      rcases List.mem_cons.1 hv with rfl | hv
      · refine ⟨[], i :: l, rfl, hP, fun b₁ b₂ h h' hP' ↦ hl ?_⟩
        cases b₁ with
        | nil => exact absurd rfl h'
        | cons j b₁ => exact ⟨_, mem_trail_iff.2 ⟨b₁, b₂, (List.cons.inj h).2, rfl⟩, hP'⟩
      · exact absurd ⟨v, hv, hP⟩ hl

/-! ### Walks between two levels -/

/-- A walk between two levels which ends on the right side of the last column is a bridge. -/
theorem IsLevelWalk.isBridge {T : ℕ} {b : List (Fin 3)} (h : IsLevelWalk (T + 1) b)
    (h₁ : level (walkEnd walkOrigin b) = T + 1)
    (h₂ : (walkEnd walkOrigin b).x + (walkEnd walkOrigin b).y + (walkEnd walkOrigin b).z = 0) :
    IsBridge (T + 1) b := by
  refine ⟨⟨h.1, fun v hv ↦ ?_⟩, by simp only [level] at h₁; push_cast; omega, h₂⟩
  have h₃ := h.2 v hv
  push_cast at h₃
  have key (hP : (v.x + v.y + v.z = 0 ∧ level v = 0) ∨ (v.x + v.y + v.z = 1 ∧ level v = T + 1)) :
      False := by
    obtain ⟨i, j, hij, hi, hj⟩ := exists_two_steps h.1 hv
      (by rintro rfl; simp [walkOrigin, level] at hP; omega) (by rintro rfl; omega)
    have hstep (k : Fin 3) (hk : k ≠ 0) (hmem : step k v ∈ trail walkOrigin b) : False := by
      have h₄ := h.2 _ hmem
      push_cast at h₄
      rcases hP with ⟨hv₁, hv₂⟩ | ⟨hv₁, hv₂⟩
      · rw [level_step_of_sum_eq_zero hv₁ hk] at h₄; omega
      · rw [level_step_of_sum_eq_one hv₁ hk] at h₄; omega
    by_cases hi₀ : i = 0
    · exact hstep j (fun h ↦ hij (hi₀.trans h.symm)) hj
    · exact hstep i hi₀ hi
  simp only [strip, Set.mem_ofPred_eq, level] at h₃ key ⊢
  push_cast
  rcases v.sum_eq with hv' | hv'
  · by_contra hc
    exact key (.inl ⟨hv', by omega⟩)
  · by_contra hc
    exact key (.inr ⟨hv', by omega⟩)

/-- A walk between the levels `0` and `T + 1` which visits the right side of the last column is a
bridge, at most two edges, and a walk between the levels `0` and `T`. -/
theorem IsLevelWalk.decompose {T : ℕ} {l : List (Fin 3)} (h : IsLevelWalk (T + 1) l) :
    IsLevelWalk T l ∨ ∃ a e, l = a ++ e ∧ IsLevelWalk T a ∧
      ∃ c b, e = c ++ b ∧ c.length ≤ 2 ∧ IsBridge (T + 1) b := by
  by_cases hP : ∃ v ∈ trail walkOrigin l, v.x + v.y + v.z = 0 ∧ level v = T + 1
  · right
    obtain ⟨e, b, rfl, ⟨hu₁, hu₂⟩, hlast⟩ := exists_last_vertex hP
    have hbr : IsBridge (T + 1) b := IsLevelWalk.isBridge
      ⟨h.1.of_append.2, fun v hv ↦ h.2 v (trail_subset_append_right _ e b hv)⟩ hu₂ hu₁
    obtain ⟨u, hu⟩ : ∃ u, u = walkEnd walkOrigin b := ⟨_, rfl⟩
    rw [← hu] at hu₁ hu₂
    rcases List.eq_nil_or_concat' e with rfl | ⟨e, i, rfl⟩
    · exact ⟨[], b, rfl, isLevelWalk_nil T, [], b, rfl, by simp, hbr⟩
    rcases List.eq_nil_or_concat' e with rfl | ⟨a, j, rfl⟩
    · exact ⟨[], [i] ++ b, rfl, isLevelWalk_nil T, [i], b, rfl, by simp, hbr⟩
    -- the walk goes from the last column to the previous one
    have hij : j ≠ i := by
      have := h.1.isChain_ne
      simp only [List.append_assoc] at this
      exact (List.isChain_cons_cons.1 this.right_of_append).1
    have hsum := sum_step i u
    rw [hu₁] at hsum
    have hmem : step j (step i u) ∈ trail walkOrigin (a ++ [j] ++ [i] ++ b) :=
      mem_trail_iff.2 ⟨a, [j] ++ [i] ++ b, by simp, by rw [hu]; rfl⟩
    have hmem₁ := h.2 _ hmem
    push_cast at hmem₁
    have hsum' := sum_step j (step i u)
    rw [hsum] at hsum'
    have hi : i ≠ 0 := by
      rintro rfl
      rw [level_step_of_sum_eq_one hsum hij, level_step_zero] at hmem₁
      omega
    have hlev := level_step_of_sum_eq_zero hu₁ hi
    have hj : j = 0 := by
      by_contra hj
      refine hlast a ([j] ++ [i]) (by simp) (by simp) ?_
      rw [show walkEnd walkOrigin ([j] ++ [i] ++ b) = step j (step i u) by rw [hu]; rfl,
        level_step_of_sum_eq_one hsum hj, hlev]
      exact ⟨hsum'.trans (by norm_num), by omega⟩
    subst hj
    refine ⟨a, [0] ++ [i] ++ b, by simp, ⟨?_, fun v hv ↦ ?_⟩, [0] ++ [i], b, by simp, by simp, hbr⟩
    · have := h.1
      simp only [List.append_assoc] at this
      exact this.of_append.1
    · -- the rest of the walk stays below the last column
      obtain ⟨u', hu'⟩ : ∃ u', u' = step 0 (step i u) := ⟨_, rfl⟩
      have hu'₁ : u'.x + u'.y + u'.z = 0 := by rw [hu']; linarith
      have hu'₂ : level u' = T := by rw [hu', level_step_zero, hlev]; omega
      have hu'₃ : u' = walkEnd walkOrigin ([0] ++ [i] ++ b) := by rw [hu', hu]; rfl
      have hv' := frame_mem_trail (v := u') hv
      have hlevel := level_frame_of_sum_eq_zero hu'₁ v
      obtain ⟨v', hv'₀⟩ : ∃ v', v' = frame u' v := ⟨_, rfl⟩
      rw [← hv'₀] at hv' hlevel
      have hin {w : HoneycombVertex} (hw : w ∈ trail u' a) : 0 ≤ level w ∧ level w ≤ T + 1 := by
        have := h.2 w (by
          have := trail_subset_append_left walkOrigin a ([0] ++ [i] ++ b) (hu'₃ ▸ hw)
          simpa using this)
        exact_mod_cast this
      have hv'₁ := hin hv'
      suffices level v' ≠ T + 1 by omega
      intro hT
      obtain ⟨a₁, a₂, rfl, hv'₂⟩ := mem_trail_iff.1 hv'
      have hnot (a₃ a₄ : List (Fin 3)) (ha : a₁ ++ a₂ = a₃ ++ a₄) :
          ¬ ((walkEnd u' a₄).x + (walkEnd u' a₄).y + (walkEnd u' a₄).z = 0 ∧
            level (walkEnd u' a₄) = T + 1) := by
        have := hlast a₃ (a₄ ++ [0] ++ [i]) (by simp [ha]) (by simp)
        rwa [show a₄ ++ [0] ++ [i] ++ b = a₄ ++ ([0] ++ [i] ++ b) by simp, walkEnd_append,
          ← hu'₃] at this
      have hsum₁ : v'.x + v'.y + v'.z = 1 :=
        v'.sum_eq.resolve_left fun h₀ ↦ hnot a₁ a₂ rfl (hv'₂ ▸ ⟨h₀, hT⟩)
      cases a₂ with
      | nil => rw [hv'₂, walkEnd, hu'₁] at hsum₁; omega
      | cons k a₂ =>
        have hw : walkEnd u' a₂ = step k v' := by rw [hv'₂, walkEnd, step_step]
        have hwt : (step k v').x + (step k v').y + (step k v').z = 0 := by
          rw [sum_step, hsum₁]; rfl
        by_cases hk : k = 0
        · refine hnot (a₁ ++ [k]) a₂ (by simp) ?_
          rw [hw]
          exact ⟨hwt, by rw [hk, level_step_zero, hT]⟩
        · have h₅ := hin (w := step k v')
            (hw ▸ mem_trail_iff.2 ⟨a₁ ++ [k], a₂, by simp, rfl⟩)
          rw [level_step_of_sum_eq_one hsum₁ hk] at h₅
          omega
  · left
    refine ⟨h.1, fun v hv ↦ ⟨(h.2 v hv).1, ?_⟩⟩
    by_contra hc
    have h₁ := h.2 v hv
    push_cast at h₁
    have hT : level v = T + 1 := by omega
    have hsum : v.x + v.y + v.z = 1 := v.sum_eq.resolve_left fun h₀ ↦ hP ⟨v, hv, h₀, hT⟩
    obtain ⟨l₁, l₂, rfl, rfl⟩ := mem_trail_iff.1 hv
    cases l₂ with
    | nil => simp [walkEnd, walkOrigin, level] at hT; omega
    | cons i l₂ =>
      have hw : walkEnd walkOrigin l₂ = step i (walkEnd walkOrigin (i :: l₂)) := by
        rw [walkEnd, step_step]
      have hmem : step i (walkEnd walkOrigin (i :: l₂)) ∈ trail walkOrigin (l₁ ++ i :: l₂) :=
        hw ▸ mem_trail_iff.2 ⟨l₁ ++ [i], l₂, by simp, rfl⟩
      have h₂ := h.2 _ hmem
      push_cast at h₂
      by_cases hi : i = 0
      · refine hP ⟨_, hmem, by rw [sum_step, hsum]; rfl, ?_⟩
        rw [hi, level_step_zero, ← hT, hi]
      · rw [level_step_of_sum_eq_one hsum hi] at h₂
        omega

/-- A self-avoiding walk consists of two walks in half-planes and at most two edges. -/
theorem IsSelfAvoiding.decompose {l : List (Fin 3)} (h : IsSelfAvoiding l) :
    ∃ a b, l = a ++ b ∧ IsHalfPlaneWalk a ∧
      ∃ a' c, b.reverse = a' ++ c ∧ IsHalfPlaneWalk a' ∧ c.length ≤ 2 := by
  obtain ⟨v₀, hv₀, hmin⟩ := exists_min_image (trail walkOrigin l).toFinset level
    ⟨_, List.mem_toFinset.2 (walkEnd_mem_trail _ _)⟩
  simp only [List.mem_toFinset] at hv₀ hmin
  obtain ⟨a, b, rfl, hu, hfirst⟩ := exists_first_vertex (P := fun v ↦ level v = level v₀)
    ⟨v₀, hv₀, rfl⟩
  have hnil : IsHalfPlaneWalk [] := ⟨isSelfAvoiding_nil, by simp [trail, level, walkOrigin]⟩
  have hhalf (hsum : (walkEnd walkOrigin b).x + (walkEnd walkOrigin b).y +
      (walkEnd walkOrigin b).z = 1) : IsHalfPlaneWalk a := by
    refine ⟨h.of_append.1, fun v hv ↦ ?_⟩
    have h₁ := hmin _ (trail_subset_append_left _ a b (frame_mem_trail hv))
    rw [level_frame_of_sum_eq_one hsum, hu] at h₁
    omega
  cases b with
  | nil => exact ⟨a, [], rfl, hhalf rfl, [], [], rfl, hnil, by simp⟩
  | cons i b =>
    obtain ⟨w, hw⟩ : ∃ w, w = walkEnd walkOrigin b := ⟨_, rfl⟩
    rw [walkEnd, ← hw] at hu hhalf
    have h₁ := hfirst [i] b rfl (by simp)
    have h₂ := hmin w (mem_trail_iff.2 ⟨a ++ [i], b, by simp, hw⟩)
    rw [← hw] at h₁
    have hi : i ≠ 0 := by rintro rfl; exact h₁ hu
    have hwt : w.x + w.y + w.z = 0 := by
      refine w.sum_eq.resolve_right fun h₀ ↦ ?_
      rw [level_step_of_sum_eq_one h₀ hi] at hu
      omega
    rw [level_step_of_sum_eq_zero hwt hi] at hu
    refine ⟨a, i :: b, rfl, hhalf (by rw [sum_step, hwt]; rfl), ?_⟩
    cases b with
    | nil => rw [hw] at hwt; simp [walkEnd, walkOrigin] at hwt
    | cons j b =>
      obtain ⟨w', hw'⟩ : ∃ w', w' = walkEnd walkOrigin b := ⟨_, rfl⟩
      have hww' : w' = step j w := by rw [hw, walkEnd, step_step, hw']
      have h₃ := hfirst [i, j] b rfl (by simp)
      rw [← hw', hww'] at h₃
      have hj : j = 0 := by
        by_contra hj
        rw [level_step_of_sum_eq_zero hwt hj] at h₃
        omega
      subst hj
      have hw't : w'.x + w'.y + w'.z = 1 := by rw [hww', sum_step, hwt]; rfl
      refine ⟨b.reverse, [0, i], by simp, ⟨?_, fun v hv ↦ ?_⟩, by simp⟩
      · have := h.of_append.2
        exact (this.of_append (l₁ := [i, 0])).2.reverse
      · have h₄ := frame_mem_trail (v := w') hv
        rw [hw', trail_reverse, List.mem_reverse, ← hw'] at h₄
        have h₅ := hmin _ (mem_trail_iff.2 (by
          obtain ⟨b₁, b₂, hb, hb'⟩ := mem_trail_iff.1 h₄
          exact ⟨a ++ [i, 0] ++ b₁, b₂, by simp [hb], hb'⟩))
        have h₆ : level (frame w' v) ≠ level v₀ := by
          obtain ⟨b₁, b₂, hb, hb'⟩ := mem_trail_iff.1 h₄
          rw [hb']
          exact hfirst (i :: 0 :: b₁) b₂ (by simp [hb]) (by simp)
        rw [level_frame_of_sum_eq_one hw't, hww', level_step_zero] at h₅ h₆
        omega

/-! ### Generating functions below the critical fugacity -/

theorem walkSum_length_le_two_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    walkSum (fun c ↦ c.length ≤ 2) x ≠ ⊤ := by
  rw [walkSum_eq_tsum, tsum_eq_sum (s := range 3) fun n hn ↦ ?_]
  · exact ENNReal.sum_ne_top.2 fun n _ ↦
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hx)
  · have : wordCount (fun c ↦ c.length ≤ 2) n = 0 := by
      rw [mem_range] at hn
      exact wordCount_eq_zero fun l hl h ↦ by omega
    rw [this, Nat.cast_zero, zero_mul]

/-- A walk on one level has at most two edges. -/
theorem IsLevelWalk.length_le {l : List (Fin 3)} (h : IsLevelWalk 0 l) : l.length ≤ 2 := by
  have key (l₁ l₂ : List (Fin 3)) (i : Fin 3) (hl : l = l₁ ++ i :: l₂) : i = 0 := by
    by_contra hi
    have h₁ := h.2 _ (mem_trail_iff.2 ⟨l₁, i :: l₂, hl, rfl⟩)
    have h₂ := h.2 _ (mem_trail_iff.2 ⟨l₁ ++ [i], l₂, by simp [hl], rfl⟩)
    rw [walkEnd] at h₁
    rcases (walkEnd walkOrigin l₂).sum_eq with h₃ | h₃
    · rw [level_step_of_sum_eq_zero h₃ hi] at h₁
      push_cast at h₁ h₂
      omega
    · rw [level_step_of_sum_eq_one h₃ hi] at h₁
      push_cast at h₁ h₂
      omega
  match l, h, key with
  | [], _, _ => simp
  | [_], _, _ => simp
  | i :: j :: l, h, key =>
    exact absurd ((key [] (j :: l) i rfl).trans (key [i] l j rfl).symm)
      (List.isChain_cons_cons.1 h.1.isChain_ne).1

theorem walkSum_isLevelWalk_succ_le (T : ℕ) (x : ℝ≥0∞) :
    walkSum (IsLevelWalk (T + 1)) x ≤ walkSum (IsLevelWalk T) x *
      (1 + walkSum (fun c ↦ c.length ≤ 2) x * walkSum (IsBridge (T + 1)) x) := by
  rw [mul_add, mul_one]
  refine (walkSum_mono fun l h ↦ h.decompose).trans (walkSum_or_le.trans (add_le_add_right ?_ _))
  refine (walkSum_le_mul (Q := IsLevelWalk T)
    (R := fun e ↦ ∃ c b, e = c ++ b ∧ c.length ≤ 2 ∧ IsBridge (T + 1) b) fun l h ↦ h).trans ?_
  gcongr
  exact walkSum_le_mul fun l h ↦ h

/-- Bridges of width `T + 1` have at least `T` edges, so below the critical fugacity their
generating functions decay exponentially. -/
theorem walkSum_isBridge_succ_le (q : ℝ≥0∞) (hq : q ≤ 1) (T : ℕ) :
    walkSum (IsBridge (T + 1)) (q * critical) ≤ q ^ T * critical⁻¹ := by
  have h₁ : walkSum (IsBridge (T + 1)) (q * critical) ≤
      q ^ T * walkSum (IsBridge (T + 1)) critical := by
    rw [walkSum, walkSum, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l ↦ ?_
    by_cases h : IsBridge (T + 1) l
    · rw [walkTerm_of_pos h, walkTerm_of_pos h, mul_pow]
      gcongr ?_ * _
      refine pow_le_pow_right_of_le_one' hq ?_
      have h₂ := (abs_le.1 (abs_walkEnd_sub_le walkOrigin l).1).2
      rw [h.2.1] at h₂
      simp only [walkOrigin] at h₂
      push_cast at h₂
      omega
    · rw [walkTerm_of_neg h]
      exact zero_le
  refine h₁.trans ?_
  gcongr
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact mul_walkSum_isBridge_le_one (by omega)

/-- **The generating function of the self-avoiding walks is finite below the critical fugacity.** -/
theorem walkSum_isSelfAvoiding_ne_top {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    walkSum IsSelfAvoiding (ENNReal.ofReal q * critical) ≠ ⊤ := by
  obtain ⟨x, hx⟩ : ∃ x, x = ENNReal.ofReal q * critical := ⟨_, rfl⟩
  have hxt : x ≠ ⊤ := hx ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top critical_ne_top
  obtain ⟨K, hK⟩ : ∃ K, K = walkSum (fun c ↦ c.length ≤ 2) x := ⟨_, rfl⟩
  have hKt : K ≠ ⊤ := hK ▸ walkSum_length_le_two_ne_top hxt
  obtain ⟨D, hD⟩ : ∃ D, D = (K * critical⁻¹).toReal := ⟨_, rfl⟩
  have hD₀ : 0 ≤ D := hD ▸ toReal_nonneg
  have hDK : ENNReal.ofReal D = K * critical⁻¹ := by
    rw [hD, ENNReal.ofReal_toReal (ENNReal.mul_ne_top hKt (ENNReal.inv_ne_top.2 critical_ne_zero))]
  -- walks between two levels
  have h₁ (T : ℕ) : walkSum (IsLevelWalk T) x ≤
      K * ENNReal.ofReal (Real.exp (∑ t ∈ range T, D * q ^ t)) := by
    induction T with
    | zero =>
      simp only [range_zero, sum_empty, Real.exp_zero, ENNReal.ofReal_one, mul_one]
      exact hK ▸ walkSum_mono fun l h ↦ h.length_le
    | succ T ih =>
      have h₂ : 1 + K * walkSum (IsBridge (T + 1)) x ≤ ENNReal.ofReal (Real.exp (D * q ^ T)) := by
        calc 1 + K * walkSum (IsBridge (T + 1)) x
            ≤ 1 + K * (ENNReal.ofReal q ^ T * critical⁻¹) := by
              gcongr
              exact hx ▸ walkSum_isBridge_succ_le _ (ENNReal.ofReal_le_one.2 hq₁.le) T
          _ = ENNReal.ofReal (1 + D * q ^ T) := by
              rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_mul hD₀, hDK, ENNReal.ofReal_pow hq₀]
              ring
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (D * q ^ T)])
      calc walkSum (IsLevelWalk (T + 1)) x
          ≤ walkSum (IsLevelWalk T) x * (1 + K * walkSum (IsBridge (T + 1)) x) :=
            hK ▸ walkSum_isLevelWalk_succ_le T x
        _ ≤ K * ENNReal.ofReal (Real.exp (∑ t ∈ range T, D * q ^ t)) *
              ENNReal.ofReal (Real.exp (D * q ^ T)) := mul_le_mul' ih h₂
        _ = _ := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
              sum_range_succ]
  -- walks in a half-plane
  obtain ⟨H, hH⟩ : ∃ H, H = K * ENNReal.ofReal (Real.exp (D * (1 - q)⁻¹)) := ⟨_, rfl⟩
  have hHt : H ≠ ⊤ := hH ▸ ENNReal.mul_ne_top hKt ENNReal.ofReal_ne_top
  have h₂ : walkSum IsHalfPlaneWalk x ≤ H := by
    refine walkSum_le_of_forall_length (Q := fun n ↦ IsLevelWalk (n + 1)) (fun n l h hl ↦ ?_)
      fun n ↦ (h₁ (n + 1)).trans ?_
    · refine ⟨h.1, fun v hv ↦ ⟨h.2 v hv, ?_⟩⟩
      obtain ⟨l₁, l₂, rfl, rfl⟩ := mem_trail_iff.1 hv
      have h₃ := (abs_le.1 (abs_walkEnd_sub_le walkOrigin l₂).1).2
      have h₄ := (walkEnd walkOrigin l₂).sum_eq
      rw [List.length_append] at hl
      simp only [walkOrigin, level] at h₃ h₄ ⊢
      push_cast
      omega
    · rw [hH]
      gcongr
      rw [← mul_sum, ← tsum_geometric_of_lt_one hq₀ hq₁]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _ fun _ _ ↦ by positivity) hD₀
  -- all walks
  rw [← hx]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hHt (ENNReal.mul_ne_top hHt hKt))
    ((walkSum_le_mul fun l h ↦ h.decompose).trans (mul_le_mul' h₂ ?_))
  rw [walkSum_reverse (P := fun e ↦ ∃ a' c, e = a' ++ c ∧ IsHalfPlaneWalk a' ∧ c.length ≤ 2)]
  exact (walkSum_le_mul fun l h ↦ h).trans (mul_le_mul' h₂ hK.ge)

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
