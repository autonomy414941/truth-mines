module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourStar

/-!
# Nowhere-zero 5-flows for weak oddness at most four

`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hasWeakOddnessLe_four`: a finite
loopless cyclically 6-edge-connected cubic multigraph having an even factor with at most
four odd components, isolated vertices included, has a nowhere-zero integer 5-flow.

A graph with a 2-factor having at most four odd components is covered by an earlier
theorem. Otherwise the proof takes an even factor with the fewest isolated vertices among
the even factors with at most four odd components. If it has at most two odd components,
another earlier theorem applies. Otherwise it has exactly four, and the proof
distinguishes how the isolated vertices among its four odd components are adjacent to
each other and to the odd circuits. Each case yields the mark choices of
`HasMarkChoices`, or an ordinary 2-factor with at most four odd circuits, which is
excluded.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {F : Finset E} {Z : Finset V} {σ : V → V}

/-! ### Listing four marks -/

omit [Fintype V] in
lemma split_of_four (hZ : Z.card = 4) {a b c d : V} (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z)
    (hd : d ∈ Z) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : Split Z a b c d := by
  have hcard : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    all_goals simp [hab, hac, had, hbc, hbd]
  have hsub : ({a, b, c, d} : Finset V) ⊆ Z := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨(Finset.eq_of_subset_of_card_le hsub (by rw [hZ, hcard])).symm, hab, hac, had, hbc, hbd,
    hcd⟩

omit [Fintype V] in
lemma split_of_two (hZ : Z.card = 4) {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) (hxy : x ≠ y) :
    ∃ p q, Split Z x y p q := by
  have h2 : ((Z.erase x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx, hZ]
  obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp h2
  have hp : p ∈ (Z.erase x).erase y := by rw [heq]; simp
  have hq : q ∈ (Z.erase x).erase y := by rw [heq]; simp
  obtain ⟨hpy, hp'⟩ := Finset.mem_erase.mp hp
  obtain ⟨hpx, hpZ⟩ := Finset.mem_erase.mp hp'
  obtain ⟨hqy, hq'⟩ := Finset.mem_erase.mp hq
  obtain ⟨hqx, hqZ⟩ := Finset.mem_erase.mp hq'
  exact ⟨p, q, split_of_four hZ hx hy hpZ hqZ hxy hpx.symm hqx.symm hpy.symm hqy.symm hpq⟩

omit [Fintype V] in
lemma split_of_mem (hZ : Z.card = 4) {z : V} (hz : z ∈ Z) : ∃ a b c, Split Z z a b c := by
  obtain ⟨y, hy, hyz⟩ := Finset.exists_mem_ne (by rw [hZ]; norm_num : 1 < Z.card) z
  obtain ⟨p, q, hs⟩ := split_of_two hZ hz hy hyz.symm
  exact ⟨y, p, q, hs⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma mem_compOf_symm {u v : V} (h : v ∈ compOf G F u) : u ∈ compOf G F v := by
  rw [compOf_eq_of_mem G F h]
  exact mem_compOf_self G F u

/-! ### Pairs with an isolated mark -/

/-- An isolated mark is apart from a moved mark that it is not adjacent to as an isolated
vertex and whose circuit neighbourhood it avoids. -/
private lemma apart_of_isolated (hF : IsEvenFactor G F) {x r r' : V}
    (hx0 : (incidentEdges G x ∩ F).card = 0) (hr' : r' ∈ compOf G F r)
    (hno : ¬ ((incidentEdges G r ∩ F).card = 0 ∧ Adj G x r))
    (hav : (incidentEdges G r ∩ F).card = 2 → Avoids G F x r') : Apart G F x r' := by
  refine ⟨fun _ hr0 hadj => ?_, fun _ hr2 => ?_, fun hx2 _ => (by omega : False).elim⟩
  · have hrr : r = r' := eq_of_mem_compOf_of_isolated hr0 (mem_compOf_symm hr')
    rw [← hrr] at hr0 hadj
    exact hno ⟨hr0, hadj⟩
  · exact hav (card_two_of_mem_compOf hF hr2 (mem_compOf_symm hr'))

/-- **A centre with two isolated neighbours among the marks.** For an even factor as in
`Base` with a successor map and four marks as in `FactorMarks`, if an isolated mark is
adjacent to two other isolated marks, the mark choices exist. If the fourth mark is
isolated and adjacent to the centre, this is the star case. Otherwise the fourth mark is
moved along its circuit, when it lies on one, away from the centre. -/
private theorem Base.multi (hb : Base G F) (hσ : Successor G F σ) (fm : FactorMarks G F Z)
    {c r l₁ l₂ : V} (hs : Split Z c r l₁ l₂) (hc0 : (incidentEdges G c ∩ F).card = 0)
    (h1 : (incidentEdges G l₁ ∩ F).card = 0) (h2 : (incidentEdges G l₂ ∩ F).card = 0)
    (a1 : Adj G c l₁) (a2 : Adj G c l₂) : HasMarkChoices G := by
  have hg := hb.forests
  obtain ⟨hcZ, hrZ, hl₁Z, hl₂Z⟩ := hs.mem
  by_cases hr : (incidentEdges G r ∩ F).card = 0 ∧ Adj G c r
  · refine hb.hasMarkChoices_of_star fm hs ?_ hr.2 a1 a2
    intro v hv
    rw [hs.eq] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hc0
    · exact hr.1
    · exact h1
    · exact h2
  · obtain ⟨r', hr'C, hr'⟩ : ∃ r' ∈ compOf G F r,
        ((incidentEdges G r ∩ F).card = 2 → Avoids G F c r') := by
      rcases hb.even r with h0 | h2'
      · exact ⟨r, mem_compOf_self G F r, fun h => (by omega : False).elim⟩
      · obtain ⟨z, hz, hav⟩ := hσ.exists_avoids hb.even hg hc0 h2'
        exact ⟨z, hz, fun _ => hav⟩
    obtain ⟨fm', hs'⟩ := fm.remark hs (mem_compOf_self G F c) hr'C (mem_compOf_self G F l₁)
      (mem_compOf_self G F l₂)
    obtain ⟨N, S⟩ := hb.exists_setting fm' hs'.card
    refine S.hasMarkChoices_of_cherry hs' (apart_of_isolated hb.even hc0 hr'C hr hr') ?_ a1 a2
    exact ⟨fun _ _ hadj => hg.no_triangle a1 hadj a2.symm, fun _ h => (by omega : False).elim,
      fun h _ => (by omega : False).elim⟩

/-- **Exactly one edge between isolated marks at its two ends.** For an even factor as in
`Base` with a successor map and four marks as in `FactorMarks`, let two isolated marks
`x`, `y` be adjacent and let neither be adjacent to another isolated mark. Then the mark
choices exist. The two other marks are moved along their circuits, when they lie on
circuits, away from both `x` and `y`. -/
private theorem Base.single (hb : Base G F) (hσ : Successor G F σ) (fm : FactorMarks G F Z)
    {x y p q : V} (hs : Split Z x p q y) (hx0 : (incidentEdges G x ∩ F).card = 0)
    (hy0 : (incidentEdges G y ∩ F).card = 0) (hxy : Adj G x y)
    (hxp : ¬ ((incidentEdges G p ∩ F).card = 0 ∧ Adj G x p))
    (hxq : ¬ ((incidentEdges G q ∩ F).card = 0 ∧ Adj G x q))
    (hyp : ¬ ((incidentEdges G p ∩ F).card = 0 ∧ Adj G y p))
    (hyq : ¬ ((incidentEdges G q ∩ F).card = 0 ∧ Adj G y q)) : HasMarkChoices G := by
  have hg := hb.forests
  obtain ⟨hxZ, hpZ, hqZ, hyZ⟩ := hs.mem
  have choose : ∀ r ∈ Z, ∃ r' ∈ compOf G F r,
      ((incidentEdges G r ∩ F).card = 2 → Avoids G F x r' ∧ Avoids G F y r') := by
    intro r hr
    rcases hb.even r with h0 | h2
    · exact ⟨r, mem_compOf_self G F r, fun h => (by omega : False).elim⟩
    · obtain ⟨z, hz, hav⟩ := hσ.exists_avoids_pair hb.even hg hx0 hy0 hxy h2 (fm.odd r hr)
      exact ⟨z, hz, fun _ => hav⟩
  obtain ⟨p', hp'C, hp'⟩ := choose p hpZ
  obtain ⟨q', hq'C, hq'⟩ := choose q hqZ
  obtain ⟨fm', hs'⟩ := fm.remark hs (mem_compOf_self G F x) hp'C hq'C (mem_compOf_self G F y)
  obtain ⟨N, S⟩ := hb.exists_setting fm' hs'.card
  exact S.hasMarkChoices_of_apart hs'
    (apart_of_isolated hb.even hx0 hp'C hxp fun h => (hp' h).1)
    (apart_of_isolated hb.even hy0 hq'C hyq fun h => (hq' h).2).symm
    (apart_of_isolated hb.even hx0 hq'C hxq fun h => (hq' h).1)
    (apart_of_isolated hb.even hy0 hp'C hyp fun h => (hp' h).2).symm

/-- **The mark choices of a minimal even factor.** Let `F` be an even factor as in `Base`
with exactly four marks as in `FactorMarks`, in a graph without a 2-factor having at most
four odd components. Then the mark choices of `HasMarkChoices` exist. -/
theorem Base.hasMarkChoices (hb : Base G F) (hno : ¬ HasOddnessLe G 4)
    (fm : FactorMarks G F Z) (hZ : Z.card = 4) : HasMarkChoices G := by
  have hc := hb.cubic
  have hg := hb.forests
  have hF := hb.even
  obtain ⟨σ, hσ⟩ := exists_successor hc.1 hF
  by_cases hA : ∃ x ∈ Z, ∃ y ∈ Z, (incidentEdges G x ∩ F).card = 0 ∧
      (incidentEdges G y ∩ F).card = 0 ∧ Adj G x y
  · -- two adjacent isolated marks
    obtain ⟨x, hx, y, hy, hx0, hy0, hxy⟩ := hA
    obtain ⟨p, q, hs⟩ := split_of_two hZ hx hy (hxy.ne hg)
    obtain ⟨-, -, hp, hq⟩ := hs.mem
    by_cases h1 : (incidentEdges G p ∩ F).card = 0 ∧ Adj G x p
    · exact hb.multi hσ fm (split_of_four hZ hx hq hy hp hs.ab' hs.aa' hs.ab hs.a'b'.symm
        hs.bb'.symm hs.a'b) hx0 hy0 h1.1 hxy h1.2
    by_cases h2 : (incidentEdges G q ∩ F).card = 0 ∧ Adj G x q
    · exact hb.multi hσ fm (split_of_four hZ hx hp hy hq hs.ab hs.aa' hs.ab' hs.a'b.symm
        hs.bb' hs.a'b') hx0 hy0 h2.1 hxy h2.2
    by_cases h3 : (incidentEdges G p ∩ F).card = 0 ∧ Adj G y p
    · exact hb.multi hσ fm (split_of_four hZ hy hq hx hp hs.a'b' hs.aa'.symm hs.a'b
        hs.ab'.symm hs.bb'.symm hs.ab) hy0 hx0 h3.1 hxy.symm h3.2
    by_cases h4 : (incidentEdges G q ∩ F).card = 0 ∧ Adj G y q
    · exact hb.multi hσ fm (split_of_four hZ hy hp hx hq hs.a'b hs.aa'.symm hs.a'b'
        hs.ab.symm hs.bb' hs.ab') hy0 hx0 h4.1 hxy.symm h4.2
    exact hb.single hσ fm (split_of_four hZ hx hp hq hy hs.ab hs.ab' hs.aa' hs.bb' hs.a'b.symm
      hs.a'b'.symm) hx0 hy0 hxy h1 h2 h3 h4
  · -- no two isolated marks are adjacent
    by_cases hβ : ∃ x ∈ Z, ∃ y ∈ Z, ∃ m ∈ Z, ∃ m' ∈ Z, x ≠ y ∧
        (incidentEdges G x ∩ F).card = 0 ∧ (incidentEdges G y ∩ F).card = 0 ∧
        (incidentEdges G m ∩ F).card = 2 ∧ (incidentEdges G m' ∩ F).card = 2 ∧
        (∃ v ∈ compOf G F m, Adj G x v) ∧ (∃ v ∈ compOf G F m', Adj G y v)
    · -- two isolated marks attach to circuits: all attachments go to one circuit
      obtain ⟨x, hx, y, hy, m, hm, m', hm', hxy, hx0, hy0, hm2, hm'2, ⟨v, hv, hxv⟩,
        ⟨v', hv', hyv'⟩⟩ := hβ
      have two : ∀ {x y m m' v v' : V}, x ∈ Z → y ∈ Z → m ∈ Z → m' ∈ Z → x ≠ y → m ≠ m' →
          (incidentEdges G x ∩ F).card = 0 → (incidentEdges G y ∩ F).card = 0 →
          (incidentEdges G m ∩ F).card = 2 → (incidentEdges G m' ∩ F).card = 2 →
          v ∈ compOf G F m → Adj G x v → v' ∈ compOf G F m' → Adj G y v' → False := by
        intro x y m m' v v' hx hy hm hm' hxy hmm hx0 hy0 hm2 hm'2 hv hxv hv' hyv'
        obtain ⟨d₁, j₁⟩ := hxv
        obtain ⟨d₂, j₂⟩ := hyv'
        exact hno (fm.hasOddnessLe_of_two_joins hc
          (split_of_four hZ hx hm hy hm' (ne_of_card hx0 hm2) hxy (ne_of_card hx0 hm'2)
            (ne_of_card hy0 hm2).symm hmm (ne_of_card hy0 hm'2))
          (mem_compOf_self G F x) hv (mem_compOf_self G F y) hv' j₁ j₂
          (notMem_of_isolated hx0 j₁.mem_incident) (notMem_of_isolated hy0 j₂.mem_incident))
      have hmm : m' = m := by
        by_contra hne
        exact two hx hy hm hm' hxy (Ne.symm hne) hx0 hy0 hm2 hm'2 hv hxv hv' hyv'
      subst hmm
      have hfar : ∀ n ∈ Z, n ≠ m' → ∀ u ∈ Z, (incidentEdges G u ∩ F).card = 0 →
          ∀ w ∈ compOf G F n, ¬ Adj G u w := by
        intro n hn hnm u hu hu0 w hw huw
        rcases hF n with h0 | h2
        · rw [eq_of_mem_compOf_of_isolated h0 hw] at huw
          exact hA ⟨u, hu, n, hn, hu0, h0, huw⟩
        · by_cases hux : u = x
          · rw [hux] at huw
            exact two hy hx hm hn hxy.symm (Ne.symm hnm) hy0 hx0 hm2 h2 hv' hyv' hw huw
          · exact two hx hu hm hn (Ne.symm hux) (Ne.symm hnm) hx0 hu0 hm2 h2 hv hxv hw huw
      obtain ⟨a, b, c, hs⟩ := split_of_mem hZ hm
      obtain ⟨N, S⟩ := hb.exists_setting fm hZ
      exact S.hasMarkChoices_of_single_circuit hs hm2 hfar
    · -- at most one isolated mark attaches to circuits
      have choose : ∀ m ∈ Z, ∃ m' ∈ compOf G F m, ((incidentEdges G m ∩ F).card = 2 →
          ∀ x ∈ Z, (incidentEdges G x ∩ F).card = 0 → Avoids G F x m') := by
        intro m hm
        rcases hF m with h0 | h2
        · exact ⟨m, mem_compOf_self G F m, fun h => (by omega : False).elim⟩
        · by_cases hatt : ∃ x ∈ Z, (incidentEdges G x ∩ F).card = 0 ∧
              ∃ v ∈ compOf G F m, Adj G x v
          · obtain ⟨x₀, hx₀, hx₀0, v₀, hv₀, hadj₀⟩ := hatt
            obtain ⟨z, hzC, hav⟩ := hσ.exists_avoids hF hg hx₀0 h2
            refine ⟨z, hzC, fun _ x hx hx0 => ?_⟩
            by_cases hxx : x = x₀
            · rw [hxx]
              exact hav
            · have hnone : ∀ v ∈ compOf G F m, ¬ Adj G x v := fun v hv hadj =>
                hβ ⟨x, hx, x₀, hx₀, m, hm, m, hm, hxx, hx0, hx₀0, h2, h2, ⟨v, hv, hadj⟩,
                  ⟨v₀, hv₀, hadj₀⟩⟩
              refine ⟨hnone z hzC, fun t ht w hj => hnone w ?_⟩
              rw [← compOf_eq_of_mem G F hzC]
              exact mem_compOf_of_joins ht hj
          · refine ⟨m, mem_compOf_self G F m, fun _ x hx hx0 => ?_⟩
            have hnone : ∀ v ∈ compOf G F m, ¬ Adj G x v := fun v hv hadj =>
              hatt ⟨x, hx, hx0, v, hv, hadj⟩
            exact ⟨hnone m (mem_compOf_self G F m),
              fun t ht w hj => hnone w (mem_compOf_of_joins ht hj)⟩
      have apart : ∀ {u v u' v' : V}, u ∈ Z → v ∈ Z → u' ∈ compOf G F u → v' ∈ compOf G F v →
          ((incidentEdges G u ∩ F).card = 2 →
            ∀ x ∈ Z, (incidentEdges G x ∩ F).card = 0 → Avoids G F x u') →
          ((incidentEdges G v ∩ F).card = 2 →
            ∀ x ∈ Z, (incidentEdges G x ∩ F).card = 0 → Avoids G F x v') → Apart G F u' v' := by
        intro u v u' v' hu hv hu'C hv'C hu' hv'
        refine ⟨fun h0 h0' hadj => ?_, fun h0 h2 => ?_, fun h2 h0 => ?_⟩
        · have huu : u = u' := eq_of_mem_compOf_of_isolated h0 (mem_compOf_symm hu'C)
          have hvv : v = v' := eq_of_mem_compOf_of_isolated h0' (mem_compOf_symm hv'C)
          rw [← huu] at h0 hadj
          rw [← hvv] at h0' hadj
          exact hA ⟨u, hu, v, hv, h0, h0', hadj⟩
        · have huu : u = u' := eq_of_mem_compOf_of_isolated h0 (mem_compOf_symm hu'C)
          rw [← huu] at h0 ⊢
          exact hv' (card_two_of_mem_compOf hF h2 (mem_compOf_symm hv'C)) u hu h0
        · have hvv : v = v' := eq_of_mem_compOf_of_isolated h0 (mem_compOf_symm hv'C)
          rw [← hvv] at h0 ⊢
          exact hu' (card_two_of_mem_compOf hF h2 (mem_compOf_symm hu'C)) v hv h0
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hZ]; norm_num : 0 < Z.card)
      obtain ⟨a, b, c, hs⟩ := split_of_mem hZ hz
      obtain ⟨-, haZ, hbZ, hcZ⟩ := hs.mem
      obtain ⟨z', hz'C, hz'⟩ := choose z hz
      obtain ⟨a', ha'C, ha'⟩ := choose a haZ
      obtain ⟨b', hb'C, hb'⟩ := choose b hbZ
      obtain ⟨c', hc'C, hc'⟩ := choose c hcZ
      obtain ⟨fm', hs'⟩ := fm.remark hs hz'C ha'C hb'C hc'C
      obtain ⟨N, S⟩ := hb.exists_setting fm' hs'.card
      exact S.hasMarkChoices_of_apart hs' (apart hz haZ hz'C ha'C hz' ha')
        (apart hbZ hcZ hb'C hc'C hb' hc') (apart hz hbZ hz'C hb'C hz' hb')
        (apart haZ hcZ ha'C hc'C ha' hc')

/-- **Weak oddness at most four.** A finite loopless cyclically 6-edge-connected cubic
multigraph with an even factor having at most four odd components, where isolated vertices
count as odd components, has a nowhere-zero integer 5-flow. -/
theorem hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hasWeakOddnessLe_four
    (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (hw : HasWeakOddnessLe G 4) : HasNowhereZeroIntFlow G 5 := by
  classical
  have hbr := isBridgeless_of_isLooplessCubic_of_cyclicallySixConnected hc hcy
  by_cases ho : HasOddnessLe G 4
  · exact hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four
      hbr hc hcy (oddness_le_of_hasOddnessLe ho)
  have hex : ∃ n, ∃ F, IsEvenFactor G F ∧ oddComponentCount G F ≤ 4 ∧
      isolatedCount G F = n := by
    obtain ⟨F, hF, hcount⟩ := hw
    exact ⟨_, F, hF, hcount, rfl⟩
  obtain ⟨F, hF, hcount, hiso⟩ := Nat.find_spec hex
  have hmin : ∀ F', IsEvenFactor G F' → oddComponentCount G F' ≤ 4 →
      isolatedCount G F ≤ isolatedCount G F' := by
    intro F' hF' hc'
    rw [hiso]
    exact Nat.find_min' hex ⟨F', hF', hc', rfl⟩
  by_cases htwo : oddComponentCount G F ≤ 2
  · exact hasNowhereZeroIntFlow_five_of_isBridgeless_of_hasWeakOddnessLe_two
      hbr hc ⟨F, hF, htwo⟩
  obtain ⟨n, hn⟩ := even_oddComponentCount_of_isLooplessCubic hc F
  have h4 : oddComponentCount G F = 4 := by omega
  have h15 := fifteen_le_card hc hcy ho
  have hb : Base G F := ⟨hc, smallForests hc hcy (by omega), hF, hmin⟩
  obtain ⟨Z, fm, hZ⟩ := exists_factorMarks hF h4
  exact fiveFlow_of_mark_choices hc hcy (hb.hasMarkChoices ho fm hZ)

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
