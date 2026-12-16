import TruthMines.AffinePartitionHardness.GraphBridge

set_option autoImplicit false

namespace AffinePartitionMixed
open AffinePartitionIncidence AffinePartitionGeometry AffinePartitionGraphBridge

def columns {n : Nat} (a b c d : Vec n) : List Incidence :=
  (List.finRange n).map (fun i => ⟨a i,b i,c i,d i⟩)

theorem columns_weights {n : Nat} (a b c d : Vec n) :
    sumBy weight (columns a b c d) = rowCount a + rowCount b + rowCount c + rowCount d := by
  rw [counts_vertex_supports]
  simp only [columns, rowCount, List.countP_map, Function.comp_def]

theorem columns_zero_count {n : Nat} : rowCount (@zeroVec n) = 0 := by
  apply List.countP_eq_zero.mpr
  intro i _ h
  simp [zeroVec] at h

theorem columns_pairs {n : Nat} (a b c d : Vec n) :
    ab (columns a b c d) = rowCount (fun i => a i && b i) ∧
    ac (columns a b c d) = rowCount (fun i => a i && c i) ∧
    ad (columns a b c d) = rowCount (fun i => a i && d i) ∧
    bc (columns a b c d) = rowCount (fun i => b i && c i) ∧
    bd (columns a b c d) = rowCount (fun i => b i && d i) ∧
    cd (columns a b c d) = rowCount (fun i => c i && d i) := by
  simp [ab,ac,ad,bc,bd,cd,count_occurrences,columns,rowCount,List.countP_map,Function.comp_def]

theorem units_overlap {n : Nat} {i j : Fin n} (hne : i ≠ j) (z : Fin n) :
    (unitPoint i z && unitPoint j z) = false := by
  cases hh : (unitPoint i z && unitPoint j z) with
  | false => rfl
  | true =>
    simp only [unitPoint, Bool.and_eq_true, beq_iff_eq] at hh
    exact (hne (hh.1.trans hh.2.symm)).elim

theorem unit_columns_weight_two {n : Nat} {i j : Fin n} (hne : i ≠ j) :
    ∀ q ∈ columns zeroVec zeroVec (unitPoint i) (unitPoint j), weight q ≤ 1 := by
  intro q hq
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hq
  have hh := units_overlap hne z
  simp only [weight,zeroVec,indicator]
  cases hi : unitPoint i z <;> cases hj : unitPoint j z <;> simp [hi,hj] at hh ⊢

theorem unit_columns_weight_one {n : Nat} (i : Fin n) :
    ∀ q ∈ columns zeroVec zeroVec zeroVec (unitPoint i), weight q ≤ 1 := by
  intro q hq
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hq
  cases hi : unitPoint i z <;> simp [weight,zeroVec,indicator]

theorem bits_parity_zero (a b c d : Bool) (h : ((a ^^ b) ^^ (c ^^ d)) = false) :
    parity ⟨a,b,c,d⟩ = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [parity,weight,indicator] at h ⊢

theorem columns_parity_zero {n : Nat} (a b c d : Vec n)
    (h : xor4 a b c d = zeroVec) : ∀ q ∈ columns a b c d, parity q = 0 := by
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact bits_parity_zero _ _ _ _ (congrFun h i)

theorem two_split {n : Nat} (a b c d : Vec n) (h : xor4 a b c d = zeroVec)
    (hu : ∀ q ∈ columns zeroVec zeroVec c d, weight q ≤ 1) :
    sumBy parity (columns a b zeroVec zeroVec) =
      sumBy weight (columns zeroVec zeroVec c d) := by
  have he := balanced_parts .two (columns a b c d) (columns_parity_zero a b c d h) ?_
  · simpa [columns, List.map_map, Function.comp_def, triplePart, unitPart, zeroVec] using he
  · intro q hq
    apply hu
    simpa [columns, List.map_map, Function.comp_def, unitPart, zeroVec] using
      (List.mem_map (f := unitPart .two)).mpr ⟨q,hq,rfl⟩

theorem three_split {n : Nat} (a b c d : Vec n) (h : xor4 a b c d = zeroVec)
    (hu : ∀ q ∈ columns zeroVec zeroVec zeroVec d, weight q ≤ 1) :
    sumBy parity (columns a b c zeroVec) =
      sumBy weight (columns zeroVec zeroVec zeroVec d) := by
  have he := balanced_parts .three (columns a b c d) (columns_parity_zero a b c d h) ?_
  · simpa [columns, List.map_map, Function.comp_def, triplePart, unitPart, zeroVec] using he
  · intro q hq
    apply hu
    simpa [columns, List.map_map, Function.comp_def, unitPart, zeroVec] using
      (List.mem_map (f := unitPart .three)).mpr ⟨q,hq,rfl⟩

theorem two_triple_columns_bound {n : Nat} (a b : Vec n) :
    ∀ q ∈ columns a b zeroVec zeroVec, weight q ≤ 2 := by
  intro q hq
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hq
  cases a z <;> cases b z <;> simp [weight,zeroVec,indicator]

theorem three_triple_columns_bound {n : Nat} (G : GraphCoordinates n) {a b c : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ q ∈ columns (vertexPoint G a) (vertexPoint G b) (vertexPoint G c) zeroVec, weight q ≤ 2 := by
  intro q hq
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hq
  cases hcoord : G.coord z <;>
    simp only [weight, vertexPoint, hcoord, supports, zeroVec, indicator, Bool.or_eq_true,
      beq_iff_eq] <;> grind

theorem pair_zero_right {n : Nat} (a : Vec n) :
    rowCount (fun i => a i && zeroVec i) = 0 := by
  have he : (fun i => a i && zeroVec i) = zeroVec := by funext i; simp [zeroVec]
  rw [he,columns_zero_count]

theorem pair_zero_left {n : Nat} (a : Vec n) :
    rowCount (fun i => zeroVec i && a i) = 0 := by
  have he : (fun i => zeroVec i && a i) = zeroVec := by funext i; simp [zeroVec]
  rw [he,columns_zero_count]

theorem two_vertex_two_unit_no_plane {n : Nat} (G : GraphCoordinates n)
    {a b : Nat} {i j : Fin n} (hab : a ≠ b) (hij : i ≠ j)
    (ha : rowCount (vertexPoint G a) = 3) (hb : rowCount (vertexPoint G b) = 3) :
    xor4 (vertexPoint G a) (vertexPoint G b) (unitPoint i) (unitPoint j) ≠ zeroVec := by
  intro hz
  have hb' := two_split _ _ _ _ hz (unit_columns_weight_two hij)
  rw [columns_weights, columns_zero_count, unit_count, unit_count] at hb'
  let cs := columns (vertexPoint G a) (vertexPoint G b) zeroVec zeroVec
  obtain ⟨pab,pac,pad,pbc,pbd,pcd⟩ :=
    columns_pairs (vertexPoint G a) (vertexPoint G b) zeroVec zeroVec
  have hw : sumBy weight cs = 6 := by
    simp [cs,columns_weights,ha,hb,columns_zero_count]
  have hh := two_triples cs (two_triple_columns_bound _ _) hw
    (by rw [show cs = _ from rfl, pab]; exact common_le_one G hab)
    (pac.trans (pair_zero_right _)) (pad.trans (pair_zero_right _))
    (pbc.trans (pair_zero_right _)) (pbd.trans (pair_zero_right _))
    (pcd.trans (pair_zero_right _))
  change 4 ≤ sumBy parity (columns (vertexPoint G a) (vertexPoint G b) zeroVec zeroVec) at hh
  omega

theorem three_vertex_one_unit_no_plane {n : Nat} (G : GraphCoordinates n)
    {a b c : Nat} (i : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : rowCount (vertexPoint G a) = 3) (hb : rowCount (vertexPoint G b) = 3)
    (hc : rowCount (vertexPoint G c) = 3) :
    xor4 (vertexPoint G a) (vertexPoint G b) (vertexPoint G c) (unitPoint i) ≠ zeroVec := by
  intro hz
  have hb' := three_split _ _ _ _ hz (unit_columns_weight_one i)
  rw [columns_weights, columns_zero_count, unit_count] at hb'
  let cs := columns (vertexPoint G a) (vertexPoint G b) (vertexPoint G c) zeroVec
  obtain ⟨pab,pac,pad,pbc,pbd,pcd⟩ :=
    columns_pairs (vertexPoint G a) (vertexPoint G b) (vertexPoint G c) zeroVec
  have hw : sumBy weight cs = 9 := by
    simp [cs,columns_weights,ha,hb,hc,columns_zero_count]
  have hh := three_triples cs (three_triple_columns_bound G hab hac hbc) hw
    (by rw [show cs = _ from rfl, pab]; exact common_le_one G hab)
    (by rw [show cs = _ from rfl, pac]; exact common_le_one G hac)
    (by rw [show cs = _ from rfl, pbc]; exact common_le_one G hbc)
    (pad.trans (pair_zero_right _)) (pbd.trans (pair_zero_right _))
    (pcd.trans (pair_zero_right _))
  change 3 ≤ sumBy parity (columns (vertexPoint G a) (vertexPoint G b) (vertexPoint G c) zeroVec) at hh
  omega


theorem zero_vertex_four_units_no_plane {n : Nat} {a b c d : Fin n}
    (h : FourDistinct a b c d) :
    xor4 (unitPoint a) (unitPoint b) (unitPoint c) (unitPoint d) ≠ zeroVec := by
  obtain ⟨hab,hac,had,_,_,_⟩ := h
  intro hz
  have hi := congrFun hz a
  simp [xor4,plus,unitPoint,zeroVec, beq_false_of_ne (Ne.symm hab),
    beq_false_of_ne (Ne.symm hac), beq_false_of_ne (Ne.symm had)] at hi

theorem xor4_one_vertex_exact_support {n : Nat} (G : GraphCoordinates n) (v : Nat)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hz : xor4 (vertexPoint G v) (unitPoint i) (unitPoint j) (unitPoint k) = zeroVec) :
    ∀ z, vertexPoint G v z = true ↔ z = i ∨ z = j ∨ z = k := by
  intro z
  have hi := congrFun hz z
  by_cases zi : z = i
  · subst z
    simp [xor4,plus,zeroVec,unitPoint,beq_false_of_ne (Ne.symm hij),
      beq_false_of_ne (Ne.symm hik)] at hi
    simp [hi]
  by_cases zj : z = j
  · subst z
    simp [xor4,plus,zeroVec,unitPoint,beq_false_of_ne hij,
      beq_false_of_ne (Ne.symm hjk)] at hi
    simp [hi]
  by_cases zk : z = k
  · subst z
    simp [xor4,plus,zeroVec,unitPoint,beq_false_of_ne hik,
      beq_false_of_ne hjk] at hi
    simp [hi]
  simp [xor4,plus,zeroVec,unitPoint,beq_false_of_ne (Ne.symm zi),
    beq_false_of_ne (Ne.symm zj),beq_false_of_ne (Ne.symm zk)] at hi
  simp [hi,zi,zj,zk]


def vertexLabel {n : Nat} : PointLabel n → Bool
  | .vertex _ => true
  | .unit _ => false

theorem segregate_labels {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih =>
    cases ha : p a with
    | false =>
      simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle).trans (List.Perm.cons a ih)
    | true =>
      simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact List.Perm.cons a ih

def xorLabels {n : Nat} (G : GraphCoordinates n) : List (PointLabel n) → Vec n
  | [] => zeroVec
  | x :: xs => plus (point G x) (xorLabels G xs)

theorem xorLabels_perm {n : Nat} (G : GraphCoordinates n) {xs ys : List (PointLabel n)}
    (h : xs.Perm ys) : xorLabels G xs = xorLabels G ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [xorLabels, ih]
  | swap x y l =>
    funext i
    simp only [xorLabels, plus]
    have swap (a b c : Bool) : (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by
      cases a <;> cases b <;> cases c <;> decide
    exact swap _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem xorLabels_four {n : Nat} (G : GraphCoordinates n) (a b c d : PointLabel n) :
    xorLabels G [a,b,c,d] = xor4 (point G a) (point G b) (point G c) (point G d) := by
  funext i
  simp only [xorLabels, xor4, plus, zeroVec]
  have reassoc (a b c d : Bool) :
      (a ^^ (b ^^ (c ^^ (d ^^ false)))) = ((a ^^ b) ^^ (c ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact reassoc _ _ _ _

/-- Sorting vertex labels before unit labels is a permutation, preserving
the XOR of the points and the distinctness of their labels. -/
theorem vertex_ordering_preserves {n : Nat} (G : GraphCoordinates n) (xs : List (PointLabel n)) :
    let ys := xs.filter vertexLabel ++ xs.filter (fun x => !vertexLabel x)
    xorLabels G ys = xorLabels G xs ∧ (ys.Nodup ↔ xs.Nodup) := by
  intro ys
  have hp : ys.Perm xs := segregate_labels vertexLabel xs
  exact ⟨xorLabels_perm G hp, hp.nodup_iff⟩


def SortedFour {n : Nat} (a b c d : PointLabel n) : Prop :=
  (vertexLabel b = true → vertexLabel a = true) ∧
  (vertexLabel c = true → vertexLabel b = true) ∧
  (vertexLabel d = true → vertexLabel c = true)

def NoCliqueFour {n : Nat} (G : GraphCoordinates n) : Prop :=
  ∀ a b c d, FourDistinct a b c d → ¬
    (adjacent G a b ∧ adjacent G a c ∧ adjacent G a d ∧
      adjacent G b c ∧ adjacent G b d ∧ adjacent G c d)

/-- Complete classification for a quartet sorted with vertices first.
The preceding permutation lemma is independent of the affine geometry. -/
theorem sorted_zero_xor_classified {n : Nat} (G : GraphCoordinates n)
    (a b c d : PointLabel n) (hs : SortedFour a b c d)
    (hd : FourDistinct a b c d)
    (hthree : ∀ p ∈ [a,b,c,d], ∀ v, p = .vertex v → rowCount (vertexPoint G v) = 3)
    (hno : NoCliqueFour G)
    (hzero : xor4 (point G a) (point G b) (point G c) (point G d) = zeroVec) :
    ∃ v i j k, a = .vertex v ∧ b = .unit i ∧ c = .unit j ∧ d = .unit k ∧
      ∀ z, vertexPoint G v z = true ↔ z = i ∨ z = j ∨ z = k := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [SortedFour,vertexLabel] at hs
  all_goals simp only [point] at hzero
  all_goals unfold FourDistinct at hd
  case unit.unit.unit.unit i j k z =>
    exact (zero_vertex_four_units_no_plane (by simpa [FourDistinct] using hd) hzero).elim
  case vertex.unit.unit.unit v i j k =>
    refine ⟨v,i,j,k,rfl,rfl,rfl,rfl,?_⟩
    exact xor4_one_vertex_exact_support G v (by simpa using hd.2.2.2.1)
      (by simpa using hd.2.2.2.2.1) (by simpa using hd.2.2.2.2.2) hzero
  case vertex.vertex.unit.unit u v i j =>
    exact (two_vertex_two_unit_no_plane G (by simpa using hd.1)
      (by simpa using hd.2.2.2.2.2)
      (hthree _ (by simp) u rfl) (hthree _ (by simp) v rfl) hzero).elim
  case vertex.vertex.vertex.unit u v w i =>
    exact (three_vertex_one_unit_no_plane G i (by simpa using hd.1)
      (by simpa using hd.2.1) (by simpa using hd.2.2.2.1)
      (hthree _ (by simp) u rfl) (hthree _ (by simp) v rfl)
      (hthree _ (by simp) w rfl) hzero).elim
  case vertex.vertex.vertex.vertex u v w x =>
    have he : FourDistinct u v w x := by simpa [FourDistinct] using hd
    exact (hno u v w x he (four_vertex_xor_forces_clique G u v w x he
      (hthree _ (by simp) u rfl) (hthree _ (by simp) v rfl)
      (hthree _ (by simp) w rfl) (hthree _ (by simp) x rfl) hzero)).elim


def LabelOrder {n : Nat} (a b : PointLabel n) : Prop :=
  vertexLabel b = true → vertexLabel a = true

theorem pairwise_of_uniform {α : Type} (R : α → α → Prop) (xs : List α)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, R a b) : xs.Pairwise R := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun b hb => h a (by simp) b (by simp [hb]),
      ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))⟩

theorem filtered_labels_ordered {n : Nat} (xs : List (PointLabel n)) :
    (xs.filter vertexLabel ++ xs.filter (fun x => !vertexLabel x)).Pairwise LabelOrder := by
  apply List.pairwise_append.mpr
  refine ⟨pairwise_of_uniform _ _ ?_, pairwise_of_uniform _ _ ?_, ?_⟩
  · intro a ha _ _ _
    exact (List.mem_filter.mp ha).2
  · intro _ _ b hb ht
    have hh := (List.mem_filter.mp hb).2
    simp [ht] at hh
  · intro a ha _ _ _
    exact (List.mem_filter.mp ha).2

theorem length_four_rep {α : Type} (xs : List α) (h : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  rcases xs with _ | ⟨a,xs⟩
  · simp at h
  rcases xs with _ | ⟨b,xs⟩
  · simp at h
  rcases xs with _ | ⟨c,xs⟩
  · simp at h
  rcases xs with _ | ⟨d,xs⟩
  · simp at h
  rcases xs with _ | ⟨e,xs⟩
  · exact ⟨a,b,c,d,rfl⟩
  · simp at h

theorem sortedFour_of_pairwise {n : Nat} (a b c d : PointLabel n)
    (h : [a,b,c,d].Pairwise LabelOrder) : SortedFour a b c d := by
  obtain ⟨h1,h⟩ := List.pairwise_cons.mp h
  obtain ⟨h2,h⟩ := List.pairwise_cons.mp h
  obtain ⟨h3,_⟩ := List.pairwise_cons.mp h
  exact ⟨h1 b (by simp),h2 c (by simp),h3 d (by simp)⟩

theorem distinctFour_of_nodup {α : Type} (a b c d : α) (h : [a,b,c,d].Nodup) :
    FourDistinct a b c d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.1.1,h.2.1.2,h.2.2.1⟩

/-- Plane classification for an arbitrary order of four distinct labels.
The hypotheses are only the vertex support weight and absence of a K4. -/
theorem zero_xor_labels_classified {n : Nat} (G : GraphCoordinates n)
    (xs : List (PointLabel n)) (hlen : xs.length = 4) (hn : xs.Nodup)
    (hthree : ∀ p ∈ xs, ∀ v, p = .vertex v → rowCount (vertexPoint G v) = 3)
    (hno : NoCliqueFour G) (hz : xorLabels G xs = zeroVec) :
    ∃ v i j k, xs.Perm [.vertex v,.unit i,.unit j,.unit k] ∧
      ∀ z, vertexPoint G v z = true ↔ z = i ∨ z = j ∨ z = k := by
  let ys := xs.filter vertexLabel ++ xs.filter (fun x => !vertexLabel x)
  have hp : ys.Perm xs := segregate_labels vertexLabel xs
  have hy : ys.length = 4 := hp.length_eq.trans hlen
  obtain ⟨a,b,c,d,he⟩ := length_four_rep ys hy
  have ht : [a,b,c,d].Pairwise LabelOrder := by
    rw [← he]
    exact filtered_labels_ordered xs
  have hn' : [a,b,c,d].Nodup := by
    rw [← he]
    exact hp.nodup_iff.mpr hn
  have hthree' : ∀ p ∈ [a,b,c,d], ∀ v, p = .vertex v → rowCount (vertexPoint G v) = 3 := by
    intro p hh v hv
    rw [← he] at hh
    exact hthree p (hp.mem_iff.mp hh) v hv
  have hz' : xor4 (point G a) (point G b) (point G c) (point G d) = zeroVec := by
    rw [← xorLabels_four, ← he, xorLabels_perm G hp]
    exact hz
  obtain ⟨v,i,j,k,ha,hb,hc,hd,hw⟩ := sorted_zero_xor_classified G a b c d
    (sortedFour_of_pairwise a b c d ht) (distinctFour_of_nodup a b c d hn')
    hthree' hno hz'
  exact ⟨v,i,j,k,hp.symm.trans (by rw [he,ha,hb,hc,hd]),hw⟩


def ValidLabel {n : Nat} (V : Nat → Prop) (p : PointLabel n) : Prop :=
  ∀ v, p = .vertex v → V v

def encodedSupport {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop) (x : Vec n) : Prop :=
  ∃ p, ValidLabel V p ∧ point G p = x

noncomputable def markedPoint {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop) (x : Vec n) :
    Bool := by
  classical
  exact decide (∃ v, V v ∧ vertexPoint G v = x)

theorem markedAtLabel {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3)
    (p : PointLabel n) (hp : ValidLabel V p) :
    markedPoint G V (point G p) = vertexLabel p := by
  classical
  cases p with
  | vertex v =>
    exact decide_eq_true ⟨v,hp v rfl,rfl⟩
  | unit i =>
    apply decide_eq_false_iff_not.mpr
    rintro ⟨v,hv,he⟩
    have he' := encoded_points_distinct G V hthree (.vertex v) (.unit i)
      (fun u hu => by cases hu; exact hv) hp he
    contradiction

theorem every_plane_one_vertex {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3)
    (hno : NoCliqueFour G)
    (a b c d : Vec n)
    (ha : encodedSupport G V a) (hb : encodedSupport G V b)
    (hc : encodedSupport G V c) (hd : encodedSupport G V d)
    (hne : FourDistinct a b c d) (hz : xor4 a b c d = zeroVec) :
    tag (markedPoint G V a) + tag (markedPoint G V b) +
      tag (markedPoint G V c) + tag (markedPoint G V d) = 1 := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  obtain ⟨c,hc,rfl⟩ := hc
  obtain ⟨d,hd,rfl⟩ := hd
  have hn : [a,b,c,d].Nodup := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hne
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    exact ⟨⟨fun h => h1 (congrArg (point G) h),fun h => h2 (congrArg (point G) h),
      fun h => h3 (congrArg (point G) h)⟩,
      ⟨fun h => h4 (congrArg (point G) h),fun h => h5 (congrArg (point G) h)⟩,
      ⟨fun h => h6 (congrArg (point G) h), by simp⟩⟩
  have hw : ∀ p ∈ [a,b,c,d], ∀ v, p = .vertex v → rowCount (vertexPoint G v) = 3 := by
    intro p hp v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact hthree v (ha v hv)
    · exact hthree v (hb v hv)
    · exact hthree v (hc v hv)
    · exact hthree v (hd v hv)
  rw [← xorLabels_four] at hz
  obtain ⟨v,i,j,k,hperm,_⟩ := zero_xor_labels_classified G [a,b,c,d] rfl hn hw hno hz
  have hcnt := hperm.countP_eq vertexLabel
  rw [markedAtLabel G V hthree a ha, markedAtLabel G V hthree b hb,
    markedAtLabel G V hthree c hc, markedAtLabel G V hthree d hd]
  simp [List.countP_cons, vertexLabel] at hcnt
  simp only [tag, vertexLabel]
  omega

theorem no_three_flat_in_encoded_support {n : Nat} (G : GraphCoordinates n)
    (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3)
    (hno : NoCliqueFour G) (o u v w : Vec n)
    (hin : ∀ s, encodedSupport G V (atFrame o u v w s))
    (injective : ∀ ⦃a b⦄, atFrame o u v w a = atFrame o u v w b → a = b) : False :=
  no_injective_three_frame o u v w (markedPoint G V) (encodedSupport G V) hin
    (every_plane_one_vertex G V hthree hno) injective

#print axioms no_three_flat_in_encoded_support
#print axioms every_plane_one_vertex
#print axioms zero_xor_labels_classified
#print axioms sorted_zero_xor_classified
#print axioms vertex_ordering_preserves
#print axioms xorLabels_four
#print axioms zero_vertex_four_units_no_plane
#print axioms xor4_one_vertex_exact_support
#print axioms two_vertex_two_unit_no_plane
#print axioms three_vertex_one_unit_no_plane

end AffinePartitionMixed
