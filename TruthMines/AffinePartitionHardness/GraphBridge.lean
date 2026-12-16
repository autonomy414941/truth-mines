import TruthMines.AffinePartitionHardness.Incidence
import TruthMines.AffinePartitionHardness.Geometry

set_option autoImplicit false

namespace AffinePartitionGraphBridge
open AffinePartitionIncidence AffinePartitionGeometry

structure GraphCoordinates (n : Nat) where
  coord : Fin n → GraphCoord
  injective : ∀ ⦃i j⦄, coord i = coord j → i = j
  ordered : ∀ i u v, coord i = .edge u v → u < v

def adjacent {n : Nat} (G : GraphCoordinates n) (u v : Nat) : Prop :=
  ∃ i, edgeHasEndpoints u v (G.coord i)

def vertexPoint {n : Nat} (G : GraphCoordinates n) (v : Nat) : Vec n :=
  fun i => supports v (G.coord i)

def unitPoint {n : Nat} (i : Fin n) : Vec n :=
  fun j => i == j

def rowCount {n : Nat} (p : Fin n → Bool) : Nat := (List.finRange n).countP p

def common {n : Nat} (G : GraphCoordinates n) (u v : Nat) : Nat :=
  rowCount (fun i => vertexPoint G u i && vertexPoint G v i)

theorem at_most_one_true {α : Type} (xs : List α) (nodup : xs.Nodup) (p : α → Bool)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a = b) :
    xs.countP p ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hm := List.nodup_cons.mp nodup
    simp only [List.countP_cons]
    by_cases ha : p a = true
    · have hz : xs.countP p = 0 := by
        apply List.countP_eq_zero.mpr
        intro b hb hpb
        have he := unique a (by simp) b (by simp [hb]) ha hpb
        exact hm.1 (he ▸ hb)
      simp [ha,hz]
    · simp only [ha]
      exact ih hm.2 (fun a ha b hb hpa hpb => unique a (by simp [ha]) b (by simp [hb]) hpa hpb)

theorem edge_coord_unique {n : Nat} (G : GraphCoordinates n) (u v : Nat) (i j : Fin n)
    (hi : edgeHasEndpoints u v (G.coord i))
    (hj : edgeHasEndpoints u v (G.coord j)) : i = j := by
  cases hci : G.coord i with
  | privateTag a t => simp [hci,edgeHasEndpoints] at hi
  | edge a b =>
    cases hcj : G.coord j with
    | privateTag c t => simp [hcj,edgeHasEndpoints] at hj
    | edge c d =>
      have hab := G.ordered i a b hci
      have hcd := G.ordered j c d hcj
      simp only [hci,hcj,edgeHasEndpoints] at hi hj
      apply G.injective
      rw [hci,hcj]
      grind

theorem common_le_one {n : Nat} (G : GraphCoordinates n) {u v : Nat} (huv : u ≠ v) :
    common G u v ≤ 1 := by
  apply at_most_one_true _ (List.nodup_finRange n)
  intro i _ j _ hi hj
  exact edge_coord_unique G u v i j
    ((private_or_edge_shared u v (G.coord i) huv).mp hi)
    ((private_or_edge_shared u v (G.coord j) huv).mp hj)

theorem common_positive_iff_adjacent {n : Nat} (G : GraphCoordinates n) {u v : Nat}
    (huv : u ≠ v) : 0 < common G u v ↔ adjacent G u v := by
  unfold common rowCount adjacent
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,(private_or_edge_shared u v (G.coord i) huv).mp hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,by simp,(private_or_edge_shared u v (G.coord i) huv).mpr hi⟩

/-- A symbolic point label. Distinctness of geometric representations
is checked separately when transferring labelled plane packings. -/
inductive PointLabel (n : Nat) where
  | vertex (v : Nat)
  | unit (i : Fin n)

def point {n : Nat} (G : GraphCoordinates n) (p : PointLabel n) : Vec n :=
  match p with
  | .vertex v => vertexPoint G v
  | .unit i => unitPoint i

def designatedPlane {n : Nat} (G : GraphCoordinates n) (v : Nat) :
    PointLabel n → Prop
  | .vertex u => u = v
  | .unit i => vertexPoint G v i = true

theorem designated_planes_intersect {n : Nat} (G : GraphCoordinates n) {u v : Nat}
    (huv : u ≠ v) :
    (∃ p, designatedPlane G u p ∧ designatedPlane G v p) ↔ adjacent G u v := by
  constructor
  · rintro ⟨p,hu,hv⟩
    cases p with
    | vertex w =>
      exact (huv (hu.symm.trans hv)).elim
    | unit i =>
      exact ⟨i,(private_or_edge_shared u v (G.coord i) huv).mp
        (by simpa only [Bool.and_eq_true, designatedPlane, vertexPoint] using And.intro hu hv)⟩
  · rintro ⟨i,hi⟩
    have hh := (private_or_edge_shared u v (G.coord i) huv).mpr hi
    simp only [Bool.and_eq_true] at hh
    exact ⟨.unit i,hh.1,hh.2⟩

theorem plane_packing_iff_independent {n : Nat} (G : GraphCoordinates n)
    (vs : List Nat) :
    (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v →
      ¬ ∃ p, designatedPlane G u p ∧ designatedPlane G v p) ↔
    (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → ¬ adjacent G u v) := by
  constructor
  · intro h u hu v hv hne he
    exact h u hu v hv hne ((designated_planes_intersect G hne).mpr he)
  · intro h u hu v hv hne he
    exact h u hu v hv hne ((designated_planes_intersect G hne).mp he)


def vertexColumns {n : Nat} (G : GraphCoordinates n) (a b c d : Nat) : List Incidence :=
  (List.finRange n).map (fun i => asIncidence a b c d (G.coord i))

theorem vertex_count_table {n : Nat} (G : GraphCoordinates n) (a b c d : Nat) :
    sumBy weight (vertexColumns G a b c d) =
      rowCount (vertexPoint G a) + rowCount (vertexPoint G b) +
      rowCount (vertexPoint G c) + rowCount (vertexPoint G d) := by
  rw [counts_vertex_supports]
  simp only [vertexColumns, rowCount, List.countP_map, Function.comp_def, asIncidence]
  rfl

theorem vertex_pairs_table {n : Nat} (G : GraphCoordinates n) (a b c d : Nat) :
    ab (vertexColumns G a b c d) = common G a b ∧
    ac (vertexColumns G a b c d) = common G a c ∧
    ad (vertexColumns G a b c d) = common G a d ∧
    bc (vertexColumns G a b c d) = common G b c ∧
    bd (vertexColumns G a b c d) = common G b d ∧
    cd (vertexColumns G a b c d) = common G c d := by
  unfold ab ac ad bc bd cd
  simp only [count_occurrences]
  simp [vertexColumns, common, rowCount, List.countP_map, Function.comp_def, asIncidence, vertexPoint]

theorem vertex_xor_table {n : Nat} (G : GraphCoordinates n) (a b c d : Nat)
    (h : xor4 (vertexPoint G a) (vertexPoint G b) (vertexPoint G c) (vertexPoint G d) = zeroVec) :
    sumBy parity (vertexColumns G a b c d) = 0 := by
  rw [parity_counts_xor, List.countP_eq_zero]
  intro z hz hz'
  unfold vertexColumns at hz
  obtain ⟨i,_,he⟩ := List.mem_map.mp hz
  subst z
  have hi := congrFun h i
  simp only [xor4, xorCoordinate, asIncidence, vertexPoint, plus, zeroVec] at hi hz'
  have assoc (p q r s : Bool) : ((p ^^ q) ^^ (r ^^ s)) = (((p ^^ q) ^^ r) ^^ s) := by
    cases p <;> cases q <;> cases r <;> cases s <;> decide
  rw [assoc] at hi
  rw [hi] at hz'
  contradiction

theorem four_vertex_xor_forces_clique {n : Nat} (G : GraphCoordinates n)
    (a b c d : Nat) (hd : FourDistinct a b c d)
    (ha : rowCount (vertexPoint G a) = 3) (hb : rowCount (vertexPoint G b) = 3)
    (hc : rowCount (vertexPoint G c) = 3) (he : rowCount (vertexPoint G d) = 3)
    (hzero : xor4 (vertexPoint G a) (vertexPoint G b) (vertexPoint G c) (vertexPoint G d) = zeroVec) :
    adjacent G a b ∧ adjacent G a c ∧ adjacent G a d ∧
      adjacent G b c ∧ adjacent G b d ∧ adjacent G c d := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  obtain ⟨pab,pac,pad,pbc,pbd,pcd⟩ := vertex_pairs_table G a b c d
  have hcol : ∀ q ∈ vertexColumns G a b c d, weight q ≤ 2 := by
    intro q hq
    unfold vertexColumns at hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact two_endpoints_bound a b c d (G.coord i) hab hac had hbc hbd hcd
  have hh := four_triples (vertexColumns G a b c d) hcol
    (by rw [vertex_count_table,ha,hb,hc,he])
    (vertex_xor_table G a b c d hzero)
    (by rw [pab]; exact common_le_one G hab)
    (by rw [pac]; exact common_le_one G hac)
    (by rw [pad]; exact common_le_one G had)
    (by rw [pbc]; exact common_le_one G hbc)
    (by rw [pbd]; exact common_le_one G hbd)
    (by rw [pcd]; exact common_le_one G hcd)
  rw [pab,pac,pad,pbc,pbd,pcd] at hh
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hh
  exact ⟨(common_positive_iff_adjacent G hab).mp (by omega),
    (common_positive_iff_adjacent G hac).mp (by omega),
    (common_positive_iff_adjacent G had).mp (by omega),
    (common_positive_iff_adjacent G hbc).mp (by omega),
    (common_positive_iff_adjacent G hbd).mp (by omega),
    (common_positive_iff_adjacent G hcd).mp (by omega)⟩


theorem three_members_exhaust {α : Type} (xs : List α) (hlen : xs.length = 3)
    (a b c z : α) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hz : z ∈ xs)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    z = a ∨ z = b ∨ z = c := by
  rcases xs with _ | ⟨u,xs⟩
  · simp at hlen
  rcases xs with _ | ⟨v,xs⟩
  · simp at hlen
  rcases xs with _ | ⟨w,xs⟩
  · simp at hlen
  rcases xs with _ | ⟨t,xs⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hz
    grind
  · simp at hlen

theorem row_three_coordinates {n : Nat} (G : GraphCoordinates n) (v : Nat)
    (hv : rowCount (vertexPoint G v) = 3)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : vertexPoint G v i = true) (hj : vertexPoint G v j = true)
    (hk : vertexPoint G v k = true) (z : Fin n) :
    vertexPoint G v z = true ↔ z = i ∨ z = j ∨ z = k := by
  let xs := (List.finRange n).filter (vertexPoint G v)
  have hlen : xs.length = 3 := by simpa [xs, rowCount, List.countP_eq_length_filter] using hv
  constructor
  · intro hz
    exact three_members_exhaust xs hlen i j k z
      (by simp [xs,hi]) (by simp [xs,hj]) (by simp [xs,hk]) (by simp [xs,hz]) hij hik hjk
  · rintro (rfl|rfl|rfl)
    · exact hi
    · exact hj
    · exact hk

theorem unit_distinct {n : Nat} {i j : Fin n} (h : i ≠ j) :
    unitPoint i ≠ unitPoint j := by
  intro he
  have h' := congrFun he j
  simp [unitPoint,h] at h'

theorem designated_plane_geometry {n : Nat} (G : GraphCoordinates n) (v : Nat)
    (hv : rowCount (vertexPoint G v) = 3)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : vertexPoint G v i = true) (hj : vertexPoint G v j = true)
    (hk : vertexPoint G v k = true) :
    FourDistinct (vertexPoint G v) (unitPoint i) (unitPoint j) (unitPoint k) ∧
      xor4 (vertexPoint G v) (unitPoint i) (unitPoint j) (unitPoint k) = zeroVec := by
  constructor
  · refine ⟨?_,?_,?_,unit_distinct hij,unit_distinct hik,unit_distinct hjk⟩
    · intro he
      have h := congrFun he j
      simp [unitPoint,hj,hij] at h
    · intro he
      have h := congrFun he k
      simp [unitPoint,hk,hjk] at h
    · intro he
      have h := congrFun he i
      simp [unitPoint,hi,Ne.symm hik] at h
  · funext z
    have hs := row_three_coordinates G v hv i j k hij hik hjk hi hj hk z
    by_cases zi : z = i
    · subst z
      simp [xor4, plus, zeroVec, unitPoint, hi, beq_false_of_ne (Ne.symm hij), beq_false_of_ne (Ne.symm hik)]
    by_cases zj : z = j
    · subst z
      simp [xor4, plus, zeroVec, unitPoint, hj, beq_false_of_ne hij, beq_false_of_ne (Ne.symm hjk)]
    by_cases zk : z = k
    · subst z
      simp [xor4, plus, zeroVec, unitPoint, hk, beq_false_of_ne hik, beq_false_of_ne hjk]
    have hfalse : vertexPoint G v z = false := by
      cases h : vertexPoint G v z with
      | false => rfl
      | true => exact (by simpa [zi,zj,zk] using hs.mp h)
    simp [xor4, plus, zeroVec, unitPoint, hfalse, beq_false_of_ne (Ne.symm zi), beq_false_of_ne (Ne.symm zj), beq_false_of_ne (Ne.symm zk)]


theorem unit_count {n : Nat} (i : Fin n) : rowCount (unitPoint i) = 1 := by
  have hl : 0 < rowCount (unitPoint i) := by
    apply List.countP_pos_iff.mpr
    exact ⟨i, by simp, by simp [unitPoint]⟩
  have hu : rowCount (unitPoint i) ≤ 1 := by
    apply at_most_one_true _ (List.nodup_finRange n)
    intro a _ b _ ha hb
    simp only [unitPoint, beq_iff_eq] at ha hb
    exact ha.symm.trans hb
  omega

theorem vertex_points_distinct {n : Nat} (G : GraphCoordinates n) {u v : Nat} (huv : u ≠ v)
    (hu : rowCount (vertexPoint G u) = 3) :
    vertexPoint G u ≠ vertexPoint G v := by
  intro he
  have hh := common_le_one G huv
  unfold common at hh
  rw [← he] at hh
  simp only [Bool.and_self] at hh
  change rowCount (vertexPoint G u) ≤ 1 at hh
  exact (by omega : False)

theorem encoded_points_distinct {n : Nat} (G : GraphCoordinates n)
    (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3)
    (p q : PointLabel n)
    (hp : ∀ v, p = .vertex v → V v) (hq : ∀ v, q = .vertex v → V v)
    (he : point G p = point G q) : p = q := by
  cases p with
  | vertex u =>
    cases q with
    | vertex v =>
      by_cases h : u = v
      · subst v; rfl
      · exact (vertex_points_distinct G h (hthree u (hp u rfl)) he).elim
    | unit i =>
      have h : vertexPoint G u = unitPoint i := he
      have hcount := hthree u (hp u rfl)
      rw [h,unit_count] at hcount
      contradiction
  | unit i =>
    cases q with
    | vertex u =>
      have h : vertexPoint G u = unitPoint i := he.symm
      have hcount := hthree u (hq u rfl)
      rw [h,unit_count] at hcount
      contradiction
    | unit j =>
      by_cases h : i = j
      · subst j; rfl
      · exact (unit_distinct h he).elim


theorem geometrical_planes_intersect {n : Nat} (G : GraphCoordinates n)
    (V : Nat → Prop) (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3)
    {u v : Nat} (hu : V u) (hv : V v) (huv : u ≠ v) :
    (∃ p q, designatedPlane G u p ∧ designatedPlane G v q ∧ point G p = point G q) ↔
      adjacent G u v := by
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    have hpp : ∀ x, p = .vertex x → V x := by
      intro x hx
      rw [hx] at hp
      change x = u at hp
      rw [hp]
      exact hu
    have hqq : ∀ x, q = .vertex x → V x := by
      intro x hx
      rw [hx] at hq
      change x = v at hq
      rw [hq]
      exact hv
    have he' := encoded_points_distinct G V hthree p q hpp hqq he
    exact (designated_planes_intersect G huv).mp ⟨p,hp,he' ▸ hq⟩
  · intro h
    obtain ⟨p,hp,hq⟩ := (designated_planes_intersect G huv).mpr h
    exact ⟨p,p,hp,hq,rfl⟩

#print axioms geometrical_planes_intersect
#print axioms encoded_points_distinct
#print axioms designated_plane_geometry
#print axioms four_vertex_xor_forces_clique
#print axioms designated_planes_intersect
#print axioms plane_packing_iff_independent
#print axioms common_le_one

end AffinePartitionGraphBridge
