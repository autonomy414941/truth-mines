module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.Statement

/-!
# Explicit non-vacuity witness: the 4-regular torus grid `C₅ □ C₅`

This module constructs the 25-vertex 4-regular triangle-free torus grid `C₅ □ C₅`
on `ZMod 5 × ZMod 5` (definitionally `Fin 5 × Fin 5`), equips it with its standard
counterclockwise orientable rotation system (25 square faces, Euler characteristic
`25 - 50 + 25 = 0`), proves that it is connected, triangle-free, of minimum degree at
least 3 (in fact 4-regular), and polyhedral, and transports the structure along
`finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25` as supporting non-vacuity evidence for the toroidal polyhedral map model.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

namespace TorusWitness

/-- Unit step vectors on the `5 × 5` torus grid in counterclockwise order:
0 = East `(1, 0)`, 1 = North `(0, 1)`, 2 = West `(-1, 0)`, 3 = South `(0, -1)`. -/
def dirVec : ZMod 4 → ZMod 5 × ZMod 5
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (4, 0)
  | 3 => (0, 4)

/-- Offset from a dart's tail vertex to the canonical coordinate of the square face
lying to the right of the dart. -/
def faceOffset : ZMod 4 → ZMod 5 × ZMod 5
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (4, 1)
  | 3 => (4, 0)

/-- Corner position relative to a face's canonical coordinate. -/
def corner (k : ZMod 4) : ZMod 5 × ZMod 5 :=
  -(faceOffset k)

private lemma dirVec_add_opp (d : ZMod 4) : dirVec d + dirVec (d + 2) = 0 := by
  decide +revert

private lemma dirVec_ne_zero (d : ZMod 4) : dirVec d ≠ 0 := by
  decide +revert

private lemma dirVec_injective : Function.Injective dirVec := by
  decide

private lemma dirVec_sum3_ne_zero (d₁ d₂ d₃ : ZMod 4) :
    dirVec d₁ + dirVec d₂ + dirVec d₃ ≠ 0 := by
  decide +revert

private lemma faceOffset_injective : Function.Injective faceOffset := by
  decide

private lemma dirVec_add_faceOffset_pred (d : ZMod 4) :
    dirVec d + faceOffset (d + 3) = faceOffset d := by
  decide +revert

private lemma corner_next (d : ZMod 4) : corner d + dirVec d = corner (d + 3) := by
  decide +revert

private lemma square_overlap_left (a₁ a₂ b₁ b₂ : ZMod 4)
    (hΔ : corner a₁ - corner b₁ ≠ 0)
    (hne : a₁ ≠ a₂)
    (h2 : corner a₂ - corner b₂ = corner a₁ - corner b₁) :
    a₂ = a₁ + 1 ∨ a₁ = a₂ + 1 := by
  decide +revert

private lemma square_overlap_right (a₁ a₂ b₁ b₂ : ZMod 4)
    (hΔ : corner a₁ - corner b₁ ≠ 0)
    (hne : a₁ ≠ a₂)
    (h2 : corner a₂ - corner b₂ = corner a₁ - corner b₁) :
    b₂ = b₁ + 1 ∨ b₁ = b₂ + 1 := by
  decide +revert

private lemma square_overlap_edges (a₁ a₂ b₁ b₂ : ZMod 4)
    (hΔ : corner a₁ - corner b₁ ≠ 0)
    (hne : a₁ ≠ a₂)
    (h2 : corner a₂ - corner b₂ = corner a₁ - corner b₁) :
    (a₂ = a₁ + 1 ∨ a₁ = a₂ + 1) ∧ (b₂ = b₁ + 1 ∨ b₁ = b₂ + 1) :=
  ⟨square_overlap_left a₁ a₂ b₁ b₂ hΔ hne h2, square_overlap_right a₁ a₂ b₁ b₂ hΔ hne h2⟩

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (n : ℕ) :
    (e.permCongr σ) ^ n = e.permCongr (σ ^ n) := by
  induction n with
  | zero =>
    apply Equiv.ext
    intro x
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, Equiv.permCongr_mul]

private lemma permCongr_zpow {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (k : ℤ) :
    (e.permCongr σ) ^ k = e.permCongr (σ ^ k) := by
  cases k with
  | ofNat n => simpa using permCongr_pow e σ n
  | negSucc n =>
    simp only [zpow_negSucc, permCongr_pow]
    apply Equiv.ext
    intro x
    apply (e.permCongr (σ ^ (n + 1))).injective
    simp [Equiv.permCongr_apply, Equiv.Perm.inv_def]

private lemma square_overlap_third (a₁ a₂ b₁ b₂ a₃ b₃ : ZMod 4)
    (hΔ : corner a₁ - corner b₁ ≠ 0)
    (hne : a₁ ≠ a₂)
    (h2 : corner a₂ - corner b₂ = corner a₁ - corner b₁)
    (h3 : corner a₃ - corner b₃ = corner a₁ - corner b₁) :
    a₃ = a₁ ∨ a₃ = a₂ := by
  decide +revert

/-- The `5 × 5` toroidal grid graph `C₅ □ C₅`. -/
def gridGraph : SimpleGraph (ZMod 5 × ZMod 5) where
  Adj u v := ∃ d : ZMod 4, u + dirVec d = v
  symm := ⟨by
    rintro u v ⟨d, rfl⟩
    refine ⟨d + 2, ?_⟩
    rw [add_assoc, dirVec_add_opp, add_zero]⟩
  loopless := ⟨by
    rintro u ⟨d, hd⟩
    have h0 : dirVec d = 0 := by
      simpa using congrArg (fun x => x - u) hd
    exact dirVec_ne_zero d h0⟩

instance : DecidableRel gridGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (∃ d : ZMod 4, u + dirVec d = v))

/-- Extract the unique direction of a dart in `gridGraph`. -/
def dartDir (x : gridGraph.Dart) : ZMod 4 :=
  if x.fst + dirVec 0 = x.snd then 0
  else if x.fst + dirVec 1 = x.snd then 1
  else if x.fst + dirVec 2 = x.snd then 2
  else 3

private lemma dartDir_spec (x : gridGraph.Dart) :
    x.fst + dirVec (dartDir x) = x.snd := by
  obtain ⟨⟨u, v⟩, d, hd⟩ := x
  change u + dirVec (dartDir ⟨(u, v), ⟨d, hd⟩⟩) = v
  change u + dirVec d = v at hd
  subst hd
  have hcheck : ∀ d : ZMod 4,
      (if dirVec d = dirVec 0 then (0 : ZMod 4)
       else if dirVec d = dirVec 1 then 1
       else if dirVec d = dirVec 2 then 2
       else 3) = d := by
    decide
  have heq : dartDir ⟨(u, u + dirVec d), ⟨d, rfl⟩⟩ = d := by
    unfold dartDir
    change (if u + dirVec 0 = u + dirVec d then (0 : ZMod 4)
      else if u + dirVec 1 = u + dirVec d then 1
      else if u + dirVec 2 = u + dirVec d then 2
      else 3) = d
    have h0 : (u + dirVec 0 = u + dirVec d) ↔ (dirVec d = dirVec 0) := by
      constructor <;> intro h <;> [exact (add_left_cancel h).symm; rw [h]]
    have h1 : (u + dirVec 1 = u + dirVec d) ↔ (dirVec d = dirVec 1) := by
      constructor <;> intro h <;> [exact (add_left_cancel h).symm; rw [h]]
    have h2 : (u + dirVec 2 = u + dirVec d) ↔ (dirVec d = dirVec 2) := by
      constructor <;> intro h <;> [exact (add_left_cancel h).symm; rw [h]]
    simp only [h0, h1, h2]
    exact hcheck d
  rw [heq]

private lemma dartDir_eq {x : gridGraph.Dart} {d : ZMod 4}
    (h : x.fst + dirVec d = x.snd) : dartDir x = d := by
  apply dirVec_injective
  have h1 := dartDir_spec x
  exact add_left_cancel (h1.trans h.symm)

/-- Construct a dart in `gridGraph` from a vertex and direction. -/
def mkDart (v : ZMod 5 × ZMod 5) (d : ZMod 4) : gridGraph.Dart :=
  ⟨(v, v + dirVec d), ⟨d, rfl⟩⟩

@[simp] lemma mkDart_fst (v : ZMod 5 × ZMod 5) (d : ZMod 4) : (mkDart v d).fst = v := rfl
@[simp] lemma mkDart_snd (v : ZMod 5 × ZMod 5) (d : ZMod 4) :
    (mkDart v d).snd = v + dirVec d := rfl
@[simp] lemma dartDir_mkDart (v : ZMod 5 × ZMod 5) (d : ZMod 4) : dartDir (mkDart v d) = d :=
  dartDir_eq rfl

lemma mkDart_dartDir (x : gridGraph.Dart) : mkDart x.fst (dartDir x) = x := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (dartDir_spec x)

/-- Bijection between `gridGraph.Dart` and `(ZMod 5 × ZMod 5) × ZMod 4`. -/
def dartEquiv : gridGraph.Dart ≃ (ZMod 5 × ZMod 5) × ZMod 4 where
  toFun x := (x.fst, dartDir x)
  invFun p := mkDart p.1 p.2
  left_inv := mkDart_dartDir
  right_inv p := Prod.ext rfl (dartDir_mkDart p.1 p.2)

/-- Counterclockwise rotation at each vertex of `gridGraph`. -/
def nextCoord : Equiv.Perm ((ZMod 5 × ZMod 5) × ZMod 4) where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

private lemma nextCoord_pow (n : ℕ) (v : ZMod 5 × ZMod 5) (d : ZMod 4) :
    (nextCoord ^ n) (v, d) = (v, d + (n : ZMod 4)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [nextCoord, add_assoc]

/-- Standard counterclockwise orientable rotation system on `gridGraph`. -/
def gridRot : CyclicNeighbors gridGraph where
  next := dartEquiv.symm.permCongr nextCoord
  preservesTail x := by
    change (mkDart x.fst (dartDir x + 1)).fst = x.fst
    rfl
  orbitOnTail x y hxy := by
    let k : ℕ := (dartDir y - dartDir x).val
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, permCongr_pow, Equiv.permCongr_apply]
    change mkDart ((nextCoord ^ k) (x.fst, dartDir x)).1
      ((nextCoord ^ k) (x.fst, dartDir x)).2 = y
    rw [nextCoord_pow, hxy]
    have hk : (k : ZMod 4) = dartDir y - dartDir x := ZMod.natCast_zmod_val _
    rw [hk, add_sub_cancel]
    exact mkDart_dartDir y

lemma gridRot_faceStep_mkDart (v : ZMod 5 × ZMod 5) (d : ZMod 4) :
    gridRot.faceStep (mkDart v d) = mkDart (v + dirVec d) (d + 3) := by
  have hsymm : (mkDart v d).symm = mkDart (v + dirVec d) (d + 2) := by
    apply SimpleGraph.Dart.ext
    refine Prod.ext rfl ?_
    change v = v + dirVec d + dirVec (d + 2)
    rw [add_assoc, dirVec_add_opp, add_zero]
  change gridRot.next (mkDart v d).symm = mkDart (v + dirVec d) (d + 3)
  rw [hsymm]
  change mkDart (v + dirVec d) (dartDir (mkDart (v + dirVec d) (d + 2)) + 1) =
    mkDart (v + dirVec d) (d + 3)
  rw [dartDir_mkDart]
  congr 1
  ring

/-- Canonical face coordinate associated with each dart. -/
def faceCoord (x : gridGraph.Dart) : ZMod 5 × ZMod 5 :=
  x.fst + faceOffset (dartDir x)

lemma faceCoord_faceStep (x : gridGraph.Dart) :
    faceCoord (gridRot.faceStep x) = faceCoord x := by
  rw [← mkDart_dartDir x, gridRot_faceStep_mkDart]
  simp only [faceCoord, mkDart_fst, dartDir_mkDart]
  rw [add_assoc, dirVec_add_faceOffset_pred]

private lemma faceStep_mkDart_corner (f : ZMod 5 × ZMod 5) (d : ZMod 4) :
    gridRot.faceStep (mkDart (f + corner d) d) = mkDart (f + corner (d + 3)) (d + 3) := by
  rw [gridRot_faceStep_mkDart, add_assoc, corner_next]

private lemma faceStep_pow_mkDart_corner (n : ℕ) (f : ZMod 5 × ZMod 5) (d : ZMod 4) :
    (gridRot.faceStep ^ n) (mkDart (f + corner d) d) =
      mkDart (f + corner (d + (n : ZMod 4) * 3)) (d + (n : ZMod 4) * 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, faceStep_mkDart_corner]
    have h3 : d + (n : ZMod 4) * 3 + 3 = d + ((n + 1 : ℕ) : ZMod 4) * 3 := by
      push_cast; ring
    rw [h3]

lemma sameCycle_iff_faceCoord_eq (x y : gridGraph.Dart) :
    gridRot.faceStep.SameCycle x y ↔ faceCoord x = faceCoord y := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, faceCoord_faceStep]
      exact ih
    | pred k ih =>
      have hstep : faceCoord ((gridRot.faceStep ^ (-(k : ℤ) - 1)) x) =
          faceCoord (gridRot.faceStep ((gridRot.faceStep ^ (-(k : ℤ) - 1)) x)) :=
        (faceCoord_faceStep _).symm
      rw [hstep, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      have hidx : (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) := by omega
      rw [hidx]
      exact ih
  · intro h
    have hx : x = mkDart (faceCoord x + corner (dartDir x)) (dartDir x) := by
      conv_lhs => rw [← mkDart_dartDir x]
      congr 1
      simp [faceCoord, corner]
    have hy : y = mkDart (faceCoord x + corner (dartDir y)) (dartDir y) := by
      conv_lhs => rw [← mkDart_dartDir y]
      rw [h]
      congr 1
      simp [faceCoord, corner]
    rw [hx, hy]
    let m : ZMod 4 := (dartDir y - dartDir x) * 3
    refine ⟨(m.val : ℤ), ?_⟩
    rw [zpow_natCast, faceStep_pow_mkDart_corner]
    have hm : dartDir x + ((m.val : ℕ) : ZMod 4) * 3 = dartDir y := by
      rw [ZMod.natCast_zmod_val]
      dsimp only [m]
      have h9 : (3 : ZMod 4) * 3 = 1 := by decide
      rw [mul_assoc, h9, mul_one, add_sub_cancel]
    rw [hm]

/-- Bijection between faces of `gridRot` and `ZMod 5 × ZMod 5`. -/
def faceEquiv : gridRot.Face ≃ ZMod 5 × ZMod 5 where
  toFun := Quotient.lift faceCoord (fun x y h => (sameCycle_iff_faceCoord_eq x y).mp h)
  invFun f := Quotient.mk _ (mkDart f 0)
  left_inv q := by
    induction q using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      exact (sameCycle_iff_faceCoord_eq _ _).mpr (by simp [faceCoord, faceOffset])
  right_inv f := by
    simp [faceCoord, faceOffset]

lemma card_face : Nat.card gridRot.Face = 25 := by
  rw [Nat.card_congr faceEquiv, Nat.card_eq_fintype_card]
  decide

lemma degree_eq_four (v : ZMod 5 × ZMod 5) : gridGraph.degree v = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : gridGraph.neighborFinset v =
      Finset.image (fun d : ZMod 4 => v + dirVec d) Finset.univ := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp [gridGraph]
  rw [hset, Finset.card_image_of_injective _ (fun d₁ d₂ h => dirVec_injective (add_left_cancel h))]
  decide

lemma card_edges : gridGraph.edgeFinset.card = 50 := by
  have h := gridGraph.sum_degrees_eq_twice_card_edges
  simp only [degree_eq_four, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  have hcard : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  rw [hcard] at h
  omega

lemma euler_zero : gridRot.eulerCharacteristic = 0 := by
  unfold CyclicNeighbors.eulerCharacteristic
  have hV : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  rw [hV, card_edges, card_face]
  omega

private lemma reachable_east (n : ℕ) (i j : ZMod 5) :
    gridGraph.Reachable (i, j) (i + (n : ZMod 5), j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ⟨0, ?_⟩)
    ext <;> simp [dirVec, add_assoc]

private lemma reachable_north (n : ℕ) (i j : ZMod 5) :
    gridGraph.Reachable (i, j) (i, j + (n : ZMod 5)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ⟨1, ?_⟩)
    ext <;> simp [dirVec, add_assoc]

lemma gridGraph_connected : gridGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  have h1 : gridGraph.Reachable (0, 0) u := by
    have he := reachable_east u.1.val 0 0
    have hn := reachable_north u.2.val u.1 0
    rw [zero_add, ZMod.natCast_zmod_val] at he hn
    exact he.trans hn
  have h2 : gridGraph.Reachable (0, 0) v := by
    have he := reachable_east v.1.val 0 0
    have hn := reachable_north v.2.val v.1 0
    rw [zero_add, ZMod.natCast_zmod_val] at he hn
    exact he.trans hn
  exact h1.symm.trans h2

lemma gridGraph_triangle_free : ¬ HasCycleLength gridGraph 3 := by
  rintro ⟨v, w, _, hlen⟩
  cases w with
  | nil => simp at hlen
  | cons h1 w1 =>
    cases w1 with
    | nil => simp at hlen
    | cons h2 w2 =>
      cases w2 with
      | nil => simp at hlen
      | cons h3 w3 =>
        cases w3 with
        | nil =>
          obtain ⟨d₁, hd₁⟩ := h1
          obtain ⟨d₂, hd₂⟩ := h2
          obtain ⟨d₃, hd₃⟩ := h3
          have hsum : v + (dirVec d₁ + dirVec d₂ + dirVec d₃) = v := by
            rw [← add_assoc, ← add_assoc, hd₁, hd₂, hd₃]
          have hzero : dirVec d₁ + dirVec d₂ + dirVec d₃ = 0 := by
            simpa using congrArg (fun x => x - v) hsum
          exact dirVec_sum3_ne_zero d₁ d₂ d₃ hzero
        | cons _ _ => simp at hlen

private lemma faceHasVertex_iff (d : gridGraph.Dart) (x : ZMod 5 × ZMod 5) :
    gridRot.faceHasVertex d x ↔ ∃ k : ZMod 4, x = faceCoord d + corner k := by
  constructor
  · rintro ⟨e, hsc, rfl⟩
    refine ⟨dartDir e, ?_⟩
    rw [(sameCycle_iff_faceCoord_eq d e).mp hsc]
    simp [faceCoord, corner]
  · rintro ⟨k, rfl⟩
    refine ⟨mkDart (faceCoord d + corner k) k, ?_, rfl⟩
    rw [sameCycle_iff_faceCoord_eq]
    simp [faceCoord, corner]

private lemma faceHasEdge_of_adj_corners (d : gridGraph.Dart) (a₁ a₂ : ZMod 4)
    (hadj : a₂ = a₁ + 1 ∨ a₁ = a₂ + 1) :
    gridRot.faceHasEdge d (faceCoord d + corner a₁) (faceCoord d + corner a₂) := by
  rcases hadj with rfl | rfl
  · refine ⟨mkDart (faceCoord d + corner (a₁ + 1)) (a₁ + 1), ?_, Or.inr ⟨rfl, ?_⟩⟩
    · rw [sameCycle_iff_faceCoord_eq]
      simp [faceCoord, corner]
    · simp only [mkDart_snd, add_assoc]
      congr 1
      have hstep := corner_next (a₁ + 1)
      have h4 : a₁ + 1 + 3 = a₁ := by decide +revert
      rwa [h4] at hstep
  · refine ⟨mkDart (faceCoord d + corner (a₂ + 1)) (a₂ + 1), ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [sameCycle_iff_faceCoord_eq]
      simp [faceCoord, corner]
    · simp only [mkDart_snd, add_assoc]
      congr 1
      have hstep := corner_next (a₂ + 1)
      have h4 : a₂ + 1 + 3 = a₂ := by decide +revert
      rwa [h4] at hstep

lemma gridRot_polyhedral : gridRot.IsPolyhedral := by
  constructor
  · intro d e hsc hfst
    have hfc := (sameCycle_iff_faceCoord_eq d e).mp hsc
    have hoff : faceOffset (dartDir d) = faceOffset (dartDir e) := by
      unfold faceCoord at hfc
      rw [hfst] at hfc
      exact add_left_cancel hfc
    have hdir := faceOffset_injective hoff
    rw [← mkDart_dartDir d, ← mkDart_dartDir e, hfst, hdir]
  · intro d e hnot x y hxy hdx hdy hex hey
    have hfcNe : faceCoord d ≠ faceCoord e :=
      fun h => hnot ((sameCycle_iff_faceCoord_eq d e).mpr h)
    obtain ⟨a₁, rfl⟩ := (faceHasVertex_iff d x).mp hdx
    obtain ⟨a₂, rfl⟩ := (faceHasVertex_iff d y).mp hdy
    obtain ⟨b₁, hxb₁⟩ := (faceHasVertex_iff e _).mp hex
    obtain ⟨b₂, hyb₂⟩ := (faceHasVertex_iff e _).mp hey
    have hne : a₁ ≠ a₂ := fun h => hxy (by rw [h])
    have hΔ1 : corner a₁ - corner b₁ = faceCoord e - faceCoord d := by
      have := congrArg (fun p => p - faceCoord d - corner b₁) hxb₁
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hΔ2 : corner a₂ - corner b₂ = faceCoord e - faceCoord d := by
      have := congrArg (fun p => p - faceCoord d - corner b₂) hyb₂
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hΔne : corner a₁ - corner b₁ ≠ 0 := by
      rw [hΔ1]
      exact sub_ne_zero.mpr hfcNe.symm
    obtain ⟨ha, hb⟩ := square_overlap_edges a₁ a₂ b₁ b₂ hΔne hne (hΔ2.trans hΔ1.symm)
    refine ⟨faceHasEdge_of_adj_corners d a₁ a₂ ha, ?_, ?_⟩
    · rw [hxb₁, hyb₂]
      exact faceHasEdge_of_adj_corners e b₁ b₂ hb
    · intro z hdz hez
      obtain ⟨a₃, rfl⟩ := (faceHasVertex_iff d z).mp hdz
      obtain ⟨b₃, hzb₃⟩ := (faceHasVertex_iff e _).mp hez
      have hΔ3 : corner a₃ - corner b₃ = faceCoord e - faceCoord d := by
        have := congrArg (fun p => p - faceCoord d - corner b₃) hzb₃
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rcases square_overlap_third a₁ a₂ b₁ b₂ a₃ b₃ hΔne hne
          (hΔ2.trans hΔ1.symm) (hΔ3.trans hΔ1.symm) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Explicit equivalence `ZMod 5 × ZMod 5 ≃ Fin 25` via `finProdFinEquiv`. -/
def gridEquivFin25 : ZMod 5 × ZMod 5 ≃ Fin 25 :=
  finProdFinEquiv (m := 5) (n := 5)

/-- Transport `gridGraph` to `Fin 25` via `finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25`. -/
def torusGraph : SimpleGraph (Fin 25) :=
  SimpleGraph.comap gridEquivFin25.symm gridGraph

instance : DecidableRel torusGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (gridGraph.Adj (gridEquivFin25.symm u) (gridEquivFin25.symm v)))

/-- Graph isomorphism `gridGraph ≃g torusGraph`. -/
def torusIso : gridGraph ≃g torusGraph where
  toEquiv := gridEquivFin25
  map_rel_iff' := by
    intro a b
    simp [torusGraph]

/-- Induced equivalence on darts `gridGraph.Dart ≃ torusGraph.Dart`. -/
def torusDartEquiv : gridGraph.Dart ≃ torusGraph.Dart where
  toFun d := ⟨(torusIso d.fst, torusIso d.snd), torusIso.map_rel_iff.mpr d.adj⟩
  invFun d := ⟨(torusIso.symm d.fst, torusIso.symm d.snd), torusIso.symm.map_rel_iff.mpr d.adj⟩
  left_inv d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (torusIso.symm_apply_apply _) (torusIso.symm_apply_apply _)
  right_inv d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (torusIso.apply_symm_apply _) (torusIso.apply_symm_apply _)

@[simp] lemma torusDartEquiv_fst (d : gridGraph.Dart) :
    (torusDartEquiv d).fst = torusIso d.fst := rfl
@[simp] lemma torusDartEquiv_snd (d : gridGraph.Dart) :
    (torusDartEquiv d).snd = torusIso d.snd := rfl
@[simp] lemma torusDartEquiv_symm_fst (d : torusGraph.Dart) :
    (torusDartEquiv.symm d).fst = torusIso.symm d.fst := rfl
@[simp] lemma torusDartEquiv_symm_snd (d : torusGraph.Dart) :
    (torusDartEquiv.symm d).snd = torusIso.symm d.snd := rfl

/-- Transported rotation system on `torusGraph`. -/
def torusRot : CyclicNeighbors torusGraph where
  next := torusDartEquiv.permCongr gridRot.next
  preservesTail d := by
    change torusIso (gridRot.next (torusDartEquiv.symm d)).fst = d.fst
    rw [gridRot.preservesTail, torusDartEquiv_symm_fst, torusIso.apply_symm_apply]
  orbitOnTail d e hde := by
    have hfst : (torusDartEquiv.symm d).fst = (torusDartEquiv.symm e).fst := by
      simp [hde]
    obtain ⟨k, hk⟩ := gridRot.orbitOnTail _ _ hfst
    refine ⟨k, ?_⟩
    rw [permCongr_zpow, Equiv.permCongr_apply, hk, Equiv.apply_symm_apply]

private lemma torusRot_faceStep :
    torusRot.faceStep = torusDartEquiv.permCongr gridRot.faceStep := by
  apply Equiv.ext
  intro d
  change torusDartEquiv (gridRot.next (torusDartEquiv.symm d.symm)) =
    torusDartEquiv (gridRot.next (torusDartEquiv.symm d).symm)
  congr 2

private lemma torusRot_sameCycle_iff (d e : torusGraph.Dart) :
    torusRot.faceStep.SameCycle d e ↔
      gridRot.faceStep.SameCycle (torusDartEquiv.symm d) (torusDartEquiv.symm e) := by
  rw [torusRot_faceStep]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [permCongr_zpow, Equiv.permCongr_apply] at hk
    exact torusDartEquiv.injective (by simpa using hk)
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [permCongr_zpow, Equiv.permCongr_apply, hk, Equiv.apply_symm_apply]

private def torusFaceEquiv : torusRot.Face ≃ gridRot.Face where
  toFun := Quotient.lift (fun d => Quotient.mk _ (torusDartEquiv.symm d))
    (fun d e h => Quotient.sound ((torusRot_sameCycle_iff d e).mp h))
  invFun := Quotient.lift (fun d => Quotient.mk _ (torusDartEquiv d))
    (fun d e (h : gridRot.faceStep.SameCycle d e) =>
      Quotient.sound ((torusRot_sameCycle_iff _ _).mpr (by simpa only [Equiv.symm_apply_apply] using h)))
  left_inv q := by
    induction q using Quotient.ind with
    | _ d =>
      change Quotient.mk _ (torusDartEquiv (torusDartEquiv.symm d)) = Quotient.mk _ d
      rw [Equiv.apply_symm_apply]
  right_inv q := by
    induction q using Quotient.ind with
    | _ d =>
      change Quotient.mk _ (torusDartEquiv.symm (torusDartEquiv d)) = Quotient.mk _ d
      rw [Equiv.symm_apply_apply]

private lemma torusRot_euler_zero : torusRot.eulerCharacteristic = 0 := by
  unfold CyclicNeighbors.eulerCharacteristic
  have hV : Fintype.card (Fin 25) = Fintype.card (ZMod 5 × ZMod 5) :=
    Fintype.card_congr torusIso.symm.toEquiv
  have hF : Nat.card torusRot.Face = Nat.card gridRot.Face :=
    Nat.card_congr torusFaceEquiv
  have hE : torusGraph.edgeFinset.card = gridGraph.edgeFinset.card := by
    have h1 := torusGraph.sum_degrees_eq_twice_card_edges
    have h2 := gridGraph.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 25, torusGraph.degree v =
        ∑ u : ZMod 5 × ZMod 5, gridGraph.degree u := by
      refine Fintype.sum_equiv torusIso.symm.toEquiv _ _ fun v => ?_
      exact (torusIso.symm.degree_eq v).symm
    omega
  rw [hV, hE, hF]
  exact euler_zero

private lemma torusRot_faceHasVertex_iff (d : torusGraph.Dart) (x : Fin 25) :
    torusRot.faceHasVertex d x ↔
      gridRot.faceHasVertex (torusDartEquiv.symm d) (torusIso.symm x) := by
  constructor
  · rintro ⟨e, hsc, rfl⟩
    exact ⟨torusDartEquiv.symm e, (torusRot_sameCycle_iff d e).mp hsc, rfl⟩
  · rintro ⟨e, hsc, hx⟩
    refine ⟨torusDartEquiv e, (torusRot_sameCycle_iff _ _).mpr (by simpa using hsc), ?_⟩
    have h' := congrArg torusIso hx
    simpa using h'

private lemma torusRot_faceHasEdge_iff (d : torusGraph.Dart) (x y : Fin 25) :
    torusRot.faceHasEdge d x y ↔
      gridRot.faceHasEdge (torusDartEquiv.symm d) (torusIso.symm x) (torusIso.symm y) := by
  constructor
  · rintro ⟨e, hsc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨torusDartEquiv.symm e, (torusRot_sameCycle_iff d e).mp hsc, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨torusDartEquiv.symm e, (torusRot_sameCycle_iff d e).mp hsc, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨e, hsc, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · refine ⟨torusDartEquiv e, (torusRot_sameCycle_iff _ _).mpr (by simpa using hsc),
        Or.inl ⟨?_, ?_⟩⟩
      · simpa using congrArg torusIso hx
      · simpa using congrArg torusIso hy
    · refine ⟨torusDartEquiv e, (torusRot_sameCycle_iff _ _).mpr (by simpa using hsc),
        Or.inr ⟨?_, ?_⟩⟩
      · simpa using congrArg torusIso hy
      · simpa using congrArg torusIso hx

private lemma torusRot_polyhedral : torusRot.IsPolyhedral := by
  constructor
  · intro d e hsc hfst
    have hfst' : (torusDartEquiv.symm d).fst = (torusDartEquiv.symm e).fst := by
      simp [hfst]
    have heq := gridRot_polyhedral.1 _ _ ((torusRot_sameCycle_iff d e).mp hsc) hfst'
    exact torusDartEquiv.symm.injective heq
  · intro d e hnot x y hxy hdx hdy hex hey
    have hnot' : ¬ gridRot.faceStep.SameCycle (torusDartEquiv.symm d) (torusDartEquiv.symm e) :=
      fun h => hnot ((torusRot_sameCycle_iff d e).mpr h)
    have hxy' : torusIso.symm x ≠ torusIso.symm y := fun h => hxy (torusIso.symm.injective h)
    obtain ⟨hed, hee, huniq⟩ := gridRot_polyhedral.2 _ _ hnot' _ _ hxy'
      ((torusRot_faceHasVertex_iff d x).mp hdx)
      ((torusRot_faceHasVertex_iff d y).mp hdy)
      ((torusRot_faceHasVertex_iff e x).mp hex)
      ((torusRot_faceHasVertex_iff e y).mp hey)
    refine ⟨(torusRot_faceHasEdge_iff d x y).mpr hed,
      (torusRot_faceHasEdge_iff e x y).mpr hee, ?_⟩
    intro z hdz hez
    rcases huniq (torusIso.symm z)
        ((torusRot_faceHasVertex_iff d z).mp hdz)
        ((torusRot_faceHasVertex_iff e z).mp hez) with hz | hz
    · exact Or.inl (torusIso.symm.injective hz)
    · exact Or.inr (torusIso.symm.injective hz)

end TorusWitness

/-- Pure-kernel non-vacuity witness via the 25-vertex 4-regular torus grid `C₅ □ C₅`. -/
theorem toroidal_polyhedral_nonvacuous_proof :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      0 < n ∧ G.Connected ∧ (∀ v, 3 ≤ G.degree v) ∧ ¬ HasCycleLength G 3 ∧
      ∃ R : CyclicNeighbors G, R.eulerCharacteristic = 0 ∧ R.IsPolyhedral := by
  refine ⟨25, TorusWitness.torusGraph, inferInstance, by decide, ?_, ?_, ?_,
    TorusWitness.torusRot, TorusWitness.torusRot_euler_zero, TorusWitness.torusRot_polyhedral⟩
  · refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨w⟩ := TorusWitness.gridGraph_connected
      (TorusWitness.torusIso.symm u) (TorusWitness.torusIso.symm v)
    have hw := w.map TorusWitness.torusIso.toHom
    simpa using SimpleGraph.Walk.reachable hw
  · intro v
    have hdeg := TorusWitness.torusIso.symm.degree_eq v
    have h4 := TorusWitness.degree_eq_four (TorusWitness.torusIso.symm v)
    omega
  · rintro ⟨v, w, hcyc, hlen⟩
    refine TorusWitness.gridGraph_triangle_free ⟨TorusWitness.torusIso.symm v,
      w.map TorusWitness.torusIso.symm.toHom, ?_, by simpa using hlen⟩
    exact hcyc.map TorusWitness.torusIso.symm.injective

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
