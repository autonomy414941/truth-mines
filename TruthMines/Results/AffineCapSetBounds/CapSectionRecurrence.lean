module

public import TruthMines.Results.AffineCapSetBounds.NoncentralSubstitutionRecords
public import TruthMines.Results.AffineCapSetBounds.SimultaneousSubstitution

/-!
# A recurrence for ternary caps with a distinguished section

The state at dimension `d` consists of a cap in dimension `d + 1` and its last
coordinate-one section in dimension `d`. Substitution by the 7-dimensional
Calderbank–Fishburn triple increases both dimensions by six. Applying the same
linear forms simultaneously to three compatible layers gives starting states
with large sections and large total size.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.Simultaneous

/-- A cap of size `a` with a specified section of size `b`. -/
def HasSection (d a b : ℕ) : Prop :=
  ∃ S : Finset (TernarySpace (d + 1)), IsCapSet S ∧ S.card = a ∧
    (S.filter fun x => x (Fin.last d) = 1).card = b

variable {d a b : ℕ}

theorem HasSection.step (h : HasSection d a b) :
    HasSection (d + 6) (64 * a + 108 * b) (32 * a + 48 * b) := by
  obtain ⟨S, hS, hcard, hsec⟩ := h
  exact exists_subst7_with_topOne rfl (Fin.last (d + 6)) rfl hS (Fin.last d)
    hcard hsec rfl rfl

/-- Both components satisfy the same second-order recurrence with coefficients 112 and 384. -/
def sizes (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, b)
  | k + 1 =>
    let p := sizes a b k
    (64 * p.1 + 108 * p.2, 32 * p.1 + 48 * p.2)

theorem sizes_recurrence (a b k : ℕ) :
    sizes a b (k + 2) =
      (112 * (sizes a b (k + 1)).1 + 384 * (sizes a b k).1,
       112 * (sizes a b (k + 1)).2 + 384 * (sizes a b k).2) := by
  simp only [sizes]
  exact Prod.ext (by ring) (by ring)

theorem HasSection.iterate (h : HasSection d a b) (k : ℕ) :
    HasSection (d + 6 * k) (sizes a b k).1 (sizes a b k).2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.step

def HasCap (n s : ℕ) : Prop :=
  ∃ S : Finset (TernarySpace n), IsCapSet S ∧ S.card = s

theorem HasSection.whole (h : HasSection d a b) : HasCap (d + 1) a := by
  obtain ⟨S, hS, hcard, _⟩ := h
  exact ⟨S, hS, hcard⟩

theorem HasSection.slice (h : HasSection d a b) : HasCap d b := by
  obtain ⟨S, hS, _, hsec⟩ := h
  let f : TernarySpace (d + 1) → ZMod 3 × TernarySpace d :=
    fun x => (x (Fin.last d), (Fin.last d).removeNth x)
  have hf : IsAffineSplit f := by
    have heq : f = unitCoordSplit (Fin.last d) 0 0 := by
      funext x
      simp [f, unitCoordSplit]
    rw [heq]
    exact unitCoordSplit_isAffineSplit _ _ _
  refine ⟨splitProjFiber S f 1, ?_, (card_splitProjFiber S hf.injective 1).trans hsec⟩
  intro u hu v hv w hw hs
  simp only [splitProjFiber, splitFiber, Finset.mem_image, Finset.mem_filter] at hu hv hw
  obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := hu
  obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := hv
  obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := hw
  have ht := hf.reflect_zero_sum x y z (by rw [hx', hy', hz']; exact zmod3_add_self_three 1) hs
  obtain ⟨rfl, rfl⟩ := hS x hx y hy z hz ht
  exact ⟨rfl, rfl⟩

/-- Use the same ordered basis for all three layers. The first three affine
hyperplanes meet each of the two Hill caps in eight common points. -/
def hillRows : List (TernarySpace 6) :=
  [![1, 1, 1, 1, 1, 1],
   ![1, 1, 1, 2, 2, 1],
   ![1, 2, 1, 2, 2, 2],
   ![2, 2, 1, 1, 1, 1],
   ![2, 2, 1, 2, 1, 2],
   ![2, 2, 2, 2, 1, 1]]

theorem hillRows_separate : Separates hillRows := by
  have check : all6 (fun c => c == 0 || hillRows.any (fun r => form r (decode6 c) != 0)) =
      true := by decide +kernel
  intro x hx
  have h := (all6_eq_true_iff _).mp check (encode6 x)
  simp only [decode6_encode6, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    bne_iff_ne] at h
  rcases h with h | ⟨r, hr, hne⟩
  · rw [← decode6_encode6 x, h]
    funext i
    fin_cases i <;> rfl
  · exact (hne (hx r hr)).elim

/-- Count points hitting exactly 0, 1, 2 or 3 of the first three hyperplanes. -/
def hitProfile (S : Finset (TernarySpace 6)) : List ℕ :=
  (List.range 4).map fun i =>
    (S.filter fun x => ((hillRows.take 3).filter fun a => form a x == 1).length = i).card

theorem hill_hit_profile :
    hitProfile hillCap = [23, 51, 30, 8] ∧ hitProfile hillCompCap = [23, 51, 30, 8] := by
  rw [hillCap, hillCompCap, hillSparseSet, hillCompSparseSet, evenCubeSet,
    union_lift6, union_lift6]
  simp only [hitProfile, lift6, Finset.filter_map, Finset.card_map]
  decide +kernel

/-- For our three layers the sum uses at most 112 source points per layer. -/
def mass (k : ℕ) (p : Fin 729 → Bool) : ℕ :=
  ((collect6 p).map (fun c => weight hillRows k (decode6 c))).sum

lemma card_expanded_layer (k : ℕ) (p : Fin 729 → Bool) :
    (expand hillRows k (lift6 p)).card = mass k p := by
  rw [expand_card hillRows_separate, lift6, Finset.sum_map]
  rfl

/-- Simultaneous substitution followed by the three-layer construction. -/
theorem hill_layers (k : ℕ) :
    HasSection (width hillRows k)
      (mass k (fun c => predHillSparse c || predEvenCube c) + mass k predAxis6 +
       mass k (fun c => predHillCompSparse c || predEvenCube c))
      (mass k (fun c => predHillSparse c || predEvenCube c)) := by
  let F := expand hillRows k
  have h₁ : (F hillCap).card = mass k (fun c => predHillSparse c || predEvenCube c) := by
    rw [hillCap, hillSparseSet, evenCubeSet, union_lift6]
    exact card_expanded_layer k _
  have h₂ : (F hillCompCap).card =
      mass k (fun c => predHillCompSparse c || predEvenCube c) := by
    rw [hillCompCap, hillCompSparseSet, evenCubeSet, union_lift6]
    exact card_expanded_layer k _
  have h₀ : (F axisCap6).card = mass k predAxis6 := card_expanded_layer k _
  refine ⟨threeLayerSet (F hillCap) (F axisCap6) (F hillCompCap), ?_, ?_, ?_⟩
  · exact threeLayerCap_isCapSet (expand_cap hillRows_separate k hillCap_isCapSet)
      (expand_cap hillRows_separate k axisCap6_isCapSet)
      (expand_cap hillRows_separate k hillCompCap_isCapSet)
      (expand_avoid hillRows_separate k hill_comp_axis_avoid_zero_sum)
  · rw [card_threeLayerSet, h₁, h₀, h₂]
  · exact (card_filter_topLayer_one _ _ _).trans h₁

private theorem of_masses {k x y z : ℕ}
    (hw : width hillRows k = d)
    (hx : mass k (fun c => predHillSparse c || predEvenCube c) = x)
    (hy : mass k (fun c => predHillCompSparse c || predEvenCube c) = y)
    (hz : mass k predAxis6 = z) :
    HasSection d (x + z + y) x := by
  rw [← hw, ← hx, ← hy, ← hz]
  exact hill_layers k

theorem calderbank_section : HasSection 6 236 112 :=
  ⟨calderbankFishburnCap, calderbankFishburnCap_isCapSet,
    card_calderbankFishburnCap, card_calderbankFishburnCap_topOne⟩

theorem holden_section : HasSection 8 1104 512 :=
  ⟨holdenCap9, holdenCap9_isCapSet, card_holdenCap9, card_holdenCap9_topOne⟩

theorem single_section : HasSection 11 12160 5744 :=
  of_masses (k := 1) (x := 5744) (y := 5744) (z := 672)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem double_section : HasSection 16 628736 294400 :=
  of_masses (k := 2) (x := 294400) (y := 294400) (z := 39936)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem triple_section : HasSection 21 32579584 15171584 :=
  of_masses (k := 3) (x := 15171584) (y := 15171584) (z := 2236416)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem quadruple_section : HasSection 26 1686634496 789839872 :=
  of_masses (k := 4) (x := 789839872) (y := 777453568) (z := 119341056)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem quintuple_section : HasSection 31 88333090816 41384148992 :=
  of_masses (k := 5) (x := 41384148992) (y := 39968571392) (z := 6980370432)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

end TruthMines.Results.AffineCapSetBounds.Simultaneous
