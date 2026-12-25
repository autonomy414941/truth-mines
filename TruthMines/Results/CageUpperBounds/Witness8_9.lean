module

public import TruthMines.Results.CageUpperBounds.FrobCayley
public import TruthMines.Results.CageUpperBounds.GirthBridge

/-!
# Explicit `34,453`-Vertex Connected `8`-Regular Graph of Girth `9` (`n(8, 9) ≤ 34,453`)

Constructs and certifies in Lean 4 (`0 sorry`, `0 native_decide`) an explicit connected
`8`-regular simple Cayley graph on the Frobenius group `FrobElem` (`C_263 ⋊ C_131`, order
`263 * 131 = 34,453`) of exact girth `9`, establishing the improved upper bound

`n(8, 9) ≤ 34,453`,

which reduces the prior best bound `n(8, 9) ≤ 38,645` (implied via Sauer's strict girth
monotonicity by Quantavane's `38,646`-vertex `(8, 10)`-graph) by `4,192` vertices and S. Taghiyev's
dedicated `38,871`-vertex `(8, 9)`-graph (Leaps in Bounds) by `4,418` vertices (and lies `4,763`
vertices below the split Cayley generalized hexagon `H(7)` order `n(8, 12) = 39,216`, or `4,760`
below its Sauer monotonicity bound `39,213`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CageUpperBounds

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

/-! ### Pure-`ℕ` Arithmetic Mirror of `FrobElem` -/

theorem toNat_one : (1 : FrobElem).toNat = 0 := by
  unfold FrobElem.toNat
  simp

theorem toNat_ofNat {n : ℕ} (hn : n < 34453) : (FrobElem.ofNat n).toNat = n := by
  have hx : n / 131 < 263 := by omega
  have hy : n % 131 < 131 := by omega
  unfold FrobElem.ofNat FrobElem.toNat
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  omega

/-- Fast `ℕ`-encoded group multiplication matching `FrobElem` multiplication under `toNat`. -/
def fastMul (a b : ℕ) : ℕ :=
  ((a / 131 + fastPow2 (a % 131) * (b / 131)) % 263) * 131 + (a % 131 + b % 131) % 131

theorem toNat_mul_eq_fastMul (g h : FrobElem) :
    (g * h).toNat = fastMul g.toNat h.toNat := by
  have hgy : g.y.val < 131 := ZMod.val_lt g.y
  have hhy : h.y.val < 131 := ZMod.val_lt h.y
  have hgx_div : g.toNat / 131 = g.x.val := by
    unfold FrobElem.toNat; omega
  have hgy_mod : g.toNat % 131 = g.y.val := by
    unfold FrobElem.toNat; omega
  have hhx_div : h.toNat / 131 = h.x.val := by
    unfold FrobElem.toNat; omega
  have hhy_mod : h.toNat % 131 = h.y.val := by
    unfold FrobElem.toNat; omega
  unfold fastMul
  rw [hgx_div, hgy_mod, hhx_div, hhy_mod, ← FrobElem.rPow_val g.y]
  unfold FrobElem.toNat
  simp only [FrobElem.mul_x, FrobElem.mul_y, ZMod.val_add, ZMod.val_mul]
  have hmod : (g.x.val + (FrobElem.rPow g.y).val * h.x.val % 263) % 263 =
      (g.x.val + (FrobElem.rPow g.y).val * h.x.val) % 263 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod]

theorem inv_eq_of_fastMul_zero {g h : FrobElem} (hmul : fastMul g.toNat h.toNat = 0) :
    g⁻¹ = h := by
  have h1 : (g * h).toNat = (1 : FrobElem).toNat := by
    rw [toNat_mul_eq_fastMul, hmul, toNat_one]
  have hgh : g * h = 1 := FrobElem.toNat_injective h1
  calc
    g⁻¹ = g⁻¹ * (g * h) := by rw [hgh, mul_one]
    _ = h := inv_mul_cancel_left g h

/-! ### Generating Set and Witness Cayley Graph -/

/-- The `8` symmetric generator codes in `0 .. 34,452` (`x * 131 + y`). -/
def genCodes : List ℕ :=
  [22277, 1565, 9632, 27048, 20777, 4506, 6097, 29797]

/-- O(1) inverse code table on the `8` generators in `genCodes`. -/
def fastInvGen : ℕ → ℕ
  | 22277 => 1565
  | 1565 => 22277
  | 9632 => 27048
  | 27048 => 9632
  | 20777 => 4506
  | 4506 => 20777
  | 6097 => 29797
  | 29797 => 6097
  | _ => 0

private theorem genCodes_lt : ∀ c ∈ genCodes, c < 34453 := by decide

private theorem genCodes_nodup : genCodes.Nodup := by decide

private theorem zero_not_mem_genCodes : 0 ∉ genCodes := by decide

private theorem genCodes_inv_spec :
    ∀ c ∈ genCodes,
      fastInvGen c ∈ genCodes ∧ fastInvGen c < 34453 ∧ fastMul c (fastInvGen c) = 0 := by
  decide

/-- The `8`-element symmetric generating list in `FrobElem`. -/
def genS : List FrobElem :=
  genCodes.map FrobElem.ofNat

theorem genS_map_toNat : genS.map FrobElem.toNat = genCodes := by
  unfold genS
  rw [List.map_map]
  conv_rhs => rw [← List.map_id genCodes]
  apply List.map_congr_left
  intro c hc
  exact toNat_ofNat (genCodes_lt c hc)

theorem genS_nodup : genS.Nodup :=
  List.Nodup.of_map FrobElem.toNat (by rw [genS_map_toNat]; exact genCodes_nodup)

theorem genS_one_not_mem : (1 : FrobElem) ∉ genS := by
  intro h
  have hm : (1 : FrobElem).toNat ∈ genS.map FrobElem.toNat := List.mem_map_of_mem h
  rw [toNat_one, genS_map_toNat] at hm
  exact zero_not_mem_genCodes hm

private theorem ofNat_inv_eq_of_mem {c : ℕ} (hc : c ∈ genCodes) :
    (FrobElem.ofNat c)⁻¹ = FrobElem.ofNat (fastInvGen c) := by
  obtain ⟨_, hlt_inv, hmul⟩ := genCodes_inv_spec c hc
  apply inv_eq_of_fastMul_zero
  rwa [toNat_ofNat (genCodes_lt c hc), toNat_ofNat hlt_inv]

theorem genS_symm : ∀ s ∈ genS, s⁻¹ ∈ genS := by
  intro s hs
  unfold genS at hs ⊢
  rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
  rw [ofNat_inv_eq_of_mem hc]
  exact List.mem_map_of_mem (genCodes_inv_spec c hc).1

theorem genS_inv_toNat : ∀ s ∈ genS, s⁻¹.toNat = fastInvGen s.toNat := by
  intro s hs
  unfold genS at hs
  rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
  rw [ofNat_inv_eq_of_mem hc, toNat_ofNat (genCodes_lt c hc),
    toNat_ofNat (genCodes_inv_spec c hc).2.1]

/-- The `34,453`-vertex witness simple graph `Cayley(C_263 ⋊ C_131, genS)`. -/
abbrev witnessGraph : SimpleGraph FrobElem :=
  cayleyGraph genS genS_one_not_mem genS_symm

theorem witnessGraph_isRegular : witnessGraph.IsRegularOfDegree 8 := by
  have hlen : genS.length = 8 := rfl
  exact hlen ▸ cayleyGraph_isRegular genS genS_one_not_mem genS_symm genS_nodup

/-! ### Algebraic Proof of Connectivity -/

private theorem inv_189_mod_263 : (231 : ZMod 263) * 189 = 1 := by
  have h1 : (231 : ZMod 263) * 189 = ((231 * 189 : ℕ) : ZMod 263) := by norm_num
  rw [h1, ← ZMod.natCast_mod (231 * 189) 263]
  norm_num

private theorem inv_7_mod_131 : (75 : ZMod 131) * (FrobElem.ofNat 22277).y = 1 := by
  unfold FrobElem.ofNat
  dsimp only
  have h7 : (22277 % 131 : ℕ) = 7 := by decide
  rw [h7]
  have h1 : (75 : ZMod 131) * ((7 : ℕ) : ZMod 131) = ((75 * 7 : ℕ) : ZMod 131) := by norm_num
  rw [h1, ← ZMod.natCast_mod (75 * 7) 131]
  norm_num

private theorem comm_s0_s2_eq :
    FrobElem.ofNat 22277 * FrobElem.ofNat 9632 *
      (FrobElem.ofNat 22277)⁻¹ * (FrobElem.ofNat 9632)⁻¹ =
    ⟨(189 : ZMod 263), 0⟩ := by
  apply FrobElem.toNat_injective
  have hc0 : (22277 : ℕ) ∈ genCodes := by decide
  have hc2 : (9632 : ℕ) ∈ genCodes := by decide
  rw [ofNat_inv_eq_of_mem hc0, ofNat_inv_eq_of_mem hc2]
  simp only [toNat_mul_eq_fastMul, fastInvGen]
  rw [toNat_ofNat (by decide), toNat_ofNat (by decide),
    toNat_ofNat (by decide), toNat_ofNat (by decide)]
  have hfast : fastMul (fastMul (fastMul 22277 9632) 1565) 27048 = 24759 := by decide
  have hrhs : (⟨(189 : ZMod 263), 0⟩ : FrobElem).toNat = 24759 := by
    unfold FrobElem.toNat
    dsimp only
    have hv : ((189 : ZMod 263)).val = 189 := by
      change ((189 : ℕ) : ZMod 263).val = 189
      rw [ZMod.val_natCast]
    simp [hv]
  rw [hfast, hrhs]

theorem witnessGraph_connected : witnessGraph.Connected := by
  apply cayley_connected_of_forall_reachable
  intro g
  let s₀ : FrobElem := FrobElem.ofNat 22277
  let s₂ : FrobElem := FrobElem.ofNat 9632
  have hs₀_mem : s₀ ∈ genS := List.mem_map_of_mem (by decide : (22277 : ℕ) ∈ genCodes)
  have hs₂_mem : s₂ ∈ genS := List.mem_map_of_mem (by decide : (9632 : ℕ) ∈ genCodes)
  have hrs₀ : witnessGraph.Reachable 1 s₀ :=
    cayley_reachable_one_of_mem genS genS_one_not_mem genS_symm hs₀_mem
  have hrs₂ : witnessGraph.Reachable 1 s₂ :=
    cayley_reachable_one_of_mem genS genS_one_not_mem genS_symm hs₂_mem
  let c : FrobElem := s₀ * s₂ * s₀⁻¹ * s₂⁻¹
  have hrc : witnessGraph.Reachable 1 c := by
    apply cayley_reachable_mul
    · apply cayley_reachable_mul
      · exact cayley_reachable_mul _ _ _ hrs₀ hrs₂
      · exact cayley_reachable_inv _ _ _ hrs₀
    · exact cayley_reachable_inv _ _ _ hrs₂
  have hc_val : c = ⟨(189 : ZMod 263), 0⟩ := comm_s0_s2_eq
  let m : ℕ := ((75 : ZMod 131) * g.y).val
  have hrm : witnessGraph.Reachable 1 (s₀ ^ m) :=
    cayley_reachable_pow _ _ _ hrs₀ m
  have hm_y : (s₀ ^ m).y = g.y := by
    rw [FrobElem.pow_y]
    have hcast : (m : ZMod 131) = (75 : ZMod 131) * g.y := ZMod.natCast_zmod_val _
    rw [hcast]
    calc
      (75 : ZMod 131) * g.y * s₀.y = g.y * ((75 : ZMod 131) * s₀.y) := by ring
      _ = g.y * 1 := by rw [inv_7_mod_131]
      _ = g.y := mul_one _
  let dx : ZMod 263 := g.x - (s₀ ^ m).x
  let k : ℕ := ((231 : ZMod 263) * dx).val
  have hrk : witnessGraph.Reachable 1 (c ^ k) :=
    cayley_reachable_pow _ _ _ hrc k
  have hk_val : c ^ k = ⟨dx, 0⟩ := by
    rw [hc_val, FrobElem.pure_x_pow]
    ext
    · simp only
      have hcast : (k : ZMod 263) = (231 : ZMod 263) * dx := ZMod.natCast_zmod_val _
      rw [hcast]
      calc
        (231 : ZMod 263) * dx * 189 = dx * ((231 : ZMod 263) * 189) := by ring
        _ = dx * 1 := by rw [inv_189_mod_263]
        _ = dx := mul_one _
    · rfl
  have hprod : c ^ k * s₀ ^ m = g := by
    rw [hk_val]
    ext
    · simp [dx]
    · simp [hm_y]
  rw [← hprod]
  exact cayley_reachable_mul _ _ _ hrk hrm

/-! ### Fast Pure-Kernel Non-Backtracking Word Certification -/

/-- Strict `Nat` forcing primitive: reduces `n` to a flat `nat_lit` via kernel `Nat.add` before
passing it to `f`, while remaining definitionally equal (`rfl`) to `f n`. -/
def forceNatK {α : Type} (d : α) (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (Nat.add n (nat_lit 1)) d f

/-- State summary `(head?.map toNat, prod.toNat)` of a non-backtracking word. -/
def wordState (L : List FrobElem) : Option ℕ × ℕ :=
  (L.head?.map FrobElem.toNat, L.prod.toNat)

/-- Fast `ℕ`-state generator for non-backtracking words of exact length `k`, strictly forcing each
intermediate product to a flat `nat_lit` once at creation time. -/
def fastNBStates : ℕ → List (Option ℕ × ℕ)
  | 0 => [(none, 0)]
  | k + 1 =>
      (fastNBStates k).flatMap fun st =>
        (genCodes.filter fun c =>
          match st.1 with
          | none => true
          | some c₂ => Bool.not (Nat.beq c₂ (fastInvGen c))).map fun c =>
            forceNatK (none, 0) (fastMul c st.2) fun p => (some c, p)

private theorem bne_toNat_iff (a b : FrobElem) :
    (a != b) = Bool.not (Nat.beq a.toNat b.toNat) := by
  by_cases h : a = b
  · subst h
    simp [Nat.beq_refl]
  · have hne : a.toNat ≠ b.toNat := fun heq => h (FrobElem.toNat_injective heq)
    rw [bne_iff_ne.mpr h]
    cases hbeq : Nat.beq a.toNat b.toNat
    · rfl
    · exfalso
      exact hne (Nat.eq_of_beq_eq_true hbeq)

private theorem filter_map_step (L : List FrobElem) :
    ((genS.filter fun s =>
        match L with
        | [] => true
        | s₂ :: _ => s₂ != s⁻¹).map (wordState ∘ fun s => s :: L)) =
      ((genCodes.filter fun c =>
        match (wordState L).1 with
        | none => true
        | some c₂ => Bool.not (Nat.beq c₂ (fastInvGen c))).map fun c =>
          forceNatK (none, 0) (fastMul c (wordState L).2) fun p => (some c, p)) := by
  rw [← genS_map_toNat, List.filter_map, List.map_map]
  have hfilt :
      genS.filter (fun s =>
          match L with
          | [] => true
          | s₂ :: _ => s₂ != s⁻¹) =
        genS.filter ((fun c =>
          match (wordState L).1 with
          | none => true
          | some c₂ => Bool.not (Nat.beq c₂ (fastInvGen c))) ∘ FrobElem.toNat) := by
    apply List.filter_congr
    intro s hs
    cases L with
    | nil => rfl
    | cons s₂ tl =>
        simp only [Function.comp_apply, wordState, List.head?_cons, Option.map_some]
        rw [bne_toNat_iff s₂ s⁻¹, genS_inv_toNat s hs]
  rw [hfilt]
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, wordState, List.head?_cons, Option.map_some, List.prod_cons,
    toNat_mul_eq_fastMul]
  rfl

theorem map_wordState_nbWordsExact (k : ℕ) :
    (nbWordsExact genS k).map wordState = fastNBStates k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [nbWordsExact, fastNBStates, List.map_flatMap, List.map_map]
      rw [← ih, List.flatMap_map]
      apply List.flatMap_congr
      intro L _
      cases L with
      | nil => exact filter_map_step []
      | cons s₂ tl => exact filter_map_step (s₂ :: tl)

/-- Fast list of `3,201` `ℕ`-encoded group products of all non-backtracking words of length `≤ 4`. -/
def fastNBProdsUpTo4 : List ℕ :=
  ((List.range 5).flatMap fastNBStates).map Prod.snd

theorem nbWordsUpTo4_map_prod_toNat :
    (nbWordsUpTo genS 4).map (fun L => FrobElem.toNat L.prod) = fastNBProdsUpTo4 := by
  have hcomp : (fun L : List FrobElem => FrobElem.toNat L.prod) = Prod.snd ∘ wordState := rfl
  rw [hcomp, ← List.map_map]
  unfold nbWordsUpTo fastNBProdsUpTo4
  apply congrArg (List.map Prod.snd)
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  exact map_wordState_nbWordsExact k

theorem fastNBProdsUpTo4_sorted_inc :
    isStrictlyIncBool (fuelMergeSort 13 4096 fastNBProdsUpTo4) = true := by
  decide +kernel

theorem witnessGraph_nine_le_egirth : (9 : ℕ∞) ≤ witnessGraph.egirth := by
  have hnd : ((nbWordsUpTo genS 4).map (fun L => FrobElem.toNat L.prod)).Nodup := by
    rw [nbWordsUpTo4_map_prod_toNat]
    exact nodup_of_fuelMergeSort 13 4096 fastNBProdsUpTo4 fastNBProdsUpTo4_sorted_inc
  exact le_egirth_of_nbWords_nodup genS genS_one_not_mem genS_symm FrobElem.toNat 4 hnd

/-! ### Explicit Simple `9`-Cycle Witness and Exact Girth `9` -/

/-- `ℕ` codes of the `9` steps of an explicit simple `9`-cycle from `1`. -/
def witnessCycle9Codes : List ℕ :=
  [22277, 22277, 22277, 9632, 29797, 27048, 29797, 4506, 9632]

/-- Explicit closed `9`-step cycle in `witnessGraph` starting and ending at `1`. -/
def witnessCycle9Steps : List FrobElem :=
  witnessCycle9Codes.map FrobElem.ofNat

/-- Fast `ℕ`-encoded list product matching `(L.prod).toNat`. -/
def fastProd : List ℕ → ℕ
  | [] => 0
  | c :: cs => fastMul c (fastProd cs)

private theorem toNat_list_prod :
    ∀ (L : List FrobElem), L.prod.toNat = fastProd (L.map FrobElem.toNat)
  | [] => toNat_one
  | s :: tl => by
      simp only [List.prod_cons, List.map_cons, fastProd, toNat_mul_eq_fastMul]
      rw [toNat_list_prod tl]

/-- Fast `ℕ`-encoded vertex support matching `(reconSupport u L).map toNat`. -/
def fastReconSupport : ℕ → List ℕ → List ℕ
  | u, [] => [u]
  | u, c :: cs => u :: fastReconSupport (fastMul u c) cs

private theorem map_toNat_reconSupport :
    ∀ (u : FrobElem) (L : List FrobElem),
      (reconSupport u L).map FrobElem.toNat = fastReconSupport u.toNat (L.map FrobElem.toNat)
  | u, [] => rfl
  | u, s :: tl => by
      simp only [reconSupport, List.map_cons, fastReconSupport, ← toNat_mul_eq_fastMul]
      rw [map_toNat_reconSupport (u * s) tl]

private theorem witnessCycle9Codes_sub : ∀ c ∈ witnessCycle9Codes, c ∈ genCodes := by decide

private theorem witnessCycle9Steps_map_toNat :
    witnessCycle9Steps.map FrobElem.toNat = witnessCycle9Codes := by
  unfold witnessCycle9Steps
  rw [List.map_map]
  conv_rhs => rw [← List.map_id witnessCycle9Codes]
  apply List.map_congr_left
  intro c hc
  exact toNat_ofNat (genCodes_lt c (witnessCycle9Codes_sub c hc))

theorem witnessGraph_egirth_and_girth :
    witnessGraph.egirth = 9 ∧ witnessGraph.girth = 9 := by
  refine egirth_eq_and_girth_eq_of_cycleSteps genS genS_one_not_mem genS_symm 9 (by omega)
    witnessGraph_nine_le_egirth witnessCycle9Steps ?_ rfl ?_ ?_
  · intro s hs
    rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
    exact List.mem_map_of_mem (witnessCycle9Codes_sub c hc)
  · apply FrobElem.toNat_injective
    rw [toNat_list_prod, witnessCycle9Steps_map_toNat, toNat_one]
    decide
  · apply List.Nodup.of_map FrobElem.toNat
    have htail_map (l : List FrobElem) :
        l.tail.map FrobElem.toNat = (l.map FrobElem.toNat).tail := by
      cases l <;> rfl
    rw [htail_map, map_toNat_reconSupport, toNat_one, witnessCycle9Steps_map_toNat]
    decide

theorem witnessGraph_girth : witnessGraph.girth = 9 :=
  witnessGraph_egirth_and_girth.2

theorem witnessGraph_isRegularGirth : IsRegularGirthGraph witnessGraph 8 9 :=
  ⟨witnessGraph_connected, witnessGraph_isRegular, witnessGraph_girth⟩

/-- Machine-checked upper bound `n(8, 9) ≤ 34,453`. -/
theorem cageOrder_8_9_le_34453 : CageOrderUpperBound 8 9 34453 := by
  refine ⟨FrobElem, inferInstance, inferInstance, witnessGraph, inferInstance, ?_,
    witnessGraph_isRegularGirth⟩
  rw [FrobElem.card_eq]

end TruthMines.Results.CageUpperBounds
