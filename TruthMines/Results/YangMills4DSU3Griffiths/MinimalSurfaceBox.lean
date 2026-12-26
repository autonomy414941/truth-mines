module

public import TruthMines.Results.YangMills4DSU3Griffiths.TraceReductionCert

/-!
# Finite-Box `ℤ₃` Minimal-Surface Uniqueness Proof from the Certified `D = 12` Packing & `𝔽₃` RREF

Connects the kernel-reduced Boolean certificates in `MinimalSurfaceCert` to exact `ZMod 3` chain
algebra inside `B_{4,4}`, proving `box_minimal_z3_surface_unique`: every `ZMod 3` 2-chain supported
on `isValidPlaqAddr` whose boundary cancels `cFluxGrid` has support size `≥ 56`, with equality
`= 56` uniquely at `sigmaGrid`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.YangMills4DSU3Griffiths

open Finset
open scoped BigOperators

/-! ## Section 1: `F3 ≃ ZMod 3`, `BoxAddr` Decidable Equality, and `Grid5` Lookup Lemmas -/

/-- Exact ring-element map `F3 → ZMod 3`. -/
def F3.toZMod : F3 → ZMod 3
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2

/-- Inverse map `ZMod 3 → F3`. -/
def F3.ofZMod (x : ZMod 3) : F3 :=
  match x.val with
  | 0 => .z0
  | 1 => .z1
  | _ => .z2

theorem F3.beq_iff_eq (a b : F3) : F3.beq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [F3.beq]

theorem F3.add_z0 (a : F3) : F3.add a .z0 = a := by
  cases a <;> rfl

theorem F3.sub_z0 (a : F3) : F3.sub a .z0 = a := by
  cases a <;> rfl

theorem F3.toZMod_ofZMod (x : ZMod 3) : (F3.ofZMod x).toZMod = x := by
  fin_cases x <;> rfl

theorem F3.toZMod_add (a b : F3) : (F3.add a b).toZMod = a.toZMod + b.toZMod := by
  cases a <;> cases b <;> decide

theorem F3.toZMod_sub (a b : F3) : (F3.sub a b).toZMod = a.toZMod - b.toZMod := by
  cases a <;> cases b <;> decide

theorem F3.toZMod_mul (a b : F3) : (F3.mul a b).toZMod = a.toZMod * b.toZMod := by
  cases a <;> cases b <;> decide

theorem F3.isNz_iff (a : F3) : F3.isNz a = true ↔ a.toZMod ≠ 0 := by
  cases a <;> decide

theorem BoxAddr.beq_iff_eq (a b : BoxAddr) : BoxAddr.beq a b = true ↔ a = b := by
  rcases a with ⟨x0, x1, x2, x3, s⟩
  rcases b with ⟨y0, y1, y2, y3, t⟩
  simp [BoxAddr.beq, Nat.beq_eq, and_assoc]

theorem BoxAddr.beq_self (a : BoxAddr) : BoxAddr.beq a a = true :=
  (BoxAddr.beq_iff_eq a a).mpr rfl

instance instDecidableEqBoxAddr : DecidableEq BoxAddr := fun a b =>
  if h : BoxAddr.beq a b = true then
    isTrue ((BoxAddr.beq_iff_eq a b).mp h)
  else
    isFalse (fun hab => h ((BoxAddr.beq_iff_eq a b).mpr hab))

theorem listNodupB_iff_nodup : ∀ (xs : List BoxAddr), listNodupB xs = true ↔ xs.Nodup
  | [] => by simp [listNodupB]
  | x :: xs => by
    simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      BoxAddr.beq_iff_eq, List.nodup_cons, listNodupB_iff_nodup xs]
    constructor
    · rintro ⟨hnot, hnd⟩
      exact ⟨fun hx => hnot x hx rfl, hnd⟩
    · rintro ⟨hmem, hnd⟩
      exact ⟨fun y hy hxy => hmem (hxy.symm ▸ hy), hnd⟩

/-- Coordinate validity bound `< 8` for `T8` / `Grid5` exact addressing. -/
def BoxAddr.inT8 (a : BoxAddr) : Prop :=
  a.x0 < 8 ∧ a.x1 < 8 ∧ a.x2 < 8 ∧ a.x3 < 8 ∧ a.s < 8

private theorem T8.get_rep {α : Type} (x : α) (k : ℕ) :
    T8.get (T8.rep x) k = x := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

private theorem T8.get_mod_eq {α : Type} (t : T8 α) {k : ℕ} (hk : k < 8) (f : α → α) :
    T8.get (T8.mod t k f) k = f (T8.get t k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

private theorem T8.get_mod_ne {α : Type} (t : T8 α) {k j : ℕ} (hk : k < 8) (hj : j < 8)
    (hne : j ≠ k) (f : α → α) :
    T8.get (T8.mod t k f) j = T8.get t j := by
  match k, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => rfl
  | _ + 8, _ => omega
  | _, _ + 8 => omega

private theorem T8.get_zipWith {α : Type} (op : α → α → α) (a b : T8 α) (k : ℕ) :
    T8.get (T8.zipWith op a b) k = op (T8.get a k) (T8.get b k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

private theorem T8.allIdx_true {α : Type} {n : ℕ} {p : ℕ → α → Bool} {t : T8 α}
    (h : T8.allIdx n p t = true) {k : ℕ} (hk : k < n) (hk8 : k < 8) :
    p k (T8.get t k) = true := by
  unfold T8.allIdx at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  match k with
  | 0 => exact h0.resolve_left (by omega)
  | 1 => exact h1.resolve_left (by omega)
  | 2 => exact h2.resolve_left (by omega)
  | 3 => exact h3.resolve_left (by omega)
  | 4 => exact h4.resolve_left (by omega)
  | 5 => exact h5.resolve_left (by omega)
  | 6 => exact h6.resolve_left (by omega)
  | 7 => exact h7.resolve_left (by omega)
  | _ + 8 => omega

theorem Grid5.get_rep {α : Type} (x : α) (a : BoxAddr) :
    Grid5.get (Grid5.rep x) a = x := by
  simp [Grid5.get, Grid5.rep, T8.get_rep]

theorem Grid5.get_mod_eq {α : Type} (g : Grid5 α) {a : BoxAddr} (ha : a.inT8) (f : α → α) :
    Grid5.get (Grid5.mod a f g) a = f (Grid5.get g a) := by
  rcases ha with ⟨h0, h1, h2, h3, hs⟩
  simp [Grid5.get, Grid5.mod, T8.get_mod_eq _ h0, T8.get_mod_eq _ h1,
    T8.get_mod_eq _ h2, T8.get_mod_eq _ h3, T8.get_mod_eq _ hs]

theorem Grid5.get_mod_ne {α : Type} (g : Grid5 α) {a b : BoxAddr}
    (ha : a.inT8) (hb : b.inT8) (hne : b ≠ a) (f : α → α) :
    Grid5.get (Grid5.mod a f g) b = Grid5.get g b := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, has⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hbs⟩
  unfold Grid5.get Grid5.mod
  by_cases h0 : b.x0 = a.x0
  · rw [h0, T8.get_mod_eq _ ha0]
    by_cases h1 : b.x1 = a.x1
    · rw [h1, T8.get_mod_eq _ ha1]
      by_cases h2 : b.x2 = a.x2
      · rw [h2, T8.get_mod_eq _ ha2]
        by_cases h3 : b.x3 = a.x3
        · rw [h3, T8.get_mod_eq _ ha3]
          have hs_ne : b.s ≠ a.s := by
            intro hs_eq
            apply hne
            cases a; cases b
            dsimp at h0 h1 h2 h3 hs_eq
            subst h0 h1 h2 h3 hs_eq; rfl
          rw [T8.get_mod_ne _ has hbs hs_ne]
        · rw [T8.get_mod_ne _ ha3 hb3 h3]
      · rw [T8.get_mod_ne _ ha2 hb2 h2]
    · rw [T8.get_mod_ne _ ha1 hb1 h1]
  · rw [T8.get_mod_ne _ ha0 hb0 h0]

theorem Grid5.get_zipWith {α : Type} (op : α → α → α) (g1 g2 : Grid5 α) (a : BoxAddr) :
    Grid5.get (Grid5.zipWith op g1 g2) a = op (Grid5.get g1 a) (Grid5.get g2 a) := by
  simp [Grid5.get, Grid5.zipWith, T8.get_zipWith]

theorem Grid5.allBox_true {α : Type} {ns : ℕ} (hns : ns ≤ 8)
    {p : BoxAddr → α → Bool} {g : Grid5 α} (h : Grid5.allBox ns p g = true)
    {a : BoxAddr} (hx0 : a.x0 < 5) (hx1 : a.x1 < 7) (hx2 : a.x2 < 3) (hx3 : a.x3 < 3)
    (hs : a.s < ns) :
    p a (Grid5.get g a) = true := by
  rcases a with ⟨x0, x1, x2, x3, s⟩
  dsimp at hx0 hx1 hx2 hx3 hs
  unfold Grid5.allBox at h
  have h1 := T8.allIdx_true h hx0 (by omega)
  have h2 := T8.allIdx_true h1 hx1 (by omega)
  have h3 := T8.allIdx_true h2 hx2 (by omega)
  have h4 := T8.allIdx_true h3 hx3 (by omega)
  exact T8.allIdx_true h4 hs (by omega)

theorem isValidLinkAddr_bounds {ea : BoxAddr} (h : isValidLinkAddr ea = true) :
    ea.x0 < 5 ∧ ea.x1 < 7 ∧ ea.x2 < 3 ∧ ea.x3 < 3 ∧ ea.s < 4 ∧
      ea.coord ea.s + 1 ≤ boxMaxNat ea.s := by
  unfold isValidLinkAddr at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hs⟩, hc⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, hc⟩

theorem isValidPlaqAddr_bounds {pa : BoxAddr} (h : isValidPlaqAddr pa = true) :
    pa.x0 < 5 ∧ pa.x1 < 7 ∧ pa.x2 < 3 ∧ pa.x3 < 3 ∧ pa.s < 6 ∧
      pa.coord (planeDirs pa.s).1 + 1 ≤ boxMaxNat (planeDirs pa.s).1 ∧
      pa.coord (planeDirs pa.s).2 + 1 ≤ boxMaxNat (planeDirs pa.s).2 := by
  unfold isValidPlaqAddr at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hs⟩, hm⟩, hn⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, hm, hn⟩

theorem isValidPlaqAddr_inT8 {pa : BoxAddr} (h : isValidPlaqAddr pa = true) : pa.inT8 := by
  rcases isValidPlaqAddr_bounds h with ⟨h0, h1, h2, h3, hs, _, _⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## Section 2: Finite-Box `ℤ₃` Chain Algebra and Uniqueness of `Σ_4^(3)` -/

/-- Explicit enumeration of all 1,890 candidate `BoxAddr` plaquette slots (`5 × 7 × 3 × 3 × 6`). -/
def allBoxCandPlaqs : List BoxAddr :=
  [0, 1, 2, 3, 4].flatMap fun x0 =>
    [0, 1, 2, 3, 4, 5, 6].flatMap fun x1 =>
      [0, 1, 2].flatMap fun x2 =>
        [0, 1, 2].flatMap fun x3 =>
          [0, 1, 2, 3, 4, 5].map fun s => ⟨x0, x1, x2, x3, s⟩

/-- The 1,052 valid box plaquette addresses in `B_{4,4}`. -/
def validPlaqsList : List BoxAddr :=
  allBoxCandPlaqs.filter isValidPlaqAddr

/-- Finite set of all 1,052 valid box plaquette addresses in `B_{4,4}`. -/
def validPlaqFinset : Finset BoxAddr :=
  validPlaqsList.toFinset

theorem mem_allBoxCandPlaqs_iff (pa : BoxAddr) :
    pa ∈ allBoxCandPlaqs ↔
      pa.x0 < 5 ∧ pa.x1 < 7 ∧ pa.x2 < 3 ∧ pa.x3 < 3 ∧ pa.s < 6 := by
  rcases pa with ⟨x0, x1, x2, x3, s⟩
  simp only [allBoxCandPlaqs, List.mem_flatMap, List.mem_map, BoxAddr.mk.injEq]
  constructor
  · rintro ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, as, has, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha0 ha1 ha2 ha3 has
    omega
  · rintro ⟨h0, h1, h2, h3, hs⟩
    refine ⟨x0, ?_, x1, ?_, x2, ?_, x3, ?_, s, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

theorem mem_validPlaqsList_iff (pa : BoxAddr) :
    pa ∈ validPlaqsList ↔ isValidPlaqAddr pa = true := by
  simp only [validPlaqsList, List.mem_filter, mem_allBoxCandPlaqs_iff]
  constructor
  · exact And.right
  · intro h
    rcases isValidPlaqAddr_bounds h with ⟨h0, h1, h2, h3, hs, _, _⟩
    exact ⟨⟨h0, h1, h2, h3, hs⟩, h⟩

theorem mem_validPlaqFinset_iff (pa : BoxAddr) :
    pa ∈ validPlaqFinset ↔ isValidPlaqAddr pa = true := by
  rw [validPlaqFinset, List.mem_toFinset, mem_validPlaqsList_iff]

/-- `ZMod 3` box boundary operator `∂_box S (ea)`. -/
def boxBdryZ (S : BoxAddr → ZMod 3) (ea : BoxAddr) : ZMod 3 :=
  ((linkIncidentPlaqs ea).map fun pc => pc.2.toZMod * S pc.1).sum

/-- `ZMod 3` box 2-chain `Σ_4^(3)`. -/
def sigmaBoxZ (pa : BoxAddr) : ZMod 3 :=
  (Grid5.get sigmaGrid pa).toZMod

/-- `ZMod 3` box 1-chain `C_4^(3)`. -/
def cFluxBoxZ (ea : BoxAddr) : ZMod 3 :=
  (Grid5.get cFluxGrid ea).toZMod

private theorem foldl_f3_add_toZMod {α : Type} (xs : List α) (f : α → F3) (init : F3) :
    (xs.foldl (fun acc x => F3.add acc (f x)) init).toZMod =
      init.toZMod + (xs.map fun x => (f x).toZMod).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, F3.toZMod_add]
    ring

private theorem foldr_f3_add_toZMod (xs : List F3) :
    (xs.foldr F3.add .z0).toZMod = (xs.map F3.toZMod).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [List.foldr_cons, F3.toZMod_add, ih]

theorem boxBdryOnGrid_toZMod (G : Grid5 F3) (ea : BoxAddr) :
    (boxBdryOnGrid G ea).toZMod = boxBdryZ (fun pa => (Grid5.get G pa).toZMod) ea := by
  unfold boxBdryOnGrid boxBdryZ
  rw [foldl_f3_add_toZMod]
  simp only [F3.toZMod, zero_add]
  apply congrArg List.sum
  refine List.map_congr_left fun pc _ => F3.toZMod_mul pc.2 (Grid5.get G pc.1)

theorem cFluxBoxZ_add_boxBdryZ_sigma {ea : BoxAddr} (hea : isValidLinkAddr ea = true) :
    cFluxBoxZ ea + boxBdryZ sigmaBoxZ ea = 0 := by
  rcases isValidLinkAddr_bounds hea with ⟨h0, h1, h2, h3, hs, _⟩
  have hchk := Grid5.allBox_true (by decide : 4 ≤ 8) cert_boundary_sigma_cancels_loop
    h0 h1 h2 h3 hs
  simp only [hea, Bool.not_true, Bool.false_or] at hchk
  have heq := (F3.beq_iff_eq _ _).mp hchk
  have hz := congrArg F3.toZMod heq
  rw [F3.toZMod_add, boxBdryOnGrid_toZMod] at hz
  exact hz

/-! ### Packing Regrouping & Capacity Bounds -/

private theorem ins_eval_eq (S : BoxAddr → ZMod 3) (p : BoxAddr) (c : F3) :
    ∀ (acc : List (BoxAddr × F3)),
      (((cochainCobPlaqs.collect.ins p c acc).map fun qv => qv.2.toZMod * S qv.1).sum) =
        c.toZMod * S p + ((acc.map fun qv => qv.2.toZMod * S qv.1).sum)
  | [] => by simp [cochainCobPlaqs.collect.ins]
  | (q, v) :: tl => by
    dsimp [cochainCobPlaqs.collect.ins]
    by_cases h : BoxAddr.beq p q = true
    · have hpq : p = q := (BoxAddr.beq_iff_eq p q).mp h
      subst hpq
      simp only [h, ↓reduceIte, List.map_cons, List.sum_cons, F3.toZMod_add]
      ring
    · have hfalse : BoxAddr.beq p q = false := Bool.eq_false_iff.mpr h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        ins_eval_eq S p c tl]
      ring

private theorem ins_nodup (p : BoxAddr) (c : F3) :
    ∀ {acc : List (BoxAddr × F3)}, (acc.map Prod.fst).Nodup →
      ((cochainCobPlaqs.collect.ins p c acc).map Prod.fst).Nodup
  | [], _ => by simp [cochainCobPlaqs.collect.ins]
  | (q, v) :: tl, hnd => by
    dsimp [cochainCobPlaqs.collect.ins]
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases h : BoxAddr.beq p q = true
    · simp [h, hnd.1, hnd.2]
    · have hfalse : BoxAddr.beq p q = false := Bool.eq_false_iff.mpr h
      have hpq : q ≠ p := fun heq => h ((BoxAddr.beq_iff_eq p q).mpr heq.symm)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ins_nodup p c hnd.2⟩
      intro hmem
      have hsub : ∀ x ∈ (cochainCobPlaqs.collect.ins p c tl).map Prod.fst,
          x = p ∨ x ∈ tl.map Prod.fst := by
        clear hnd h hfalse hpq hmem
        induction tl with
        | nil => simp [cochainCobPlaqs.collect.ins]
        | cons r rs ih =>
          intro x hx
          dsimp [cochainCobPlaqs.collect.ins] at hx
          split_ifs at hx
          · simp only [List.map_cons, List.mem_cons] at hx ⊢
            exact hx.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr h2))
          · simp only [List.map_cons, List.mem_cons] at hx ⊢
            rcases hx with rfl | hx'
            · exact Or.inr (Or.inl rfl)
            · exact (ih x hx').elim Or.inl (fun h2 => Or.inr (Or.inr h2))
      rcases hsub q hmem with hqp | hqtl
      · exact hpq hqp
      · exact hnd.1 hqtl

private theorem collect_eval_and_nodup (S : BoxAddr → ZMod 3) :
    ∀ (raw acc : List (BoxAddr × F3)), (acc.map Prod.fst).Nodup →
      (((cochainCobPlaqs.collect raw acc).map fun qv => qv.2.toZMod * S qv.1).sum =
        ((raw.map fun qv => qv.2.toZMod * S qv.1).sum) +
          ((acc.map fun qv => qv.2.toZMod * S qv.1).sum)) ∧
      ((cochainCobPlaqs.collect raw acc).map Prod.fst).Nodup
  | [], acc, hnd => by simp [cochainCobPlaqs.collect, hnd]
  | (p, c) :: rest, acc, hnd => by
    dsimp [cochainCobPlaqs.collect]
    obtain ⟨heval, hnd'⟩ := collect_eval_and_nodup S rest
      (cochainCobPlaqs.collect.ins p c acc) (ins_nodup p c hnd)
    refine ⟨?_, hnd'⟩
    rw [heval, ins_eval_eq, List.map_cons, List.sum_cons]
    ring

private theorem cochainCobPlaqs_exists_nonzero (S : BoxAddr → ZMod 3) (eas : List BoxAddr)
    (hsum : ((eas.map (boxBdryZ S)).sum) ≠ 0) :
    (cochainCobPlaqs eas).Nodup ∧ ∃ pa ∈ cochainCobPlaqs eas, S pa ≠ 0 := by
  unfold cochainCobPlaqs
  obtain ⟨heval, hnd⟩ := collect_eval_and_nodup S (eas.flatMap linkIncidentPlaqs) []
    List.nodup_nil
  simp only [List.map_nil, List.sum_nil, add_zero] at heval
  have hraw : ((eas.flatMap linkIncidentPlaqs).map fun qv => qv.2.toZMod * S qv.1).sum =
      (eas.map (boxBdryZ S)).sum := by
    clear heval hnd hsum
    induction eas with
    | nil => rfl
    | cons e es ih =>
      simp [List.flatMap_cons, List.map_append, List.sum_append, ih, boxBdryZ]
  rw [hraw] at heval
  set col := cochainCobPlaqs.collect (eas.flatMap linkIncidentPlaqs) []
  have hnd_filt : (col.filterMap fun pv => if F3.isNz pv.2 then some pv.1 else none).Nodup := by
    have h1 : (col.filterMap fun pv => if F3.isNz pv.2 then some pv.1 else none) =
        (col.filter fun pv => F3.isNz pv.2).map Prod.fst := by
      induction col with
      | nil => rfl
      | cons pv tl ih =>
        cases hnz : F3.isNz pv.2 <;> simp [hnz, ih]
    rw [h1]
    exact ((List.filter_sublist (l := col)).map Prod.fst).nodup hnd
  refine ⟨hnd_filt, ?_⟩
  by_contra hnone
  simp only [not_exists, not_and, Classical.not_not] at hnone
  apply hsum
  rw [← heval]
  have hzero : ∀ qv ∈ col, qv.2.toZMod * S qv.1 = 0 := by
    intro ⟨q, v⟩ hqv
    by_cases hnz : F3.isNz v = true
    · have hmem : q ∈ col.filterMap fun pv => if F3.isNz pv.2 then some pv.1 else none := by
        rw [List.mem_filterMap]
        exact ⟨(q, v), hqv, by simp [hnz]⟩
      rw [hnone q hmem, mul_zero]
    · have hv0 : v.toZMod = 0 := by
        cases v <;> simp [F3.isNz, F3.toZMod] at hnz ⊢
      rw [hv0, zero_mul]
  exact List.sum_eq_zero fun x hx => by
    rcases List.mem_map.mp hx with ⟨qv, hqv, rfl⟩
    exact hzero qv hqv

private theorem linkIncidentPlaqs_inT8 {ea : BoxAddr} (hea : isValidLinkAddr ea = true) :
    ∀ pc ∈ linkIncidentPlaqs ea, pc.1.inT8 := by
  rcases isValidLinkAddr_bounds hea with ⟨h0, h1, h2, h3, _, _⟩
  intro pc hpc
  unfold linkIncidentPlaqs at hpc
  rw [List.mem_flatMap] at hpc
  rcases hpc with ⟨ν, hν, hmem⟩
  have hpk : (encodePlane ea.s ν).1 < 6 := by
    unfold encodePlane; split <;> omega
  rw [List.mem_append] at hmem
  rcases hmem with hfwd | hbwd
  · split_ifs at hfwd
    · simp only [List.mem_singleton] at hfwd
      subst hfwd
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · simp at hfwd
  · split_ifs at hbwd
    · simp only [List.mem_singleton] at hbwd
      subst hbwd
      unfold BoxAddr.unShift
      split <;>
        exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · simp at hbwd

private theorem cochainCobPlaqs_inT8 {eas : List BoxAddr}
    (heas : ∀ ea ∈ eas, isValidLinkAddr ea = true) :
    ∀ pa ∈ cochainCobPlaqs eas, pa.inT8 := by
  unfold cochainCobPlaqs
  have hraw : ∀ pc ∈ eas.flatMap linkIncidentPlaqs, pc.1.inT8 := by
    intro pc hpc
    rw [List.mem_flatMap] at hpc
    rcases hpc with ⟨ea, hea, hinc⟩
    exact linkIncidentPlaqs_inT8 (heas ea hea) pc hinc
  have hins : ∀ (p : BoxAddr) (c : F3) (acc : List (BoxAddr × F3)),
      p.inT8 → (∀ qv ∈ acc, qv.1.inT8) →
      ∀ qv ∈ cochainCobPlaqs.collect.ins p c acc, qv.1.inT8 := by
    intro p c acc hp hacc
    induction acc with
    | nil =>
      intro qv hqv; simp only [cochainCobPlaqs.collect.ins, List.mem_singleton] at hqv
      subst hqv; exact hp
    | cons hd tl ih =>
      intro qv hqv
      dsimp [cochainCobPlaqs.collect.ins] at hqv
      split_ifs at hqv
      · simp only [List.mem_cons] at hqv
        rcases hqv with rfl | htl
        · exact hacc hd List.mem_cons_self
        · exact hacc qv (List.mem_cons_of_mem _ htl)
      · simp only [List.mem_cons] at hqv
        rcases hqv with rfl | htl
        · exact hacc hd List.mem_cons_self
        · exact ih (fun x hx => hacc x (List.mem_cons_of_mem _ hx)) qv htl
  have hcol : ∀ (raw acc : List (BoxAddr × F3)),
      (∀ pc ∈ raw, pc.1.inT8) → (∀ qv ∈ acc, qv.1.inT8) →
      ∀ qv ∈ cochainCobPlaqs.collect raw acc, qv.1.inT8 := by
    intro raw
    induction raw with
    | nil => intro acc _ hacc; exact hacc
    | cons hd tl ih =>
      intro acc hraw' hacc
      exact ih _ (fun x hx => hraw' x (List.mem_cons_of_mem _ hx))
        (hins hd.1 hd.2 acc (hraw' hd List.mem_cons_self) hacc)
  intro pa hpa
  rw [List.mem_filterMap] at hpa
  rcases hpa with ⟨⟨q, v⟩, hqv, hsome⟩
  dsimp at hsome
  split_ifs at hsome
  simp only [Option.some.injEq] at hsome
  subst hsome
  exact hcol _ [] hraw (by simp) (q, v) hqv

private theorem foldl_mod_add_of_nodup (w : ℕ) :
    ∀ (ps : List BoxAddr) (g : Grid5 ℕ),
      ps.Nodup → (∀ p ∈ ps, p.inT8) →
      ∀ {pa : BoxAddr}, pa.inT8 →
        Grid5.get (ps.foldl (fun acc p => Grid5.mod p (· + w) acc) g) pa =
          Grid5.get g pa + if pa ∈ ps then w else 0
  | [], g, _, _, _, _ => by simp
  | p :: ps, g, hnd, hin, pa, hpa => by
    rw [List.nodup_cons] at hnd
    have hp8 : p.inT8 := hin p List.mem_cons_self
    have hps8 : ∀ q ∈ ps, q.inT8 := fun q hq => hin q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, foldl_mod_add_of_nodup w ps _ hnd.2 hps8 hpa]
    by_cases hpa_p : pa = p
    · subst hpa_p
      rw [Grid5.get_mod_eq g hp8]
      simp [hnd.1]
    · rw [Grid5.get_mod_ne g hp8 hpa hpa_p]
      simp [hpa_p]

private theorem pairAddGrids_get (pa : BoxAddr) :
    ∀ (gs : List (Grid5 ℕ)),
      ((pairAddGrids gs).map (fun g => Grid5.get g pa)).sum =
        (gs.map (fun g => Grid5.get g pa)).sum
  | [] => rfl
  | [_] => by simp [pairAddGrids]
  | g1 :: g2 :: rest => by
    simp only [pairAddGrids, List.map_cons, List.sum_cons, Grid5.get_zipWith,
      pairAddGrids_get pa rest]
    ring

private theorem pairAddGrids_length :
    ∀ (gs : List (Grid5 ℕ)), (pairAddGrids gs).length = (gs.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairAddGrids]
  | _ :: _ :: rest => by
    simp only [pairAddGrids, List.length_cons, pairAddGrids_length rest]
    omega

private theorem treeSumGrids_get (pa : BoxAddr) :
    ∀ (fuel : ℕ) (gs : List (Grid5 ℕ)), gs.length ≤ 2 ^ fuel →
      Grid5.get (treeSumGrids fuel gs) pa = (gs.map (fun g => Grid5.get g pa)).sum
  | 0, [], _ => by simp [treeSumGrids, Grid5.get_rep]
  | 0, [g], _ => by simp [treeSumGrids]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | _ + 1, [], _ => by simp [treeSumGrids, Grid5.get_rep]
  | _ + 1, [g], _ => by simp [treeSumGrids]
  | fuel + 1, g1 :: g2 :: rest, hlen => by
    change Grid5.get (treeSumGrids fuel (pairAddGrids (g1 :: g2 :: rest))) pa = _
    have hlen' : (pairAddGrids (g1 :: g2 :: rest)).length ≤ 2 ^ fuel := by
      rw [pairAddGrids_length]
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    rw [treeSumGrids_get pa fuel _ hlen', pairAddGrids_get]

private theorem all_packingCochains_valid :
    (∀ ce ∈ packingCochains176,
      (∀ ea ∈ ce.2, isValidLinkAddr ea = true) ∧
      ((ce.2.map (boxBdryZ sigmaBoxZ)).sum ≠ 0)) ∧
    (packingCochains176.map Prod.fst).sum = 672 := by
  have hc := cert_packing_cochains_valid_and_nonzero
  simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hsum⟩
  have hchunk : ∀ ch, checkPackingChunk ch = true →
      ∀ ce ∈ ch, (∀ ea ∈ ce.2, isValidLinkAddr ea = true) ∧
        ((ce.2.map (boxBdryZ sigmaBoxZ)).sum ≠ 0) := by
    intro ch hch ce hce
    unfold checkPackingChunk at hch
    rw [List.all_eq_true] at hch
    have h1' := hch ce hce
    simp only [Bool.and_eq_true, List.all_eq_true] at h1'
    refine ⟨h1'.1.1, ?_⟩
    have hnz := (F3.isNz_iff _).mp h1'.2
    rw [foldr_f3_add_toZMod, List.map_map] at hnz
    have hmap : List.map (F3.toZMod ∘ boxBdryOnGrid sigmaGrid) ce.2 =
        List.map (boxBdryZ sigmaBoxZ) ce.2 :=
      List.map_congr_left fun ea _ => boxBdryOnGrid_toZMod sigmaGrid ea
    rw [← hmap]
    exact hnz
  refine ⟨?_, ?_⟩
  · intro ce hce
    unfold packingCochains176 at hce
    simp only [List.mem_append] at hce
    rcases hce with ((((((m0 | m1) | m2) | m3) | m4) | m5) | m6) | m7
    · exact hchunk _ h0 ce m0
    · exact hchunk _ h1 ce m1
    · exact hchunk _ h2 ce m2
    · exact hchunk _ h3 ce m3
    · exact hchunk _ h4 ce m4
    · exact hchunk _ h5 ce m5
    · exact hchunk _ h6 ce m6
    · exact hchunk _ h7 ce m7
  · unfold packingCochains176
    simp only [List.map_append, List.sum_append]
    exact hsum

/-! ### RREF Adjointness & Kernel Elimination on `tightPlaqAddrs100` -/

/-- Pre-expanded flat list of `(pa, lc * inc)` pairs for an RREF dual row `row`. -/
def rrefFlatPairsF3 (row : List (BoxAddr × F3)) : List (BoxAddr × F3) :=
  row.flatMap fun ec =>
    (linkIncidentPlaqs ec.1).map fun pc => (pc.1, F3.mul ec.2 pc.2)

/-- Grouped LHS `F3` coefficient of `Δ pa` from `rrefFlatPairsF3 row`. -/
def rrefFlatLhsF3 (fp : List (BoxAddr × F3)) (pa : BoxAddr) : F3 :=
  ((fp.filter fun pc => BoxAddr.beq pc.1 pa).map Prod.snd).foldr F3.add .z0

/-- Boolean check that `rrefFlatLhsF3 (rrefFlatPairsF3 r.2.2.2) pa == coboundaryWeightedB r.2.2.2 pa`
for all `pa ∈ tightPlaqAddrs100` on an RREF chunk. -/
def checkRrefLhsChunk (ch : List (BoxAddr × F3 × F3 × List (BoxAddr × F3))) : Bool :=
  ch.all fun r =>
    let fp := rrefFlatPairsF3 r.2.2.2
    tightPlaqAddrs100.all fun pa =>
      F3.beq (rrefFlatLhsF3 fp pa) (coboundaryWeightedB r.2.2.2 pa)

theorem cert_rref_lhs_chunk0 : checkRrefLhsChunk rrefChunk0 = true := rfl
theorem cert_rref_lhs_chunk1 : checkRrefLhsChunk rrefChunk1 = true := rfl
theorem cert_rref_lhs_chunk2 : checkRrefLhsChunk rrefChunk2 = true := rfl
theorem cert_rref_lhs_chunk3 : checkRrefLhsChunk rrefChunk3 = true := rfl

def checkPivotsTightChunk (ch : List (BoxAddr × F3 × F3 × List (BoxAddr × F3))) : Bool :=
  ch.all fun row => isValidPlaqAddr row.1 && Grid5.get isTightGrid row.1

theorem cert_rref_pivots_and_free_tight :
    (checkPivotsTightChunk rrefChunk0 && checkPivotsTightChunk rrefChunk1 &&
     checkPivotsTightChunk rrefChunk2 && checkPivotsTightChunk rrefChunk3 &&
     isValidPlaqAddr freePlaqAddr0 && Grid5.get isTightGrid freePlaqAddr0 &&
     isValidPlaqAddr freePlaqAddr1 && Grid5.get isTightGrid freePlaqAddr1) = true := rfl

private theorem isTightGrid_iff_mem {pa : BoxAddr} (hpa : pa.inT8) :
    Grid5.get isTightGrid pa = true ↔ pa ∈ tightPlaqAddrs100 := by
  have hpart := cert_tight_partition_and_sigma
  simp only [Bool.and_eq_true, List.all_eq_true] at hpart
  have hall_inT8 : ∀ q ∈ tightPlaqAddrs100, q.inT8 := fun q hq =>
    isValidPlaqAddr_inT8 (hpart.1.1.1.1.1.1.2 q hq).1
  unfold isTightGrid
  have hgen : ∀ (ps : List BoxAddr) (g : Grid5 Bool),
      (∀ q ∈ ps, q.inT8) →
      Grid5.get (ps.foldl (fun acc p => Grid5.mod p (fun _ => true) acc) g) pa =
        (decide (pa ∈ ps) || Grid5.get g pa) := by
    intro ps
    induction ps with
    | nil => simp
    | cons p tl ih =>
      intro g hin
      have hp8 : p.inT8 := hin p List.mem_cons_self
      have htl8 : ∀ q ∈ tl, q.inT8 := fun q hq => hin q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons, ih _ htl8, List.mem_cons]
      by_cases hpa_p : pa = p
      · subst hpa_p
        rw [Grid5.get_mod_eq g hp8]
        simp
      · rw [Grid5.get_mod_ne g hp8 hpa hpa_p]
        simp [hpa_p]
  rw [hgen _ _ hall_inT8, Grid5.get_rep, Bool.or_false, decide_eq_true_eq]

private theorem list_mul_sum_zmod3 (a : ZMod 3) (xs : List (ZMod 3)) :
    a * xs.sum = (xs.map (fun x => a * x)).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih => simp [List.sum_cons, mul_add, ih]

private theorem list_sum_group_over_nodup (Δ : BoxAddr → ZMod 3)
    {ts : List BoxAddr} (hts : ts.Nodup) (hzero : ∀ p, p ∉ ts → Δ p = 0) :
    ∀ (xs : List (BoxAddr × ZMod 3)),
      ((xs.map fun pc => pc.2 * Δ pc.1).sum) =
        ((ts.map fun pa =>
          (((xs.filter fun pc => BoxAddr.beq pc.1 pa).map Prod.snd).sum) * Δ pa).sum)
  | [] => by simp
  | (p, c) :: rest => by
    simp only [List.map_cons, List.sum_cons, list_sum_group_over_nodup Δ hts hzero rest]
    by_cases hp : p ∈ ts
    · have hsplit : ∀ (ys : List BoxAddr), ys.Nodup →
          ((ys.map fun pa =>
            ((((p, c) :: rest).filter fun pc => BoxAddr.beq pc.1 pa).map Prod.snd).sum *
              Δ pa).sum) =
          (if p ∈ ys then c * Δ p else 0) +
            ((ys.map fun pa =>
              (((rest.filter fun pc => BoxAddr.beq pc.1 pa).map Prod.snd).sum) * Δ pa).sum) := by
        intro ys hnd_y
        induction ys with
        | nil => simp
        | cons y yr ih =>
          rw [List.nodup_cons] at hnd_y
          rw [List.map_cons, List.sum_cons, ih hnd_y.2]
          simp only [List.filter_cons, List.mem_cons]
          by_cases hpy : p = y
          · subst hpy
            have hnot : p ∉ yr := hnd_y.1
            simp only [BoxAddr.beq_self, ↓reduceIte, true_or, hnot, List.map_cons, List.sum_cons]
            ring
          · have hbeq : BoxAddr.beq p y = false :=
              Bool.eq_false_iff.mpr fun h => hpy ((BoxAddr.beq_iff_eq p y).mp h)
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hpy, false_or,
              List.map_cons, List.sum_cons]
            ring
      rw [hsplit ts hts]
      simp [hp]
    · have h0 : Δ p = 0 := hzero p hp
      rw [h0, mul_zero, zero_add]
      apply congrArg List.sum
      refine List.map_congr_left fun pa hpa => ?_
      have hne : p ≠ pa := fun heq => hp (heq ▸ hpa)
      have hbeq : BoxAddr.beq p pa = false :=
        Bool.eq_false_iff.mpr fun h => hne ((BoxAddr.beq_iff_eq p pa).mp h)
      simp [hbeq]

private theorem rrefRow_eval_on_tight (Δ : BoxAddr → ZMod 3)
    (hzero : ∀ p, p ∉ tightPlaqAddrs100 → Δ p = 0)
    (r : BoxAddr × F3 × F3 × List (BoxAddr × F3))
    (hr : r ∈ rrefDualRows98)
    (hbdry0 : ∀ ea, isValidLinkAddr ea = true → boxBdryZ Δ ea = 0) :
    Δ r.1 + r.2.1.toZMod * Δ freePlaqAddr0 + r.2.2.1.toZMod * Δ freePlaqAddr1 = 0 := by
  have hpart := cert_tight_partition_and_sigma
  simp only [Bool.and_eq_true] at hpart
  have hts_nd : tightPlaqAddrs100.Nodup :=
    (listNodupB_iff_nodup _).mp hpart.1.1.1.1.1.1.1
  have hr_chk : checkRrefChunk [r] = true := by
    have hall : checkRrefChunk rrefDualRows98 = true := by
      unfold rrefDualRows98 checkRrefChunk
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨cert_rref_chunk0, cert_rref_chunk1⟩, cert_rref_chunk2⟩, cert_rref_chunk3⟩
    unfold checkRrefChunk at hall ⊢
    rw [List.all_eq_true] at hall
    simp [hall r hr]
  unfold checkRrefChunk at hr_chk
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true] at hr_chk
  rcases hr_chk with ⟨hlinks_valid, hcob_eq⟩
  have hlhs_match : ∀ pa ∈ tightPlaqAddrs100,
      rrefFlatLhsF3 (rrefFlatPairsF3 r.2.2.2) pa = coboundaryWeightedB r.2.2.2 pa := by
    intro pa hpa
    have hall : checkRrefLhsChunk rrefDualRows98 = true := by
      unfold rrefDualRows98 checkRrefLhsChunk
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨cert_rref_lhs_chunk0, cert_rref_lhs_chunk1⟩, cert_rref_lhs_chunk2⟩,
        cert_rref_lhs_chunk3⟩
    unfold checkRrefLhsChunk at hall
    rw [List.all_eq_true] at hall
    have hm1 := hall r hr
    dsimp at hm1
    rw [List.all_eq_true] at hm1
    exact (F3.beq_iff_eq _ _).mp (hm1 pa hpa)
  -- Zero LHS from `boxBdryZ Δ = 0`
  have h0_sum : ((r.2.2.2.map fun ec => ec.2.toZMod * boxBdryZ Δ ec.1).sum) = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨ec, hec, rfl⟩
    have hv : isValidLinkAddr ec.1 = true := (hlinks_valid ec hec).1
    rw [hbdry0 ec.1 hv, mul_zero]
  -- Expand into flat list of `(pa, coeff)` pairs
  let flatPairs : List (BoxAddr × ZMod 3) :=
    (rrefFlatPairsF3 r.2.2.2).map fun pc => (pc.1, pc.2.toZMod)
  have hflat_eq : ((r.2.2.2.map fun ec => ec.2.toZMod * boxBdryZ Δ ec.1).sum) =
      ((flatPairs.map fun pc => pc.2 * Δ pc.1).sum) := by
    dsimp only [flatPairs, rrefFlatPairsF3]
    clear h0_sum hlinks_valid hcob_eq hlhs_match hr
    induction r.2.2.2 with
    | nil => rfl
    | cons ec rest ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.map_append,
        List.sum_append, ih]
      congr 1
      unfold boxBdryZ
      rw [list_mul_sum_zmod3, List.map_map, List.map_map, List.map_map]
      apply congrArg List.sum
      refine List.map_congr_left fun pc _ => ?_
      dsimp [Function.comp]
      rw [F3.toZMod_mul]
      ring
  rw [hflat_eq, list_sum_group_over_nodup Δ hts_nd hzero] at h0_sum
  -- Match grouped coefficient at each `pa ∈ tightPlaqAddrs100` with `(rrefFlatLhsF3 ... pa).toZMod`
  have hcoeff_eq : ∀ pa : BoxAddr,
      (((flatPairs.filter fun pc => BoxAddr.beq pc.1 pa).map Prod.snd).sum) =
        (rrefFlatLhsF3 (rrefFlatPairsF3 r.2.2.2) pa).toZMod := by
    intro pa
    dsimp only [flatPairs, rrefFlatLhsF3]
    rw [foldr_f3_add_toZMod, List.filter_map, List.map_map, List.map_map]
    rfl
  have htight_sum : ((tightPlaqAddrs100.map fun pa =>
      (if BoxAddr.beq pa r.1 then F3.z1
       else if BoxAddr.beq pa freePlaqAddr0 then r.2.1
       else if BoxAddr.beq pa freePlaqAddr1 then r.2.2.1
       else F3.z0).toZMod * Δ pa).sum) = 0 := by
    rw [← h0_sum]
    apply congrArg List.sum
    refine List.map_congr_left fun pa hpa => ?_
    rw [hcoeff_eq pa, hlhs_match pa hpa, (F3.beq_iff_eq _ _).mp (hcob_eq pa hpa)]
  -- Evaluate the 3-point delta sum over `tightPlaqAddrs100`
  have hpf := cert_rref_pivots_and_free_tight
  simp only [Bool.and_eq_true] at hpf
  rcases hpf with ⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hf0v⟩, hf0t⟩, hf1v⟩, hf1t⟩
  have hpiv_in : r.1 ∈ tightPlaqAddrs100 := by
    have hall : checkPivotsTightChunk rrefDualRows98 = true := by
      unfold rrefDualRows98 checkPivotsTightChunk
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩
    unfold checkPivotsTightChunk at hall
    rw [List.all_eq_true] at hall
    have hr1 := (Bool.and_eq_true _ _).mp (hall r hr)
    exact (isTightGrid_iff_mem (isValidPlaqAddr_inT8 hr1.1)).mp hr1.2
  have hf0_in : freePlaqAddr0 ∈ tightPlaqAddrs100 :=
    (isTightGrid_iff_mem (isValidPlaqAddr_inT8 hf0v)).mp hf0t
  have hf1_in : freePlaqAddr1 ∈ tightPlaqAddrs100 :=
    (isTightGrid_iff_mem (isValidPlaqAddr_inT8 hf1v)).mp hf1t
  have hf0_ne_piv : freePlaqAddr0 ≠ r.1 := by
    have hno := hpart.1.1.1.1.1.2
    simp only [Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, not_or] at hno
    intro heq
    exact (hno r hr).1 ((BoxAddr.beq_iff_eq _ _).mpr heq.symm)
  have hf1_ne_piv : freePlaqAddr1 ≠ r.1 := by
    have hno := hpart.1.1.1.1.1.2
    simp only [Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, not_or] at hno
    intro heq
    exact (hno r hr).2 ((BoxAddr.beq_iff_eq _ _).mpr heq.symm)
  have hf0_ne_f1 : freePlaqAddr0 ≠ freePlaqAddr1 := by decide
  -- Rewrite list sum on `tightPlaqAddrs100` (`Nodup`) to `toFinset` sum!
  rw [← List.sum_toFinset _ hts_nd] at htight_sum
  have hsimp_term : ∀ pa ∈ tightPlaqAddrs100.toFinset,
      (if BoxAddr.beq pa r.1 then F3.z1
       else if BoxAddr.beq pa freePlaqAddr0 then r.2.1
       else if BoxAddr.beq pa freePlaqAddr1 then r.2.2.1
       else F3.z0).toZMod * Δ pa =
      (if pa = r.1 then Δ r.1 else 0) +
      (if pa = freePlaqAddr0 then r.2.1.toZMod * Δ freePlaqAddr0 else 0) +
      (if pa = freePlaqAddr1 then r.2.2.1.toZMod * Δ freePlaqAddr1 else 0) := by
    intro pa _
    by_cases h1 : pa = r.1
    · subst h1
      simp [BoxAddr.beq_self, hf0_ne_piv.symm, hf1_ne_piv.symm, F3.toZMod]
    · have hb1 : BoxAddr.beq pa r.1 = false :=
        Bool.eq_false_iff.mpr fun h => h1 ((BoxAddr.beq_iff_eq _ _).mp h)
      by_cases h2 : pa = freePlaqAddr0
      · subst h2
        simp [hb1, h1, BoxAddr.beq_self, hf0_ne_f1]
      · have hb2 : BoxAddr.beq pa freePlaqAddr0 = false :=
          Bool.eq_false_iff.mpr fun h => h2 ((BoxAddr.beq_iff_eq _ _).mp h)
        by_cases h3 : pa = freePlaqAddr1
        · subst h3
          simp [hb1, hb2, h1, h2, BoxAddr.beq_self]
        · have hb3 : BoxAddr.beq pa freePlaqAddr1 = false :=
            Bool.eq_false_iff.mpr fun h => h3 ((BoxAddr.beq_iff_eq _ _).mp h)
          simp [hb1, hb2, hb3, h1, h2, h3, F3.toZMod]
  rw [Finset.sum_congr rfl hsimp_term, Finset.sum_add_distrib, Finset.sum_add_distrib] at htight_sum
  simp only [Finset.sum_ite_eq', List.mem_toFinset, hpiv_in, hf0_in, hf1_in, ↓reduceIte] at htight_sum
  exact htight_sum

private theorem T8.get_mod_ne_of_lt_seven {α : Type} (t : T8 α) {k : ℕ} (hk : k < 7)
    {j : ℕ} (hne : j ≠ k) (f : α → α) :
    T8.get (T8.mod t k f) j = T8.get t j := by
  match k with
  | 0 => match j with | 0 => exact absurd rfl hne | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  | 1 => match j with | 1 => exact absurd rfl hne | 0 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  | 2 => match j with | 2 => exact absurd rfl hne | 0 | 1 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  | 3 => match j with | 3 => exact absurd rfl hne | 0 | 1 | 2 | 4 | 5 | 6 | _ + 7 => rfl
  | 4 => match j with | 4 => exact absurd rfl hne | 0 | 1 | 2 | 3 | 5 | 6 | _ + 7 => rfl
  | 5 => match j with | 5 => exact absurd rfl hne | 0 | 1 | 2 | 3 | 4 | 6 | _ + 7 => rfl
  | 6 => match j with | 6 => exact absurd rfl hne | 0 | 1 | 2 | 3 | 4 | 5 | _ + 7 => rfl
  | _ + 7 => omega

private def BoxAddr.inBox7 (a : BoxAddr) : Prop :=
  a.x0 < 7 ∧ a.x1 < 7 ∧ a.x2 < 7 ∧ a.x3 < 7 ∧ a.s < 7

private theorem isValidPlaqAddr_inBox7 {pa : BoxAddr} (h : isValidPlaqAddr pa = true) :
    pa.inBox7 := by
  rcases isValidPlaqAddr_bounds h with ⟨h0, h1, h2, h3, hs, _, _⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem Grid5.get_mod_ne_of_inBox7 {α : Type} (g : Grid5 α) {a : BoxAddr}
    (ha : a.inBox7) {b : BoxAddr} (hne : b ≠ a) (f : α → α) :
    Grid5.get (Grid5.mod a f g) b = Grid5.get g b := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, has⟩
  unfold Grid5.get Grid5.mod
  by_cases h0 : b.x0 = a.x0
  · rw [h0, T8.get_mod_eq _ (by omega)]
    by_cases h1 : b.x1 = a.x1
    · rw [h1, T8.get_mod_eq _ (by omega)]
      by_cases h2 : b.x2 = a.x2
      · rw [h2, T8.get_mod_eq _ (by omega)]
        by_cases h3 : b.x3 = a.x3
        · rw [h3, T8.get_mod_eq _ (by omega)]
          have hs_ne : b.s ≠ a.s := by
            intro hs_eq
            apply hne
            cases a; cases b
            dsimp at h0 h1 h2 h3 hs_eq
            subst h0 h1 h2 h3 hs_eq; rfl
          rw [T8.get_mod_ne_of_lt_seven _ has hs_ne]
        · rw [T8.get_mod_ne_of_lt_seven _ ha3 h3]
      · rw [T8.get_mod_ne_of_lt_seven _ ha2 h2]
    · rw [T8.get_mod_ne_of_lt_seven _ ha1 h1]
  · rw [T8.get_mod_ne_of_lt_seven _ ha0 h0]

private theorem sigmaGrid_get_of_not_mem {pa : BoxAddr}
    (hnot : ∀ e ∈ sigmaBoxEntries, e.1 ≠ pa) :
    Grid5.get sigmaGrid pa = .z0 := by
  have hpart := cert_tight_partition_and_sigma
  simp only [Bool.and_eq_true, List.all_eq_true] at hpart
  have hsig_in7 : ∀ e ∈ sigmaBoxEntries, e.1.inBox7 := fun e he =>
    isValidPlaqAddr_inBox7 (hpart.1.1.2 e he).1.1
  unfold sigmaGrid
  have hgen : ∀ (es : List (BoxAddr × Bool × F3)) (g : Grid5 F3),
      (∀ e ∈ es, e.1.inBox7 ∧ e.1 ≠ pa) →
      Grid5.get (es.foldl (fun acc e => Grid5.mod e.1 (fun _ => e.2.2) acc) g) pa =
        Grid5.get g pa := by
    intro es
    induction es with
    | nil => simp
    | cons e tl ih =>
      intro g hin
      have he := hin e List.mem_cons_self
      simp only [List.foldl_cons, ih _ (fun x hx => hin x (List.mem_cons_of_mem _ hx))]
      exact Grid5.get_mod_ne_of_inBox7 g he.1 he.2.symm _
  rw [hgen _ _ (fun e he => ⟨hsig_in7 e he, hnot e he⟩), Grid5.get_rep]

theorem sigmaBoxZ_eq_zero_of_not_tight {pa : BoxAddr}
    (hnot : pa ∉ tightPlaqAddrs100) :
    sigmaBoxZ pa = 0 := by
  have hpart := cert_tight_partition_and_sigma
  simp only [Bool.and_eq_true, List.all_eq_true] at hpart
  have hsig_tight : ∀ e ∈ sigmaBoxEntries, e.1 ∈ tightPlaqAddrs100 := by
    intro e he
    have hv1 := (hpart.1.1.2 e he).1.1
    have ht1 := (hpart.1.1.2 e he).1.2
    exact (isTightGrid_iff_mem (isValidPlaqAddr_inT8 hv1)).mp ht1
  unfold sigmaBoxZ
  rw [sigmaGrid_get_of_not_mem (pa := pa) (fun e he heq => hnot (heq ▸ hsig_tight e he))]
  rfl

private theorem find_rref_of_nodup {pa : BoxAddr}
    {r : BoxAddr × F3 × F3 × List (BoxAddr × F3)}
    (hr : r ∈ rrefDualRows98) (heq : r.1 = pa) :
    rrefDualRows98.find? (fun row => BoxAddr.beq row.1 pa) = some r := by
  have hpart := cert_tight_partition_and_sigma
  simp only [Bool.and_eq_true] at hpart
  have hnd : (rrefDualRows98.map Prod.fst).Nodup :=
    (listNodupB_iff_nodup _).mp hpart.1.1.1.1.2
  subst heq
  have hgen : ∀ (rs : List (BoxAddr × F3 × F3 × List (BoxAddr × F3))),
      (rs.map Prod.fst).Nodup → r ∈ rs →
      rs.find? (fun row => BoxAddr.beq row.1 r.1) = some r := by
    intro rs
    induction rs with
    | nil => intro _ hmem; cases hmem
    | cons hd tl ih =>
      intro hnd' hmem
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [BoxAddr.beq_self]
      · have hne : hd.1 ≠ r.1 := fun h => hnd'.1 (h ▸ List.mem_map_of_mem htl)
        have hb : BoxAddr.beq hd.1 r.1 = false :=
          Bool.eq_false_iff.mpr fun h => hne ((BoxAddr.beq_iff_eq _ _).mp h)
        simp [hb, ih hnd'.2 htl]
  exact hgen rrefDualRows98 hnd hr

/-- **Exact Finite-Box Minimality & Uniqueness Theorem (`B_{4,4}`)**:
Every `ZMod 3` 2-chain `S` supported on `isValidPlaqAddr` whose box boundary cancels `cFluxBoxZ`
has support cardinality `≥ 56`, with equality `= 56` uniquely at `S = sigmaBoxZ`. -/
theorem box_minimal_z3_surface_unique (S : BoxAddr → ZMod 3)
    (hsupp : ∀ pa, isValidPlaqAddr pa = false → S pa = 0)
    (hbdry : ∀ ea, isValidLinkAddr ea = true → cFluxBoxZ ea + boxBdryZ S ea = 0) :
    56 ≤ (validPlaqFinset.filter fun pa => S pa ≠ 0).card ∧
      ((validPlaqFinset.filter fun pa => S pa ≠ 0).card ≤ 56 → ∀ pa, S pa = sigmaBoxZ pa) := by
  have hbdry_eq_sig : ∀ ea, isValidLinkAddr ea = true → boxBdryZ S ea = boxBdryZ sigmaBoxZ ea := by
    intro ea hea
    have h1 := hbdry ea hea
    have h2 := cFluxBoxZ_add_boxBdryZ_sigma hea
    linear_combination h1 - h2
  obtain ⟨hcoch_valid, hcoch_sum672⟩ := all_packingCochains_valid
  let indS : BoxAddr → ℕ := fun pa => if S pa = 0 then 0 else 1
  have hcoch_hit : ∀ ce ∈ packingCochains176,
      ce.1 ≤ ∑ pa ∈ validPlaqFinset,
        Grid5.get (singleCochainGrid ce) pa * indS pa := by
    intro ce hce
    obtain ⟨heas_val, hsig_nz⟩ := hcoch_valid ce hce
    have hS_nz : (ce.2.map (boxBdryZ S)).sum ≠ 0 := by
      have heq : ce.2.map (boxBdryZ S) = ce.2.map (boxBdryZ sigmaBoxZ) :=
        List.map_congr_left fun ea hea => hbdry_eq_sig ea (heas_val ea hea)
      rw [heq]; exact hsig_nz
    obtain ⟨hcob_nd, pa₀, hpa₀_mem, hS_pa₀⟩ := cochainCobPlaqs_exists_nonzero S ce.2 hS_nz
    have hpa₀_val : isValidPlaqAddr pa₀ = true := by
      cases hv : isValidPlaqAddr pa₀
      · exact absurd (hsupp pa₀ hv) hS_pa₀
      · rfl
    have hpa₀_fin : pa₀ ∈ validPlaqFinset := (mem_validPlaqFinset_iff pa₀).mpr hpa₀_val
    have hsingle : Grid5.get (singleCochainGrid ce) pa₀ = ce.1 := by
      unfold singleCochainGrid
      rw [foldl_mod_add_of_nodup ce.1 _ _ hcob_nd (cochainCobPlaqs_inT8 heas_val)
        (isValidPlaqAddr_inT8 hpa₀_val), Grid5.get_rep, zero_add]
      simp [hpa₀_mem]
    have hind₀ : indS pa₀ = 1 := by simp [indS, hS_pa₀]
    calc
      ce.1 = Grid5.get (singleCochainGrid ce) pa₀ * indS pa₀ := by rw [hsingle, hind₀, mul_one]
      _ ≤ ∑ pa ∈ validPlaqFinset, Grid5.get (singleCochainGrid ce) pa * indS pa :=
          Finset.single_le_sum
            (f := fun pa => Grid5.get (singleCochainGrid ce) pa * indS pa)
            (fun _ _ => Nat.zero_le _) hpa₀_fin
  have h672_le : 672 ≤ ∑ pa ∈ validPlaqFinset, Grid5.get packingWeightGrid pa * indS pa := by
    have hlist_le : ∀ (cs : List (ℕ × List BoxAddr)),
        (∀ ce ∈ cs, ce.1 ≤ ∑ pa ∈ validPlaqFinset, Grid5.get (singleCochainGrid ce) pa * indS pa) →
        (cs.map Prod.fst).sum ≤
          (cs.map fun ce =>
            ∑ pa ∈ validPlaqFinset, Grid5.get (singleCochainGrid ce) pa * indS pa).sum := by
      intro cs
      induction cs with
      | nil => simp
      | cons hd tl ih =>
        intro hhit
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hhit hd List.mem_cons_self)
          (ih (fun x hx => hhit x (List.mem_cons_of_mem _ hx)))
    have h1 := hlist_le packingCochains176 hcoch_hit
    rw [hcoch_sum672] at h1
    refine le_trans h1 (le_of_eq ?_)
    have hswap : ∀ (cs : List (ℕ × List BoxAddr)),
        (cs.map fun ce =>
          ∑ pa ∈ validPlaqFinset, Grid5.get (singleCochainGrid ce) pa * indS pa).sum =
        ∑ pa ∈ validPlaqFinset,
          ((cs.map singleCochainGrid).map (fun g => Grid5.get g pa)).sum *
            indS pa := by
      intro cs
      induction cs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun pa _ => ?_
        ring
    rw [hswap packingCochains176]
    refine Finset.sum_congr rfl fun pa _ => ?_
    have hlen176 : (packingCochains176.map singleCochainGrid).length ≤ 2 ^ 9 := by
      have hc0 : packingChunk0.length = 22 := rfl
      have hc1 : packingChunk1.length = 22 := rfl
      have hc2 : packingChunk2.length = 22 := rfl
      have hc3 : packingChunk3.length = 22 := rfl
      have hc4 : packingChunk4.length = 22 := rfl
      have hc5 : packingChunk5.length = 22 := rfl
      have hc6 : packingChunk6.length = 22 := rfl
      have hc7 : packingChunk7.length = 22 := rfl
      rw [List.length_map]
      unfold packingCochains176
      simp only [List.length_append, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      decide
    rw [← treeSumGrids_get pa 9 _ hlen176]
    rfl
  have hW_bound : ∀ pa ∈ validPlaqFinset,
      Grid5.get packingWeightGrid pa ≤ 12 ∧
        (pa ∉ tightPlaqAddrs100 → Grid5.get packingWeightGrid pa ≤ 11) := by
    intro pa hpa
    have hv := (mem_validPlaqFinset_iff pa).mp hpa
    rcases isValidPlaqAddr_bounds hv with ⟨h0, h1, h2, h3, hs, _, _⟩
    have hchk := Grid5.allBox_true (by decide : 6 ≤ 8) cert_packing_weights_le_12
      h0 h1 h2 h3 hs
    simp only [hv, Bool.not_true, Bool.false_or] at hchk
    by_cases ht : Grid5.get isTightGrid pa = true
    · simp only [ht, ↓reduceIte, Nat.beq_eq] at hchk
      have hmem : pa ∈ tightPlaqAddrs100 := (isTightGrid_iff_mem (isValidPlaqAddr_inT8 hv)).mp ht
      exact ⟨by omega, fun hnot => absurd hmem hnot⟩
    · have htf : Grid5.get isTightGrid pa = false := Bool.eq_false_iff.mpr ht
      simp only [htf, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hchk
      exact ⟨by omega, fun _ => hchk⟩
  have hsum_ind : ∑ pa ∈ validPlaqFinset, indS pa =
      (validPlaqFinset.filter fun pa => S pa ≠ 0).card := by
    simp only [indS, Finset.card_filter]
    refine Finset.sum_congr rfl fun pa _ => ?_
    by_cases h : S pa = 0 <;> simp [h]
  have hle_12 : ∑ pa ∈ validPlaqFinset, Grid5.get packingWeightGrid pa * indS pa ≤
      12 * (validPlaqFinset.filter fun pa => S pa ≠ 0).card := by
    rw [← hsum_ind, Finset.mul_sum]
    refine Finset.sum_le_sum fun pa hpa => ?_
    exact Nat.mul_le_mul_right _ (hW_bound pa hpa).1
  have hmin56 : 56 ≤ (validPlaqFinset.filter fun pa => S pa ≠ 0).card := by
    have : 672 ≤ 12 * (validPlaqFinset.filter fun pa => S pa ≠ 0).card :=
      le_trans h672_le hle_12
    omega
  refine ⟨hmin56, fun hle56 => ?_⟩
  have hS_zero_nontight : ∀ pa, pa ∉ tightPlaqAddrs100 → S pa = 0 := by
    intro pa hnot
    by_cases hv : isValidPlaqAddr pa = true
    · have hpa_fin : pa ∈ validPlaqFinset := (mem_validPlaqFinset_iff pa).mpr hv
      by_contra hSnz
      have hind1 : indS pa = 1 := by simp [indS, hSnz]
      have hW11 : Grid5.get packingWeightGrid pa ≤ 11 := (hW_bound pa hpa_fin).2 hnot
      have hstrict : Grid5.get packingWeightGrid pa * indS pa < 12 * indS pa := by
        rw [hind1]; omega
      have hsum_lt : ∑ q ∈ validPlaqFinset, Grid5.get packingWeightGrid q * indS q <
          ∑ q ∈ validPlaqFinset, 12 * indS q :=
        Finset.sum_lt_sum (fun q hq => Nat.mul_le_mul_right _ (hW_bound q hq).1)
          ⟨pa, hpa_fin, hstrict⟩
      rw [← Finset.mul_sum, hsum_ind] at hsum_lt
      omega
    · exact hsupp pa (Bool.eq_false_iff.mpr hv)
  let Δ : BoxAddr → ZMod 3 := fun pa => S pa - sigmaBoxZ pa
  have hΔ_zero : ∀ pa, pa ∉ tightPlaqAddrs100 → Δ pa = 0 := by
    intro pa hnot
    simp [Δ, hS_zero_nontight pa hnot, sigmaBoxZ_eq_zero_of_not_tight hnot]
  have hΔ_bdry : ∀ ea, isValidLinkAddr ea = true → boxBdryZ Δ ea = 0 := by
    intro ea hea
    have hexp : boxBdryZ Δ ea = boxBdryZ S ea - boxBdryZ sigmaBoxZ ea := by
      unfold boxBdryZ
      dsimp [Δ]
      clear hbdry_eq_sig hea
      induction linkIncidentPlaqs ea with
      | nil => simp
      | cons pc tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [hexp, hbdry_eq_sig ea hea, sub_self]
  let a0 : F3 := F3.ofZMod (Δ freePlaqAddr0)
  let a1 : F3 := F3.ofZMod (Δ freePlaqAddr1)
  have ha0 : a0.toZMod = Δ freePlaqAddr0 := F3.toZMod_ofZMod _
  have ha1 : a1.toZMod = Δ freePlaqAddr1 := F3.toZMod_ofZMod _
  have hS_eq_cand : ∀ pa : BoxAddr, S pa = (kernelCandValB a0 a1 pa).toZMod := by
    intro pa
    have hpart := cert_tight_partition_and_sigma
    simp only [Bool.and_eq_true, List.all_eq_true] at hpart
    have hpf := cert_rref_pivots_and_free_tight
    simp only [Bool.and_eq_true] at hpf
    rcases hpf with ⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hf0v⟩, hf0t⟩, hf1v⟩, hf1t⟩
    by_cases hmem : pa ∈ tightPlaqAddrs100
    · have hp_cases := (hpart.1.1.1.1.1.1.2 pa hmem).2
      simp only [Bool.or_eq_true, List.any_eq_true, BoxAddr.beq_iff_eq] at hp_cases
      rcases hp_cases with (rfl | rfl) | ⟨r, hr, hr_eq⟩
      · unfold kernelCandValB
        simp only [BoxAddr.beq_self, ↓reduceIte, F3.toZMod_add, ha0]
        change S freePlaqAddr0 = sigmaBoxZ freePlaqAddr0 + (S freePlaqAddr0 - sigmaBoxZ freePlaqAddr0)
        ring
      · have hne01 : BoxAddr.beq freePlaqAddr1 freePlaqAddr0 = false := by decide
        unfold kernelCandValB
        simp only [hne01, Bool.false_eq_true, ↓reduceIte, BoxAddr.beq_self, F3.toZMod_add, ha1]
        change S freePlaqAddr1 = sigmaBoxZ freePlaqAddr1 + (S freePlaqAddr1 - sigmaBoxZ freePlaqAddr1)
        ring
      · have hne0 : BoxAddr.beq pa freePlaqAddr0 = false := by
          apply Bool.eq_false_iff.mpr; intro h
          have heq := (BoxAddr.beq_iff_eq _ _).mp h
          have hno := hpart.1.1.1.1.1.2
          simp only [Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, not_or] at hno
          exact (hno r hr).1 ((BoxAddr.beq_iff_eq _ _).mpr (hr_eq.trans heq))
        have hne1 : BoxAddr.beq pa freePlaqAddr1 = false := by
          apply Bool.eq_false_iff.mpr; intro h
          have heq := (BoxAddr.beq_iff_eq _ _).mp h
          have hno := hpart.1.1.1.1.1.2
          simp only [Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, not_or] at hno
          exact (hno r hr).2 ((BoxAddr.beq_iff_eq _ _).mpr (hr_eq.trans heq))
        have hrref := rrefRow_eval_on_tight Δ hΔ_zero r hr hΔ_bdry
        unfold kernelCandValB
        simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte, find_rref_of_nodup hr hr_eq,
          F3.toZMod_sub, F3.toZMod_add, F3.toZMod_mul, ha0, ha1]
        rw [hr_eq] at hrref
        dsimp [Δ] at hrref
        change S pa = sigmaBoxZ pa - (r.2.1.toZMod * (S freePlaqAddr0 - sigmaBoxZ freePlaqAddr0) +
          r.2.2.1.toZMod * (S freePlaqAddr1 - sigmaBoxZ freePlaqAddr1))
        linear_combination hrref
    · rw [hS_zero_nontight pa hmem]
      have hf0_in : freePlaqAddr0 ∈ tightPlaqAddrs100 :=
        (isTightGrid_iff_mem (isValidPlaqAddr_inT8 hf0v)).mp hf0t
      have hf1_in : freePlaqAddr1 ∈ tightPlaqAddrs100 :=
        (isTightGrid_iff_mem (isValidPlaqAddr_inT8 hf1v)).mp hf1t
      have hne0 : BoxAddr.beq pa freePlaqAddr0 = false := by
        apply Bool.eq_false_iff.mpr; intro h
        exact hmem (((BoxAddr.beq_iff_eq _ _).mp h).symm ▸ hf0_in)
      have hne1 : BoxAddr.beq pa freePlaqAddr1 = false := by
        apply Bool.eq_false_iff.mpr; intro h
        exact hmem (((BoxAddr.beq_iff_eq _ _).mp h).symm ▸ hf1_in)
      have hfind_none : rrefDualRows98.find? (fun r => BoxAddr.beq r.1 pa) = none := by
        rw [List.find?_eq_none]
        intro r hr hbeq
        have hall : checkPivotsTightChunk rrefDualRows98 = true := by
          unfold rrefDualRows98 checkPivotsTightChunk
          simp only [List.all_append, Bool.and_eq_true]
          exact ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩
        unfold checkPivotsTightChunk at hall
        rw [List.all_eq_true] at hall
        have hr1 := (Bool.and_eq_true _ _).mp (hall r hr)
        have hpiv_in : r.1 ∈ tightPlaqAddrs100 :=
          (isTightGrid_iff_mem (isValidPlaqAddr_inT8 hr1.1)).mp hr1.2
        exact hmem (((BoxAddr.beq_iff_eq _ _).mp hbeq) ▸ hpiv_in)
      unfold kernelCandValB
      simp [hne0, hne1, hfind_none, F3.toZMod]
  have ha01_zero : a0 = .z0 ∧ a1 = .z0 := by
    by_contra hne
    have hmem8 : (a0, a1) ∈
        [ (F3.z0, F3.z1), (F3.z0, F3.z2), (F3.z1, F3.z0), (F3.z1, F3.z1),
          (F3.z1, F3.z2), (F3.z2, F3.z0), (F3.z2, F3.z1), (F3.z2, F3.z2) ] := by
      cases ha0c : a0 <;> cases ha1c : a1
      · exfalso; exact hne ⟨ha0c, ha1c⟩
      all_goals simp
    have h8 := cert_eight_kernel_shifts_ge_58
    rw [List.all_eq_true] at h8
    have h58 := Nat.ble_eq.mp (h8 (a0, a1) hmem8)
    dsimp at h58
    have hpart := cert_tight_partition_and_sigma
    simp only [Bool.and_eq_true, List.all_eq_true] at hpart
    have hts_nd : tightPlaqAddrs100.Nodup :=
      (listNodupB_iff_nodup _).mp hpart.1.1.1.1.1.1.1
    have hfilt_nd : (tightPlaqAddrs100.filter fun pa =>
        F3.isNz (kernelCandValB a0 a1 pa)).Nodup :=
      List.Nodup.filter _ hts_nd
    have hsub : (tightPlaqAddrs100.filter fun pa =>
        F3.isNz (kernelCandValB a0 a1 pa)).toFinset ⊆
        validPlaqFinset.filter (fun pa => S pa ≠ 0) := by
      intro pa hpa
      rw [List.mem_toFinset, List.mem_filter] at hpa
      rw [Finset.mem_filter, mem_validPlaqFinset_iff]
      refine ⟨(hpart.1.1.1.1.1.1.2 pa hpa.1).1, ?_⟩
      rw [hS_eq_cand pa]
      exact (F3.isNz_iff _).mp hpa.2
    have hcard_ge := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hfilt_nd] at hcard_ge
    omega
  intro pa
  by_cases hmem : pa ∈ tightPlaqAddrs100
  · rw [hS_eq_cand pa, ha01_zero.1, ha01_zero.2]
    unfold kernelCandValB
    split_ifs with h0 h1
    · rw [F3.add_z0]; rfl
    · rw [F3.add_z0]; rfl
    · have hpart := cert_tight_partition_and_sigma
      simp only [Bool.and_eq_true, List.all_eq_true] at hpart
      have hp_cases := (hpart.1.1.1.1.1.1.2 pa hmem).2
      simp only [Bool.or_eq_true, List.any_eq_true] at hp_cases
      rcases hp_cases with (h0' | h1') | ⟨r, hr, hr_eq⟩
      · exact absurd h0' h0
      · exact absurd h1' h1
      · rw [find_rref_of_nodup hr ((BoxAddr.beq_iff_eq _ _).mp hr_eq)]
        rcases r with ⟨rpiv, c0, c1, rlinks⟩
        dsimp
        have hm0 : F3.mul c0 .z0 = .z0 := by cases c0 <;> rfl
        have hm1 : F3.mul c1 .z0 = .z0 := by cases c1 <;> rfl
        rw [hm0, hm1, F3.add_z0, F3.sub_z0]
        rfl
  · rw [hS_zero_nontight pa hmem, sigmaBoxZ_eq_zero_of_not_tight hmem]

end TruthMines.Results.YangMills4DSU3Griffiths
