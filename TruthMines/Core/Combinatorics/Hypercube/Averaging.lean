module

public import TruthMines.Core.Combinatorics.Hypercube.Geometry
public import Mathlib.Tactic.Positivity

/-!
# Oriented hypercube incidence and exact double counting

The existing one-face and two-face incidence equivalences classify a four-cube
with a marked face by the embedded lower-dimensional subcube and an ordered
tuple of complementary axes. They give the same multiplicity identities in
both flag-algebra applications.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Combinatorics.Hypercube

open TruthMines.Core.Verification.HypercubeMask

lemma extendQ2ToQ3_comp {m n : ℕ} (E : OrientedSubcube m n) (F : OrientedSubcube 2 m)
    (c : Fin m) (x : QVert 3) :
    extendQ2ToQ3 (E.comp F) (E.dirs c) x = E.vertex (extendQ2ToQ3 F c x) := by
  unfold extendQ2ToQ3
  dsimp only
  rw [OrientedSubcube.comp_vertex]
  by_cases hx2 : x 2 = true
  · simp only [hx2, ↓reduceIte, E.vertex_flip]
  · simp only [hx2, Bool.false_eq_true, ↓reduceIte]

lemma q1Bit_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 1 m) :
    q1Bit G (E.comp F) = q1Bit (E.pullback G) F := by
  simp only [q1Bit, OrientedSubcube.comp, OrientedSubcube.pullback,
    Function.Embedding.trans_apply, E.vertex_flip, SimpleGraph.comap_adj]

lemma extQ1Mask_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 1 m) (c : Fin m) :
    extQ1Mask G (E.comp F) (E.dirs c) = extQ1Mask (E.pullback G) F c := by
  unfold extQ1Mask
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact if_congr (by
      simp only [OrientedSubcube.comp, OrientedSubcube.pullback, E.vertex_flip, SimpleGraph.comap_adj]) rfl rfl
  · exact if_congr (by
      simp only [OrientedSubcube.comp, OrientedSubcube.pullback, Function.Embedding.trans_apply, E.vertex_flip, SimpleGraph.comap_adj]) rfl rfl
  · exact if_congr (by
      simp only [OrientedSubcube.comp, OrientedSubcube.pullback, Function.Embedding.trans_apply, E.vertex_flip, SimpleGraph.comap_adj]) rfl rfl

/-! ## Bijection 1: `OrientedSubcube 4 n × OrientedSubcube 1 4` -/

private lemma sigma_prod_emb_ext {α β : Type*} {k : ℕ} {P : α → Type*} {a b : α}
    {x1 x2 : β} {y1 : Fin k ↪ P a} {y2 : Fin k ↪ P b}
    (hab : a = b) (hx : x1 = x2) (hy : ∀ i : Fin k, HEq (y1 i) (y2 i)) :
    (⟨a, (x1, y1)⟩ : (t : α) × (β × (Fin k ↪ P t))) = ⟨b, (x2, y2)⟩ := by
  subst hab; subst hx
  congr 2; ext i; exact eq_of_heq (hy i)

def comp1Other {n : ℕ} (E : OrientedSubcube 4 n) (F : OrientedSubcube 1 4) :
    Fin 3 ↪ {j : Fin n // j ≠ (E.comp F).dirs 0} :=
  ⟨fun i => ⟨E.dirs (rem3Of4 (F.dirs 0) i), fun h => by
    have h1 := congrArg Fin.val (E.dirs.injective h)
    rw [rem3Of4_val] at h1; split_ifs at h1 <;> omega⟩,
   fun a b hab => (rem3Of4 (F.dirs 0)).injective (E.dirs.injective (congrArg Subtype.val hab))⟩

def comp1Dirs {n : ℕ} (E1 : OrientedSubcube 1 n) (d0 : Fin 4)
    (other : Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0}) : Fin 4 ↪ Fin n :=
  ⟨fun k =>
    if hk : k = d0 then E1.dirs 0
    else if hlt : k.1 < d0.1 then (other ⟨k.1, by omega⟩).1
    else (other ⟨k.1 - 1, by omega⟩).1,
   by
    intro a b hab
    dsimp only at hab
    by_cases ha : a = d0 <;> by_cases hb : b = d0
    · rw [ha, hb]
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd hab.symm (other _).2
      · exact absurd hab.symm (other _).2
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd hab (other _).2
      · exact absurd hab (other _).2
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hna : a.1 ≠ d0.1 := fun h => ha (Fin.ext h)
      have hnb : b.1 ≠ d0.1 := fun h => hb (Fin.ext h)
      split_ifs at hab
      · have := congrArg Fin.val (other.injective (Subtype.ext hab)); exact Fin.ext this
      · have := congrArg Fin.val (other.injective (Subtype.ext hab)); dsimp only at this; omega
      · have := congrArg Fin.val (other.injective (Subtype.ext hab)); dsimp only at this; omega
      · have := congrArg Fin.val (other.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)⟩

noncomputable def comp1To {n : ℕ} (p : OrientedSubcube 4 n × OrientedSubcube 1 4) :
    (E1 : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0})) :=
  ⟨p.1.comp p.2, (p.2.dirs 0, comp1Other p.1 p.2)⟩

noncomputable def comp1Inv {n : ℕ}
    (q : (E1 : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0}))) :
    OrientedSubcube 4 n × OrientedSubcube 1 4 :=
  let dirsE := comp1Dirs q.1 q.2.1 q.2.2
  let E : OrientedSubcube 4 n :=
    { dirs := dirsE
      base := fun j => if j ∈ Set.range dirsE then false else q.1.base j
      base_false := fun i => by simp }
  let F : OrientedSubcube 1 4 :=
    { dirs := ⟨fun _ => q.2.1, fun a b _ => Subsingleton.elim a b⟩
      base := fun k =>
        if hk : k = q.2.1 then false
        else if hlt : k.1 < q.2.1.1 then q.1.base (q.2.2 ⟨k.1, by omega⟩).1
        else q.1.base (q.2.2 ⟨k.1 - 1, by omega⟩).1
      base_false := fun _ => dite_eq_left rfl }
  (E, F)

lemma comp1_left_inv {n : ℕ} (p : OrientedSubcube 4 n × OrientedSubcube 1 4) :
    comp1Inv (comp1To p) = p := by
  rcases p with ⟨E, F⟩
  dsimp only [comp1Inv, comp1To]
  have hdirsE : comp1Dirs (E.comp F) (F.dirs 0) (comp1Other E F) = E.dirs := by
    refine Function.Embedding.ext fun k => ?_
    change (if hk : k = F.dirs 0 then E.dirs (F.dirs 0)
      else if hlt : k.1 < (F.dirs 0).1 then E.dirs (rem3Of4 (F.dirs 0) ⟨k.1, by omega⟩)
      else E.dirs (rem3Of4 (F.dirs 0) ⟨k.1 - 1, by omega⟩)) = E.dirs k
    split_ifs with hk hlt
    · rw [hk]
    · congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
    · congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only
      have hnk : k.1 ≠ (F.dirs 0).1 := fun h => hk (Fin.ext h)
      rw [ite_eq_right (by omega)]; omega
  refine Prod.ext (OrientedSubcube.ext hdirsE ?_)
    (OrientedSubcube.ext (Function.Embedding.ext fun i => by fin_cases i; rfl) ?_)
  · ext j
    dsimp only
    rw [hdirsE]
    by_cases hj : j ∈ Set.range E.dirs
    · rcases hj with ⟨i, rfl⟩; rw [ite_eq_left ⟨i, rfl⟩, E.base_false i]
    · rw [ite_eq_right hj]; dsimp only [OrientedSubcube.comp]
      exact E.vertex_other F.base (fun i hi => hj ⟨i, hi⟩)
  · ext k
    change (if hk : k = F.dirs 0 then false
      else if hlt : k.1 < (F.dirs 0).1 then E.vertex F.base (E.dirs (rem3Of4 (F.dirs 0) ⟨k.1, by omega⟩))
      else E.vertex F.base (E.dirs (rem3Of4 (F.dirs 0) ⟨k.1 - 1, by omega⟩))) = F.base k
    split_ifs with hk hlt
    · rw [hk, F.base_false 0]
    · rw [E.vertex_dirs]
      congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
    · rw [E.vertex_dirs]
      congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only
      have hnk : k.1 ≠ (F.dirs 0).1 := fun h => hk (Fin.ext h)
      rw [ite_eq_right (by omega)]; omega

lemma comp1_right_inv {n : ℕ}
    (q : (E1 : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0}))) :
    comp1To (comp1Inv q) = q := by
  rcases q with ⟨E1, d0, other⟩
  set dirsE := comp1Dirs E1 d0 other
  set E : OrientedSubcube 4 n := (comp1Inv ⟨E1, (d0, other)⟩).1
  set F : OrientedSubcube 1 4 := (comp1Inv ⟨E1, (d0, other)⟩).2
  have hE1 : E.comp F = E1 := by
    refine OrientedSubcube.ext ?_ ?_
    · refine Function.Embedding.ext fun i => by
        fin_cases i
        change (if hk : d0 = d0 then E1.dirs 0
          else if hlt : d0.1 < d0.1 then (other ⟨d0.1, by omega⟩).1
          else (other ⟨d0.1 - 1, by omega⟩).1) = E1.dirs 0
        exact dite_eq_left rfl
    · ext j
      dsimp only [OrientedSubcube.comp]
      by_cases hj : j ∈ Set.range dirsE
      · rcases hj with ⟨k, rfl⟩
        have hEd : E.dirs = dirsE := rfl
        rw [← hEd, E.vertex_dirs]
        change (if hk : k = d0 then false
          else if hlt : k.1 < d0.1 then E1.base (other ⟨k.1, by omega⟩).1
          else E1.base (other ⟨k.1 - 1, by omega⟩).1) =
          E1.base (if hk : k = d0 then E1.dirs 0
            else if hlt : k.1 < d0.1 then (other ⟨k.1, by omega⟩).1
            else (other ⟨k.1 - 1, by omega⟩).1)
        split_ifs with hk hlt
        · exact (E1.base_false 0).symm
        · rfl
        · rfl
      · have hEd : E.dirs = dirsE := rfl
        rw [E.vertex_other _ (fun k hk => hj ⟨k, hEd ▸ hk⟩)]
        dsimp only [E, comp1Inv]
        exact ite_eq_right hj
  change (⟨E.comp F, (F.dirs 0, comp1Other E F)⟩ :
      (t : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ t.dirs 0}))) =
    ⟨E1, (d0, other)⟩
  have hFdir : F.dirs 0 = d0 := rfl
  refine sigma_prod_emb_ext (P := fun t : OrientedSubcube 1 n => {j : Fin n // j ≠ t.dirs 0})
    hE1 hFdir fun i => ?_
  refine (Subtype.heq_iff_coe_eq (fun j => by rw [hE1])).mpr ?_
  change (if hk : rem3Of4 d0 i = d0 then E1.dirs 0
    else if hlt : (rem3Of4 d0 i).1 < d0.1 then (other ⟨(rem3Of4 d0 i).1, by omega⟩).1
    else (other ⟨(rem3Of4 d0 i).1 - 1, by omega⟩).1) = (other i).1
  have hne : rem3Of4 d0 i ≠ d0 := fun h => by
    have hv := congrArg Fin.val h; rw [rem3Of4_val] at hv; split_ifs at hv <;> omega
  rw [dite_eq_right hne]
  by_cases hi : i.1 < d0.1
  · have hlt : (rem3Of4 d0 i).1 < d0.1 := by rw [rem3Of4_val, ite_eq_left hi]; exact hi
    rw [dite_eq_left hlt]
    congr 1; congr 1; apply Fin.ext; dsimp only; rw [rem3Of4_val, ite_eq_left hi]
  · have hge : ¬ ((rem3Of4 d0 i).1 < d0.1) := by rw [rem3Of4_val, ite_eq_right hi]; omega
    rw [dite_eq_right hge]
    congr 1; congr 1; apply Fin.ext; dsimp only; rw [rem3Of4_val, ite_eq_right hi]; omega

/-- Exact bijection decomposing `(E, F) : OrientedSubcube 4 n × OrientedSubcube 1 4` into
`(E1 := E.comp F, d0 := F.dirs 0, other := E.dirs ∘ rem3Of4 d0)`. -/
noncomputable def compSubcube1Equiv (n : ℕ) :
    (OrientedSubcube 4 n × OrientedSubcube 1 4) ≃
      (E1 : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0})) where
  toFun := comp1To
  invFun := comp1Inv
  left_inv := comp1_left_inv
  right_inv := comp1_right_inv

/-! ## Bijection 2: `OrientedSubcube 4 n × Fin 24` -/

lemma face2FixedDirs_disj (idx : Fin 24) :
    (face2FixedDirs idx).1 ≠ (face2Subcube4 idx).dirs 0 ∧
    (face2FixedDirs idx).1 ≠ (face2Subcube4 idx).dirs 1 ∧
    (face2FixedDirs idx).2 ≠ (face2Subcube4 idx).dirs 0 ∧
    (face2FixedDirs idx).2 ≠ (face2Subcube4 idx).dirs 1 ∧
    (face2FixedDirs idx).1 ≠ (face2FixedDirs idx).2 := by
  revert idx; decide

lemma axisPairs4_part (pairIdx : Fin 6) :
    let ac := activeAxisPairs4.getD pairIdx.1 (2, 3)
    let fx := fixedAxisPairs4.getD pairIdx.1 (0, 1)
    ac.1 ≠ ac.2 ∧ fx.1 ≠ ac.1 ∧ fx.1 ≠ ac.2 ∧ fx.2 ≠ ac.1 ∧ fx.2 ≠ ac.2 ∧ fx.1 ≠ fx.2 ∧
      ∀ k : Fin 4, k = ac.1 ∨ k = ac.2 ∨ k = fx.1 ∨ k = fx.2 := by
  revert pairIdx; decide

private lemma face2_inv_idx_eq (idx : Fin 24) :
    4 * (idx.1 / 4) +
      (if (face2Subcube4 idx).base (face2FixedDirs idx).1 then 2 else 0) +
      (if (face2Subcube4 idx).base (face2FixedDirs idx).2 then 1 else 0) = idx.1 := by
  revert idx; decide

private lemma face2_inv_dir_arg (idx : Fin 24) (k : Fin 4) :
    let pairIdx : Fin 6 := ⟨idx.1 / 4, by omega⟩
    let ac := activeAxisPairs4.getD pairIdx.1 (2, 3)
    let fx := fixedAxisPairs4.getD pairIdx.1 (0, 1)
    (if k = ac.1 then (face2Subcube4 idx).dirs 0
     else if k = ac.2 then (face2Subcube4 idx).dirs 1
     else if k = fx.1 then (face2FixedDirs idx).1
     else (face2FixedDirs idx).2) = k := by
  revert idx k; decide

lemma fin24_bound (p : Fin 6) (x y : Bool) :
    4 * p.1 + (if x then 2 else 0) + (if y then 1 else 0) < 24 := by
  revert p x y; decide

def mkDirs4 {n : ℕ} (E2 : OrientedSubcube 2 n) (pairIdx : Fin 6)
    (extDirs : Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs}) : Fin 4 ↪ Fin n :=
  let ac := activeAxisPairs4.getD pairIdx.1 (2, 3)
  let fx := fixedAxisPairs4.getD pairIdx.1 (0, 1)
  let fn : Fin 4 → Fin n := fun k =>
    if k = ac.1 then E2.dirs 0
    else if k = ac.2 then E2.dirs 1
    else if k = fx.1 then (extDirs 0).1
    else (extDirs 1).1
  ⟨fn, by
    intro a b hab
    have hpart := axisPairs4_part pairIdx
    dsimp only [ac, fx] at hpart
    have h01 : E2.dirs 0 ≠ E2.dirs 1 := fun h => by have := E2.dirs.injective h; omega
    have he01 : (extDirs 0).1 ≠ (extDirs 1).1 := fun h => by
      have := extDirs.injective (Subtype.ext h); omega
    have hnot0 : ∀ i : Fin 2, (extDirs 0).1 ≠ E2.dirs i := fun i h => (extDirs 0).2 ⟨i, h.symm⟩
    have hnot1 : ∀ i : Fin 2, (extDirs 1).1 ≠ E2.dirs i := fun i h => (extDirs 1).2 ⟨i, h.symm⟩
    have hf0 : fn ac.1 = E2.dirs 0 := ite_eq_left rfl
    have hf1 : fn ac.2 = E2.dirs 1 := by
      dsimp only [fn]; rw [ite_eq_right hpart.1.symm, ite_eq_left rfl]
    have hf2 : fn fx.1 = (extDirs 0).1 := by
      dsimp only [fn]; rw [ite_eq_right hpart.2.1, ite_eq_right hpart.2.2.1, ite_eq_left rfl]
    have hf3 : fn fx.2 = (extDirs 1).1 := by
      dsimp only [fn]; rw [ite_eq_right hpart.2.2.2.1, ite_eq_right hpart.2.2.2.2.1, ite_eq_right hpart.2.2.2.2.2.1.symm]
    rcases hpart.2.2.2.2.2.2 a with rfl | rfl | rfl | rfl <;>
      rcases hpart.2.2.2.2.2.2 b with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (rw [hf0, hf1] at hab; exact absurd hab h01)
      | (rw [hf1, hf0] at hab; exact absurd hab.symm h01)
      | (rw [hf2, hf3] at hab; exact absurd hab he01)
      | (rw [hf3, hf2] at hab; exact absurd hab.symm he01)
      | (rw [hf0, hf2] at hab; exact absurd hab.symm (hnot0 0))
      | (rw [hf2, hf0] at hab; exact absurd hab (hnot0 0))
      | (rw [hf1, hf2] at hab; exact absurd hab.symm (hnot0 1))
      | (rw [hf2, hf1] at hab; exact absurd hab (hnot0 1))
      | (rw [hf0, hf3] at hab; exact absurd hab.symm (hnot1 0))
      | (rw [hf3, hf0] at hab; exact absurd hab (hnot1 0))
      | (rw [hf1, hf3] at hab; exact absurd hab.symm (hnot1 1))
      | (rw [hf3, hf1] at hab; exact absurd hab (hnot1 1))⟩

def comp2Ext {n : ℕ} (E : OrientedSubcube 4 n) (idx : Fin 24) :
    Fin 2 ↪ {j : Fin n // j ∉ Set.range (E.comp (face2Subcube4 idx)).dirs} :=
  ⟨fun i =>
    if i.1 = 0 then
      ⟨E.dirs (face2FixedDirs idx).1, by
        rintro ⟨a, ha⟩
        have h := E.dirs.injective ha
        have hd := face2FixedDirs_disj idx
        fin_cases a
        · exact hd.1 h.symm
        · exact hd.2.1 h.symm⟩
    else
      ⟨E.dirs (face2FixedDirs idx).2, by
        rintro ⟨a, ha⟩
        have h := E.dirs.injective ha
        have hd := face2FixedDirs_disj idx
        fin_cases a
        · exact hd.2.2.1 h.symm
        · exact hd.2.2.2.1 h.symm⟩,
   fun a b hab => by
    have hd := face2FixedDirs_disj idx
    fin_cases a <;> fin_cases b <;> try rfl
    · exfalso; exact hd.2.2.2.2 (E.dirs.injective (congrArg Subtype.val hab))
    · exfalso; exact hd.2.2.2.2.symm (E.dirs.injective (congrArg Subtype.val hab))⟩

noncomputable def comp2To {n : ℕ} (p : OrientedSubcube 4 n × Fin 24) :
    (E2 : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs})) :=
  ⟨p.1.comp (face2Subcube4 p.2), (⟨p.2.1 / 4, by omega⟩, comp2Ext p.1 p.2)⟩

noncomputable def comp2Inv {n : ℕ}
    (q : (E2 : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs}))) :
    OrientedSubcube 4 n × Fin 24 :=
  let dirsE := mkDirs4 q.1 q.2.1 q.2.2
  let E : OrientedSubcube 4 n :=
    { dirs := dirsE
      base := fun j => if j ∈ Set.range dirsE then false else q.1.base j
      base_false := fun i => by simp }
  let b1 := q.1.base (q.2.2 0).1
  let b2 := q.1.base (q.2.2 1).1
  let idx : Fin 24 := ⟨4 * q.2.1.1 + (if b1 then 2 else 0) + (if b2 then 1 else 0),
    fin24_bound q.2.1 b1 b2⟩
  (E, idx)

lemma comp2_left_inv {n : ℕ} (p : OrientedSubcube 4 n × Fin 24) :
    comp2Inv (comp2To p) = p := by
  rcases p with ⟨E, idx⟩
  dsimp only [comp2Inv, comp2To]
  have hdirsE : mkDirs4 (E.comp (face2Subcube4 idx)) ⟨idx.1 / 4, by omega⟩ (comp2Ext E idx) = E.dirs := by
    refine Function.Embedding.ext fun k => ?_
    change (if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 then E.dirs ((face2Subcube4 idx).dirs 0)
      else if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 then E.dirs ((face2Subcube4 idx).dirs 1)
      else if k = (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).1 then E.dirs (face2FixedDirs idx).1
      else E.dirs (face2FixedDirs idx).2) = E.dirs k
    have harg := face2_inv_dir_arg idx k
    dsimp only at harg
    have hpull :
        (if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 then E.dirs ((face2Subcube4 idx).dirs 0)
         else if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 then E.dirs ((face2Subcube4 idx).dirs 1)
         else if k = (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).1 then E.dirs (face2FixedDirs idx).1
         else E.dirs (face2FixedDirs idx).2) =
        E.dirs (if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 then (face2Subcube4 idx).dirs 0
         else if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 then (face2Subcube4 idx).dirs 1
         else if k = (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).1 then (face2FixedDirs idx).1
         else (face2FixedDirs idx).2) := by split_ifs <;> rfl
    rw [hpull, harg]
  refine Prod.ext (OrientedSubcube.ext hdirsE ?_) ?_
  · ext j
    dsimp only
    rw [hdirsE]
    by_cases hj : j ∈ Set.range E.dirs
    · rcases hj with ⟨i, rfl⟩; rw [ite_eq_left ⟨i, rfl⟩, E.base_false i]
    · rw [ite_eq_right hj]; dsimp only [OrientedSubcube.comp]
      exact E.vertex_other _ (fun i hi => hj ⟨i, hi⟩)
  · apply Fin.ext
    change 4 * (idx.1 / 4) +
      (if E.vertex (face2Subcube4 idx).base (E.dirs (face2FixedDirs idx).1) then 2 else 0) +
      (if E.vertex (face2Subcube4 idx).base (E.dirs (face2FixedDirs idx).2) then 1 else 0) = idx.1
    rw [E.vertex_dirs, E.vertex_dirs]
    exact face2_inv_idx_eq idx

lemma comp2_right_inv {n : ℕ}
    (q : (E2 : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs}))) :
    comp2To (comp2Inv q) = q := by
  rcases q with ⟨E2, pairIdx, extDirs⟩
  set fx := fixedAxisPairs4.getD pairIdx.1 (0, 1)
  set ac := activeAxisPairs4.getD pairIdx.1 (2, 3)
  set b1 := E2.base (extDirs 0).1
  set b2 := E2.base (extDirs 1).1
  set idx : Fin 24 := ⟨4 * pairIdx.1 + (if b1 then 2 else 0) + (if b2 then 1 else 0),
    fin24_bound pairIdx b1 b2⟩
  have hpair_back : idx.1 / 4 = pairIdx.1 := by
    have h : ∀ (p : Fin 6) (x y : Bool), (4 * p.1 + (if x then 2 else 0) + (if y then 1 else 0)) / 4 = p.1 := by
      decide
    exact h pairIdx b1 b2
  have hb1_back : decide ((idx.1 / 2) % 2 = 1) = b1 := by
    have h : ∀ (p : Fin 6) (x y : Bool),
        decide (((4 * p.1 + (if x then 2 else 0) + (if y then 1 else 0)) / 2) % 2 = 1) = x := by
      decide
    exact h pairIdx b1 b2
  have hb2_back : decide (idx.1 % 2 = 1) = b2 := by
    have h : ∀ (p : Fin 6) (x y : Bool),
        decide ((4 * p.1 + (if x then 2 else 0) + (if y then 1 else 0)) % 2 = 1) = y := by
      decide
    exact h pairIdx b1 b2
  have hpart := axisPairs4_part pairIdx
  dsimp only [ac, fx] at hpart
  set dirsE := mkDirs4 E2 pairIdx extDirs
  set E : OrientedSubcube 4 n := (comp2Inv ⟨E2, (pairIdx, extDirs)⟩).1
  have hd0 : dirsE ac.1 = E2.dirs 0 := ite_eq_left rfl
  have hd1 : dirsE ac.2 = E2.dirs 1 := by
    change (if ac.2 = ac.1 then E2.dirs 0 else if ac.2 = ac.2 then E2.dirs 1
      else if ac.2 = fx.1 then (extDirs 0).1 else (extDirs 1).1) = E2.dirs 1
    rw [ite_eq_right hpart.1.symm, ite_eq_left rfl]
  have hd2 : dirsE fx.1 = (extDirs 0).1 := by
    change (if fx.1 = ac.1 then E2.dirs 0 else if fx.1 = ac.2 then E2.dirs 1
      else if fx.1 = fx.1 then (extDirs 0).1 else (extDirs 1).1) = (extDirs 0).1
    rw [ite_eq_right hpart.2.1, ite_eq_right hpart.2.2.1, ite_eq_left rfl]
  have hd3 : dirsE fx.2 = (extDirs 1).1 := by
    change (if fx.2 = ac.1 then E2.dirs 0 else if fx.2 = ac.2 then E2.dirs 1
      else if fx.2 = fx.1 then (extDirs 0).1 else (extDirs 1).1) = (extDirs 1).1
    rw [ite_eq_right hpart.2.2.2.1, ite_eq_right hpart.2.2.2.2.1, ite_eq_right hpart.2.2.2.2.2.1.symm]
  have hE2 : E.comp (face2Subcube4 idx) = E2 := by
    refine OrientedSubcube.ext ?_ ?_
    · refine Function.Embedding.ext fun i => ?_
      fin_cases i
      · change dirsE (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 = E2.dirs 0
        rw [hpair_back]; exact hd0
      · change dirsE (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 = E2.dirs 1
        rw [hpair_back]; exact hd1
    · ext j
      dsimp only [OrientedSubcube.comp]
      by_cases hj : j ∈ Set.range dirsE
      · rcases hj with ⟨k, rfl⟩
        have hEd : E.dirs = dirsE := rfl
        rw [← hEd, E.vertex_dirs, hEd]
        dsimp only [face2Subcube4]
        rw [hpair_back, hb1_back, hb2_back]
        rcases hpart.2.2.2.2.2.2 k with rfl | rfl | rfl | rfl
        · rw [hd0, ite_eq_right hpart.2.1.symm, ite_eq_right hpart.2.2.2.1.symm]; exact (E2.base_false 0).symm
        · rw [hd1, ite_eq_right hpart.2.2.1.symm, ite_eq_right hpart.2.2.2.2.1.symm]; exact (E2.base_false 1).symm
        · rw [hd2, ite_eq_left rfl]
        · rw [hd3, ite_eq_right hpart.2.2.2.2.2.1.symm, ite_eq_left rfl]
      · have hEd : E.dirs = dirsE := rfl
        rw [E.vertex_other _ (fun k hk => hj ⟨k, hEd ▸ hk⟩)]
        dsimp only [E, comp2Inv]
        exact ite_eq_right hj
  change (⟨E.comp (face2Subcube4 idx), ((⟨idx.1 / 4, by omega⟩ : Fin 6), comp2Ext E idx)⟩ :
      (t : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range t.dirs}))) =
    ⟨E2, (pairIdx, extDirs)⟩
  have hpair_fin : (⟨idx.1 / 4, by omega⟩ : Fin 6) = pairIdx := Fin.ext hpair_back
  refine sigma_prod_emb_ext (P := fun t : OrientedSubcube 2 n => {j : Fin n // j ∉ Set.range t.dirs})
    hE2 hpair_fin fun i => ?_
  refine (Subtype.heq_iff_coe_eq (fun j => by rw [hE2])).mpr ?_
  fin_cases i
  · change dirsE (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).1 = (extDirs 0).1
    rw [hpair_back]; exact hd2
  · change dirsE (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).2 = (extDirs 1).1
    rw [hpair_back]; exact hd3

/-- Exact bijection decomposing `(E, idx) : OrientedSubcube 4 n × Fin 24` into
`(E2 := E.comp (face2Subcube4 idx), pairIdx := idx / 4, extDirs := (E.dirs d1, E.dirs d2))`. -/
noncomputable def compFace2Equiv (n : ℕ) :
    (OrientedSubcube 4 n × Fin 24) ≃
      (E2 : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs})) where
  toFun := comp2To
  invFun := comp2Inv
  left_inv := comp2_left_inv
  right_inv := comp2_right_inv

/-! ## Exact edge double counting -/

/-- Exact edge sum over all oriented `Q₄`-subcubes:
`∑ E : OrientedSubcube 4 n, edgeCount (E.pullback G) = 4 * (n-1)(n-2)(n-3) * edgeCount G`. -/
theorem sum_oriented4_edgeCount {n : ℕ} {G : SimpleGraph (QVert n)} [DecidableRel G.Adj]
    (hG : G ≤ hypercubeGraph n) :
    (∑ E : OrientedSubcube 4 n, edgeCount (E.pullback G)) =
      4 * (n - 1).descFactorial 3 * edgeCount G := by
  have heq_in : ∀ E : OrientedSubcube 4 n,
      edgeCount (E.pullback G) =
      ∑ F : OrientedSubcube 1 4,
        if G.Adj (E.comp F).base (flipCoord (E.comp F).base ((E.comp F).dirs 0)) then 1 else 0 := by
    intro E
    have hE_le : E.pullback G ≤ hypercubeGraph 4 := pullback_le_hypercube E hG
    rw [edgeCount_eq_card_oriented1 hE_le, Finset.card_filter]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp only [OrientedSubcube.comp, OrientedSubcube.pullback, Function.Embedding.trans_apply,
      E.vertex_flip, SimpleGraph.comap_adj]
  simp_rw [heq_in]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compSubcube1Equiv n)
    (fun p => if G.Adj (p.1.comp p.2).base (flipCoord (p.1.comp p.2).base ((p.1.comp p.2).dirs 0)) then 1 else 0)
    (fun q => if G.Adj q.1.base (flipCoord q.1.base (q.1.dirs 0)) then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hfib : ∀ E1 : OrientedSubcube 1 n,
      (∑ x : Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0}),
        if G.Adj E1.base (flipCoord E1.base (E1.dirs 0)) then (1 : ℕ) else 0) =
      4 * (n - 1).descFactorial 3 *
        (if G.Adj E1.base (flipCoord E1.base (E1.dirs 0)) then 1 else 0) := by
    intro E1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique, smul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum, ← Finset.card_filter, ← edgeCount_eq_card_oriented1 hG]

/-- The two-face extension score averaged over marked four-cubes is bounded below
by the diagonal loss of a Gram kernel. -/
theorem sum_squareFlags_ge {n : ℕ}
    (score : OrientedSubcube 2 n → Fin n → Fin n → ℤ) (D : ℤ)
    (hpsd : ∀ E2 : OrientedSubcube 2 n,
      0 ≤ ∑ a : {j : Fin n // j ∉ Set.range E2.dirs},
        ∑ b : {j : Fin n // j ∉ Set.range E2.dirs}, score E2 b.1 a.1)
    (hdiag_entry : ∀ E2 c, score E2 c c ≤ D) :
    -(6 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * D) ≤
      ∑ E : OrientedSubcube 4 n, ∑ idx : Fin 24,
        score (E.comp (face2Subcube4 idx)) (E.dirs (face2FixedDirs idx).2)
          (E.dirs (face2FixedDirs idx).1) := by
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compFace2Equiv n)
    (fun p => score (p.1.comp (face2Subcube4 p.2)) (p.1.dirs (face2FixedDirs p.2).2) (p.1.dirs (face2FixedDirs p.2).1))
    (fun q => score q.1 (q.2.2 1).1 (q.2.2 0).1) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hcard_compl : ∀ E2 : OrientedSubcube 2 n,
      Fintype.card {j : Fin n // j ∉ Set.range E2.dirs} = n - 2 := by
    intro E2
    have hrange : (Finset.univ.image E2.dirs).card = 2 := by
      rw [Finset.card_image_of_injective _ E2.dirs.injective, Finset.card_fin]
    have hfilt : (Finset.univ.filter fun j : Fin n => j ∉ Set.range E2.dirs) =
        Finset.univ \ Finset.univ.image E2.dirs := by
      ext j; simp [Set.mem_range]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hrange]
  have hper_E2 : ∀ E2 : OrientedSubcube 2 n,
      -((n - 2 : ℕ) : ℤ) * D ≤
        ∑ ext : Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs},
          score E2 (ext 1).1 (ext 0).1 := by
    intro E2
    set S := {j : Fin n // j ∉ Set.range E2.dirs}
    -- Bijection between `Fin 2 ↪ S` and `{(a, b) : S × S | a ≠ b}`
    have hsum_off :
        ∑ ext : Fin 2 ↪ S, score E2 (ext 1).1 (ext 0).1 =
        (∑ a : S, ∑ b : S, score E2 b.1 a.1) -
        (∑ a : S, score E2 a.1 a.1) := by
      have hbij :
          ∑ ext : Fin 2 ↪ S, score E2 (ext 1).1 (ext 0).1 =
          ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            score E2 p.2.1 p.1.1 := by
        refine Finset.sum_bij (fun ext _ => (ext 0, ext 1)) ?_ ?_ ?_ ?_
        · intro ext _
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun h => by have := ext.injective h; omega⟩
        · intro e1 _ e2 _ hab
          rcases Prod.mk.inj hab with ⟨h0, h1⟩
          exact Function.Embedding.ext fun i => by fin_cases i; exact h0; exact h1
        · intro p hp
          rw [Finset.mem_filter] at hp
          refine ⟨⟨fun i => if i.1 = 0 then p.1 else p.2, fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp_all⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have hsplit :
          (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            score E2 p.2.1 p.1.1) +
          (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2),
            score E2 p.2.1 p.1.1) =
          ∑ a : S, ∑ b : S, score E2 b.1 a.1 := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        have hunion :
            (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2) ∪
            (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2) = Finset.univ := by
          ext p; simp [em']
        rw [hunion, Fintype.sum_prod_type]
      have hdiag :
          (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2),
            score E2 p.2.1 p.1.1) =
          ∑ a : S, score E2 a.1 a.1 := by
        symm
        refine Finset.sum_bij (fun a _ => (a, a))
          (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
          (fun p hp => by
            rw [Finset.mem_filter] at hp
            exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2⟩)
          (fun _ _ => rfl)
      linarith
    have hpsd_local := hpsd E2
    have hdiag_le : ∑ a : S, score E2 a.1 a.1 ≤
        ((n - 2 : ℕ) : ℤ) * D := by
      calc ∑ a : S, score E2 a.1 a.1
          ≤ ∑ _a : S, D :=
            Finset.sum_le_sum fun a _ => hdiag_entry E2 a.1
        _ = (Fintype.card S : ℤ) * D := by simp
        _ = ((n - 2 : ℕ) : ℤ) * D := by rw [hcard_compl E2]
    linarith
  have hsum_all :
      ∑ E2 : OrientedSubcube 2 n, ∑ _p : Fin 6,
        ∑ ext : Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs},
          score E2 (ext 1).1 (ext 0).1 ≥
      -(6 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * D) := by
    calc -(6 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * D)
        = ∑ _E2 : OrientedSubcube 2 n, ∑ _p : Fin 6, -((n - 2 : ℕ) : ℤ) * D := by
          simp; ring
      _ ≤ ∑ E2 : OrientedSubcube 2 n, ∑ _p : Fin 6,
            ∑ ext : Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs},
              score E2 (ext 1).1 (ext 0).1 :=
          Finset.sum_le_sum fun E2 _ => Finset.sum_le_sum fun _ _ => hper_E2 E2
  simpa only [Fintype.sum_prod_type] using hsum_all

private lemma fin3_third (a b : Fin 3) (h : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ k : Fin 3, k = a ∨ k = b ∨ k = c := by
  revert a b; decide

/-- The ordered one-face extension score over marked four-cubes has the exact
complementary-axis multiplicity and the corresponding Gram diagonal loss. -/
theorem sum_edgeFlags_ge {n : ℕ} (hn : 4 ≤ n)
    (score : OrientedSubcube 1 n → Fin n → Fin n → ℤ) (D : ℤ)
    (hpsd : ∀ E1 : OrientedSubcube 1 n,
      0 ≤ ∑ a : {j : Fin n // j ≠ E1.dirs 0},
        ∑ b : {j : Fin n // j ≠ E1.dirs 0}, score E1 a.1 b.1)
    (hdiag_entry : ∀ E1 c, score E1 c c ≤ D) :
    -(24 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) *
        (Fintype.card (OrientedSubcube 1 n) : ℤ) * D) ≤
      ∑ E : OrientedSubcube 4 n, ∑ F : OrientedSubcube 1 4,
        ∑ cA : Fin 4, ∑ cB : Fin 4,
          if cA ≠ F.dirs 0 ∧ cB ≠ F.dirs 0 ∧ cA ≠ cB then
            score (E.comp F) (E.dirs cA) (E.dirs cB)
          else 0 := by
  have hre :
      (∑ E : OrientedSubcube 4 n, ∑ F : OrientedSubcube 1 4,
        ∑ cA : Fin 4, ∑ cB : Fin 4,
          if cA ≠ F.dirs 0 ∧ cB ≠ F.dirs 0 ∧ cA ≠ cB then
            score (E.comp F) (E.dirs cA) (E.dirs cB)
          else 0) =
      ∑ E1 : OrientedSubcube 1 n, ∑ _d0 : Fin 4,
        ∑ other : Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0},
          ∑ iA : Fin 3, ∑ iB : Fin 3,
            if iA ≠ iB then
              score E1 (other iA).1 (other iB).1
            else 0 := by
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compSubcube1Equiv n) _
      (fun q => ∑ iA : Fin 3, ∑ iB : Fin 3,
        if iA ≠ iB then
          score q.1 (q.2.2 iA).1 (q.2.2 iB).1
        else 0)
      (fun p => by
        rcases p with ⟨E, F⟩
        dsimp only [compSubcube1Equiv, comp1To, comp1Other, Equiv.coe_fn_mk]
        -- Bijection between `{c : Fin 4 | c ≠ F.dirs 0}` and `Fin 3` via `rem3Of4 (F.dirs 0)`
        have hrem_bij : ∀ f : Fin 4 → ℤ,
            (∑ c : Fin 4, if c ≠ F.dirs 0 then f c else 0) =
            ∑ i : Fin 3, f (rem3Of4 (F.dirs 0) i) := by
          intro f
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun i _ => rem3Of4 (F.dirs 0) i) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i _
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun h => ?_⟩
            have hv := congrArg Fin.val h; rw [rem3Of4_val] at hv; split_ifs at hv <;> omega
          · intro a _ b _ h; exact (rem3Of4 (F.dirs 0)).injective h
          · intro c hc
            rw [Finset.mem_filter] at hc
            have hne : c.1 ≠ (F.dirs 0).1 := fun h => hc.2 (Fin.ext h)
            by_cases hlt : c.1 < (F.dirs 0).1
            · refine ⟨⟨c.1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
              rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
            · refine ⟨⟨c.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
              rw [rem3Of4_val]; dsimp only; rw [ite_eq_right (by omega)]; omega
        have hlhs_rw :
            (∑ cA : Fin 4, ∑ cB : Fin 4,
              if cA ≠ F.dirs 0 ∧ cB ≠ F.dirs 0 ∧ cA ≠ cB then
                score (E.comp F) (E.dirs cA) (E.dirs cB)
              else 0) =
            ∑ cA : Fin 4, if cA ≠ F.dirs 0 then
              (∑ cB : Fin 4, if cB ≠ F.dirs 0 then
                if cA ≠ cB then
                  score (E.comp F) (E.dirs cA) (E.dirs cB)
                else 0 else 0) else 0 := by
          refine Finset.sum_congr rfl fun cA _ => ?_
          by_cases hA : cA ≠ F.dirs 0
          · rw [ite_eq_left hA]; refine Finset.sum_congr rfl fun cB _ => by
              by_cases hB : cB ≠ F.dirs 0 <;> simp [hA, hB]
          · rw [ite_eq_right hA]; exact Finset.sum_eq_zero fun cB _ => by simp [hA]
        rw [hlhs_rw, hrem_bij]
        refine Finset.sum_congr rfl fun iA _ => ?_
        rw [hrem_bij]
        refine Finset.sum_congr rfl fun iB _ => ?_
        simp only [(rem3Of4 (F.dirs 0)).injective.ne_iff]
        rfl)]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  -- Now for each fixed `E1`, swap the `(iA, iB)` and `other` sums!
  have hper_E1 : ∀ E1 : OrientedSubcube 1 n,
      -(6 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * D) ≤
        ∑ other : Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0},
          ∑ iA : Fin 3, ∑ iB : Fin 3,
            if iA ≠ iB then
              score E1 (other iA).1 (other iB).1
            else 0 := by
    intro E1
    set S := {j : Fin n // j ≠ E1.dirs 0}
    have hcardS : Fintype.card S = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    -- For each fixed `(iA ≠ iB)` in `Fin 3`, summing over `other : Fin 3 ↪ S` hits each distinct
    -- pair `(a ≠ b) ∈ S × S` exactly `n - 3` times!
    have hpair_count : ∀ (iA iB : Fin 3), iA ≠ iB →
        (∑ other : Fin 3 ↪ S, score E1 (other iA).1 (other iB).1) =
        ((n - 3 : ℕ) : ℤ) *
          ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            score E1 p.1.1 p.2.1 := by
      intro iA iB hAB
      obtain ⟨iC, hAC, hBC, hcov3⟩ := fin3_third iA iB hAB
      -- Bijection `(Fin 3 ↪ S) ≃ (p : {p : S × S // p.1 ≠ p.2}) × {c : S // c ≠ p.1.1 ∧ c ≠ p.1.2}`
      let eq3 : (Fin 3 ↪ S) ≃ (p : {p : S × S // p.1 ≠ p.2}) × {c : S // c ≠ p.1.1 ∧ c ≠ p.1.2} :=
        { toFun := fun other =>
            ⟨⟨(other iA, other iB), fun h => hAB (other.injective h)⟩,
             ⟨other iC, fun h => hAC (other.injective h), fun h => hBC (other.injective h)⟩⟩
          invFun := fun q =>
            ⟨fun k => if k = iA then q.1.1.1 else if k = iB then q.1.1.2 else q.2.1,
             fun x y hxy => by
              rcases hcov3 x with rfl | rfl | rfl <;> rcases hcov3 y with rfl | rfl | rfl <;>
                simp only [↓reduceIte, hAB.symm, hAC, hBC] at hxy
              all_goals first
                | rfl
                | exact absurd hxy q.1.2
                | exact absurd hxy.symm q.1.2
                | exact absurd hxy.symm q.2.2.1
                | exact absurd hxy q.2.2.1
                | exact absurd hxy.symm q.2.2.2
                | exact absurd hxy q.2.2.2⟩
          left_inv := fun other => by
            ext k; rcases hcov3 k with rfl | rfl | rfl <;> simp [hAB.symm, hAC, hBC]
          right_inv := fun q => by
            rcases q with ⟨⟨⟨a, b⟩, hab⟩, ⟨c, hc⟩⟩
            refine Sigma.ext (Subtype.ext (Prod.ext (by simp) (by simp [hAB.symm]))) ?_
            refine (Subtype.heq_iff_coe_eq (fun x => by simp [hAB.symm])).mpr ?_
            simp [hAC, hBC] }
      rw [Fintype.sum_equiv eq3
        (fun other => score E1 (other iA).1 (other iB).1)
        (fun q => score E1 q.1.1.1.1 q.1.1.2.1)
        (fun _ => rfl), Fintype.sum_sigma]
      have hcard_c : ∀ p : {p : S × S // p.1 ≠ p.2},
          Fintype.card {c : S // c ≠ p.1.1 ∧ c ≠ p.1.2} = n - 3 := by
        intro p
        have hfilt : (Finset.univ.filter fun c : S => c ≠ p.1.1 ∧ c ≠ p.1.2) =
            Finset.univ \ ({p.1.1, p.1.2} : Finset S) := by ext c; simp
        rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          hcardS, Finset.card_pair p.2]
        omega
      simp_rw [Finset.sum_const, Finset.card_univ, hcard_c, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      symm
      exact Finset.sum_subtype (Finset.univ.filter fun p : S × S => p.1 ≠ p.2)
        (fun p => by simp)
        (fun p => score E1 p.1.1 p.2.1)
    -- Swap sums and collect the `6` pairs `(iA ≠ iB)` in `Fin 3 × Fin 3`
    have hswap :
        (∑ other : Fin 3 ↪ S, ∑ iA : Fin 3, ∑ iB : Fin 3,
          if iA ≠ iB then score E1 (other iA).1 (other iB).1 else 0) =
        6 * ((n - 3 : ℕ) : ℤ) *
          ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            score E1 p.1.1 p.2.1 := by
      have h1 : ∀ f : (Fin 3 ↪ S) → Fin 3 → Fin 3 → ℤ,
          (∑ other : Fin 3 ↪ S, ∑ iA : Fin 3, ∑ iB : Fin 3, f other iA iB) =
          ∑ iA : Fin 3, ∑ iB : Fin 3, ∑ other : Fin 3 ↪ S, f other iA iB := fun f => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun iA _ => Finset.sum_comm
      rw [h1]
      have hinner : ∀ iA iB : Fin 3,
          (∑ other : Fin 3 ↪ S,
            if iA ≠ iB then score E1 (other iA).1 (other iB).1 else 0) =
          if iA ≠ iB then
            ((n - 3 : ℕ) : ℤ) *
              ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
                score E1 p.1.1 p.2.1
          else 0 := by
        intro iA iB
        by_cases h : iA ≠ iB
        · rw [ite_eq_left h]; simp_rw [ite_eq_left h]; exact hpair_count iA iB h
        · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun _ _ => ite_eq_right h
      simp_rw [hinner, Fin.sum_univ_three]
      rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
          ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
          ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
      ring
    rw [hswap]
    -- Bound the off-diagonal sum using Gram nonnegativity and the diagonal bound.
    have hoff_ge : -((n - 1 : ℕ) : ℤ) * D ≤
        ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
          score E1 p.1.1 p.2.1 := by
      have hsplit :
          (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            score E1 p.1.1 p.2.1) +
          (∑ a : S, score E1 a.1 a.1) =
          ∑ a : S, ∑ b : S, score E1 a.1 b.1 := by
        have hdiag :
            (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2),
              score E1 p.1.1 p.2.1) =
            ∑ a : S, score E1 a.1 a.1 := by
          symm
          refine Finset.sum_bij (fun a _ => (a, a))
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1)
            (fun p hp => by rw [Finset.mem_filter] at hp; exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2⟩)
            (fun _ _ => rfl)
        rw [← hdiag, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        have hunion :
            (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2) ∪
            (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2) = Finset.univ := by
          ext p; simp [em']
        rw [hunion, Fintype.sum_prod_type]
      have hpsd_local := hpsd E1
      have hdiag_le : ∑ a : S, score E1 a.1 a.1 ≤
          ((n - 1 : ℕ) : ℤ) * D := by
        calc ∑ a : S, score E1 a.1 a.1
            ≤ ∑ _a : S, D :=
              Finset.sum_le_sum fun a _ => hdiag_entry E1 a.1
          _ = (Fintype.card S : ℤ) * D := by simp
          _ = ((n - 1 : ℕ) : ℤ) * D := by rw [hcardS]
      linarith
    have hcoeff : (0 : ℤ) ≤ 6 * ((n - 3 : ℕ) : ℤ) := by positivity
    nlinarith
  rw [hre]
  calc -(24 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) *
        (Fintype.card (OrientedSubcube 1 n) : ℤ) * D)
      = ∑ _E1 : OrientedSubcube 1 n, ∑ _d0 : Fin 4,
          -(6 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * D) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun E1 _ => Finset.sum_le_sum fun _ _ => hper_E1 E1

end TruthMines.Core.Combinatorics.Hypercube
