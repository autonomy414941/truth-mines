/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PhysicalBlocking
public import Mathlib.Data.List.Chain

/-!
# Exact compact-cochain support and norm data

The certificate indices enumerate all positively oriented faces based
in the five-by-five-by-five-by-five integer box. The decoded faces are
literal infinite-lattice faces. No periodic identification or aliasing
is made. The norms below sum the actual cochain coefficients squared
or in absolute value, with a finite support witness.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

abbrev FaceIndex := Fin 3750
abbrev FaceData := List (FaceIndex × ℤ)

/-- The six increasing axis pairs, in lexicographic order. -/
def planeCode : Fin 6 → Plane :=
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
    ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩]

theorem planeCode_injective : Function.Injective planeCode := by decide

theorem planeCode_surjective : Function.Surjective planeCode := by decide

/-- The last digit specifies the plane; the four preceding base-five digits
specify the coordinates shifted from `[-1,3]`. -/
def decodeFace (n : FaceIndex) : FaceZ4 :=
  (fun j => (n.val / (6*5^(3-j.val)) % 5 : ℕ) - (1 : ℤ),
    planeCode ⟨n.val%6,by omega⟩)

theorem decodeFace_injective : Function.Injective decodeFace := by
  intro a b h
  have h0 := congrFun (congrArg Prod.fst h) 0
  have h1 := congrFun (congrArg Prod.fst h) 1
  have h2 := congrFun (congrArg Prod.fst h) 2
  have h3 := congrFun (congrArg Prod.fst h) 3
  have hp' : planeCode ⟨a.val%6,by omega⟩ = planeCode ⟨b.val%6,by omega⟩ :=
    congrArg Prod.snd h
  have hp := congrArg Fin.val (planeCode_injective hp')
  norm_num [decodeFace] at h0 h1 h2 h3
  change a.val%6=b.val%6 at hp
  apply Fin.ext
  omega

def faceTerms (t : FaceData) : Terms FaceZ4 :=
  t.map fun p => (decodeFace p.1,p.2)

/-- Each face of an integer box must stay inside the box, including
the two forward directions of that face. -/
def inBox (hi : SiteZ4) (p : FaceZ4) : Prop :=
  ∀ i, -1 ≤ p.1 i ∧ p.1 i ≤ hi i ∧
    ((i = p.2.val.1 ∨ i = p.2.val.2) → p.1 i < hi i)

instance (hi : SiteZ4) (p : FaceZ4) : Decidable (inBox hi p) := by
  unfold inBox
  infer_instance

theorem inBox_cochain {hi : SiteZ4} {t : FaceData}
    (h : t.all (fun p => decide (inBox hi (decodeFace p.1))) = true)
    (den : ℚ) {p : FaceZ4} (hp : cochain (faceTerms t) den p ≠ 0) :
    inBox hi p := by
  have hm : p ∈ ((faceTerms t).map Prod.fst).toFinset := cochain_supported _ _ hp
  have hh : p ∈ t.map (fun x => decodeFace x.1) := by
    simpa [faceTerms,List.map_map,Function.comp_def] using hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
  exact of_decide_eq_true ((List.all_eq_true.mp h) q hq)

/-- Strict index ordering certifies that each face occurs only once. -/
theorem faceTerms_nodup {t : FaceData}
    (h : (t.map Prod.fst).IsChain (· < ·)) :
    ((faceTerms t).map Prod.fst).Nodup := by
  have hn : (t.map Prod.fst).Nodup :=
    (List.isChain_iff_pairwise.mp h).imp (fun hlt => ne_of_lt hlt)
  simpa [faceTerms,List.map_map,Function.comp_def] using hn.map decodeFace_injective

section Norms

variable {E : Type*} [DecidableEq E]

private theorem coefficient_cons (p : E × ℤ) (t : Terms E) (e : E) :
    coefficient (p::t) e = (if p.1=e then (p.2 : ℚ) else 0) + coefficient t e := by
  by_cases h : p.1=e <;> simp [coefficient,h]

def cochainL2Sq (t : Terms E) (den : ℚ) : ℚ :=
  ∑ e ∈ (t.map Prod.fst).toFinset, (cochain t den e)^2

def cochainL1 (t : Terms E) (den : ℚ) : ℚ :=
  ∑ e ∈ (t.map Prod.fst).toFinset, |cochain t den e|

def sumSqNumerator (t : Terms E) : ℤ := (t.map fun p => p.2^2).sum

def sumAbsNumerator (t : Terms E) : ℤ := (t.map fun p => |p.2|).sum

theorem cochainL2Sq_eq_of_nodup (t : Terms E) (den : ℚ)
    (hn : (t.map Prod.fst).Nodup) :
    cochainL2Sq t den = (sumSqNumerator t : ℚ) / den^2 := by
  induction t with
  | nil => simp [cochainL2Sq,sumSqNumerator]
  | cons p t ih =>
    have hh := List.nodup_cons.mp hn
    change p.1 ∉ t.map Prod.fst ∧ (t.map Prod.fst).Nodup at hh
    unfold cochainL2Sq
    rw [List.map_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hh.1)]
    have hhead : cochain (p::t) den p.1 = (p.2 : ℚ)/den := by
      simp [cochain,coefficient_cons,coefficient_eq_zero_of_notMem _ _ hh.1]
    have htail : (∑ e ∈ (t.map Prod.fst).toFinset, (cochain (p::t) den e)^2) =
        cochainL2Sq t den := by
      apply Finset.sum_congr rfl
      intro e he
      have hp : p.1 ≠ e := fun hp => hh.1 (by simpa [hp] using he)
      simp [cochain,coefficient_cons,hp]
    rw [hhead,htail,ih hh.2]
    simp only [div_pow,sumSqNumerator,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_pow,
      add_div]

theorem cochainL1_eq_of_nodup (t : Terms E) (den : ℚ) (hd : 0 ≤ den)
    (hn : (t.map Prod.fst).Nodup) :
    cochainL1 t den = (sumAbsNumerator t : ℚ) / den := by
  induction t with
  | nil => simp [cochainL1,sumAbsNumerator]
  | cons p t ih =>
    have hh := List.nodup_cons.mp hn
    change p.1 ∉ t.map Prod.fst ∧ (t.map Prod.fst).Nodup at hh
    unfold cochainL1
    rw [List.map_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hh.1)]
    have hhead : cochain (p::t) den p.1 = (p.2 : ℚ)/den := by
      simp [cochain,coefficient_cons,coefficient_eq_zero_of_notMem _ _ hh.1]
    have htail : (∑ e ∈ (t.map Prod.fst).toFinset, |cochain (p::t) den e|) =
        cochainL1 t den := by
      apply Finset.sum_congr rfl
      intro e he
      have hp : p.1 ≠ e := fun hp => hh.1 (by simpa [hp] using he)
      simp [cochain,coefficient_cons,hp]
    rw [hhead,htail,ih hh.2]
    simp only [abs_div,abs_of_nonneg hd,sumAbsNumerator,List.map_cons,List.sum_cons,
      Int.cast_add,Int.cast_abs,add_div]

end Norms

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
