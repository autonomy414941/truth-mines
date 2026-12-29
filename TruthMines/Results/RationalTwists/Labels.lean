module

public import TruthMines.Results.RationalTwists.Sieve

/-!
# Signed labels in a truncated box

Each nonzero binary-form value has exactly one decomposition d y²
with d squarefree and y positive. We take the image of the parameter
set under this label, so that each signed twist counts once.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open IntegralTwists (Exact exact_signed exists_exact free_ne_zero)

def extraction (a : ℕ) :=
  if h : a ≠ 0 then (exists_exact h (by decide : 2 ≠ 0)).choose else 1

lemma extraction_spec {a : ℕ} (h : a ≠ 0) : 0 < extraction a ∧ Exact 2 (extraction a) a := by
  rw [extraction,dite_eq_left h]
  exact (exists_exact h (by decide : 2 ≠ 0)).choose_spec

def label (F : ℤ[X]) (n : ℕ) (p : Point) :=
  form F n p / (extraction (form F n p).natAbs : ℤ)^2

variable {F : ℤ[X]} {n y v T : ℕ} {d : ℤ} {p q : Point} {L X : ℝ} {f : Pullback F}

lemma label_eq (hy : 0 < y) (hd : Free 2 d.natAbs) (he : form F n p = d*(y:ℤ)^2) :
    label F n p = d := by
  have ha := (exact_signed hy).mpr ⟨d,hd,he⟩
  have hx := extraction_spec ha.1
  rw [label,exact_unique hx.1 hy hx.2 ha,he,Int.mul_ediv_cancel _ (by positivity)]

lemma label_spec (hy : 0 < y) (he : Exact 2 y (form F n p).natAbs) :
    Free 2 (label F n p).natAbs ∧ form F n p = label F n p * (y:ℤ)^2 := by
  obtain ⟨d,hd,h⟩ := (exact_signed hy).mp he
  rwa [label_eq hy hd h,and_iff_right hd]

lemma size_iff (hy : 0 < y) (he : form F n p = d*(y:ℤ)^2) :
    |(form F n p : ℝ)| ≤ X^n*(y:ℝ)^2 ↔ |(d : ℝ)| ≤ X^n := by
  rw [he,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_of_nonneg (sq_nonneg (y : ℝ)),
    mul_le_mul_iff_left₀ (by positivity)]

lemma witness_of_label (hr : regular f p) (hh : ht p ≤ L*X)
    (hy : 0 < y) (hd : Free 2 d.natAbs) (hb : |(d:ℝ)| ≤ X^n)
    (he : form F n p = d*(y:ℤ)^2) : witness f n L X y p :=
  ⟨hr,hh,(exact_signed hy).mpr ⟨d,hd,he⟩,(size_iff hy he).mpr hb⟩

lemma witness_info (hy : 0 < y) (hp : witness f n L X y p) :
    Free 2 (label F n p).natAbs ∧ |(label F n p : ℝ)| ≤ X^n ∧
      form F n p = label F n p * (y:ℤ)^2 := by
  obtain ⟨hd,he⟩ := label_spec hy hp.2.2.1
  exact ⟨hd,(size_iff hy he).mp hp.2.2.2,he⟩

def candidates (f : Pullback F) (n T : ℕ) (L X : ℝ) :=
  (square (L*X)).filter (fun p => ∃ y ∈ factors T, witness f n L X y p)

def truncated (f : Pullback F) (n T : ℕ) (L X : ℝ) :=
  (candidates f n T L X).image (label F n)

lemma mem_candidates :
    p ∈ candidates f n T L X ↔ ∃ y ∈ factors T, witness f n L X y p := by
  rw [candidates,mem_filter,mem_square]
  exact and_iff_right_of_imp (by rintro ⟨_,_,h⟩; exact h.2.1)

lemma candidate_info (hp : p ∈ candidates f n T L X) :
    regular f p ∧ ht p ≤ L*X ∧ Free 2 (label F n p).natAbs ∧ |(label F n p : ℝ)| ≤ X^n ∧
      ∃ y ∈ factors T, form F n p = label F n p * (y:ℤ)^2 := by
  obtain ⟨y,hy,h⟩ := mem_candidates.mp hp
  obtain ⟨hd,hb,he⟩ := witness_info (factor_pos hy) h
  exact ⟨h.1,h.2.1,hd,hb,y,hy,he⟩

lemma mem_truncated : d ∈ truncated f n T L X ↔
    Free 2 d.natAbs ∧ |(d:ℝ)| ≤ X^n ∧ ∃ p, regular f p ∧ ht p ≤ L*X ∧
      ∃ y ∈ factors T, form F n p = d*(y:ℤ)^2 := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hr,hh,hd,hb,h'⟩ := candidate_info hp
    exact ⟨hd,hb,p,hr,hh,h'⟩
  rintro ⟨hd,hb,p,hr,hh,y,hy,he⟩
  exact mem_image.mpr ⟨p,mem_candidates.mpr ⟨y,hy,witness_of_label hr hh (factor_pos hy) hd hb he⟩,
    label_eq (factor_pos hy) hd he⟩

lemma candidate_repeat (hp : p ∈ candidates f n T L X) (hq : q ∈ candidates f n T L X)
    (he : label F n p = label F n q) :
    ∃ y ∈ factors T, ∃ v ∈ factors T, repeatAt F n y v p q := by
  obtain ⟨_,_,hd,_,y,hy,h⟩ := candidate_info hp
  obtain ⟨_,_,_,_,v,hv,h'⟩ := candidate_info hq
  rw [← he] at h'
  exact ⟨y,hy,v,hv,_,Int.natAbs_ne_zero.mp (free_ne_zero hd),h,h'⟩

end RationalTwists
