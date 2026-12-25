module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.TraceWords
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finite-degree trace polynomial spaces

Absolute total exponent gives a finite-dimensional filtration of actual
class functions. Zero powers are constants; the exact cut-and-join
Casimir preserves each filtration space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

/-- Total absolute exponent of a signed trace word. -/
def wordDegree (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

@[simp] theorem wordDegree_nil : wordDegree [] = 0 := rfl
@[simp] theorem wordDegree_cons (m : ℤ) (l : List ℤ) :
    wordDegree (m::l) = m.natAbs + wordDegree l := rfl

theorem wordDegree_append (l k : List ℤ) : wordDegree (l++k) = wordDegree l + wordDegree k := by
  simp [wordDegree]

/-- The actual finite-degree trace polynomial subspace. -/
def traceSpan (N d : ℕ) : Submodule ℂ C(SUN N,ℂ) :=
  Submodule.span ℂ {f | ∃ l, wordDegree l ≤ d ∧ f = traceWord N l}

variable {N d e : ℕ}

theorem traceWord_mem_traceSpan (l : List ℤ) (hd : wordDegree l ≤ d) :
    traceWord N l ∈ traceSpan N d := Submodule.subset_span ⟨l,hd,rfl⟩

theorem traceSpan_mono (h : d ≤ e) : traceSpan N d ≤ traceSpan N e := by
  apply Submodule.span_le.mpr
  intro f hf
  obtain ⟨l,hl,he⟩ := hf
  rw [he]
  exact traceWord_mem_traceSpan l (hl.trans h)

theorem one_mem_traceSpan : (1 : C(SUN N,ℂ)) ∈ traceSpan N d :=
  traceWord_mem_traceSpan [] (by simp)

theorem tracePower_mem_traceSpan (m : ℤ) : tracePower (N := N) m ∈ traceSpan N m.natAbs := by
  simpa using (traceWord_mem_traceSpan (N := N) [m] (by simp : wordDegree [m] ≤ m.natAbs))

theorem traceSpan_mul {f g : C(SUN N,ℂ)}
    (hf : f ∈ traceSpan N d) (hg : g ∈ traceSpan N e) :
    f*g ∈ traceSpan N (d+e) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l,hl,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k,hk,rfl⟩ := hg
      rw [← traceWord_append]
      apply traceWord_mem_traceSpan
      rw [wordDegree_append]
      omega
    | zero => simp
    | add u v hu hv ihu ihv => rw [mul_add]; exact Submodule.add_mem _ ihu ihv
    | smul c u hu ihu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihu
  | zero => simp
  | add u v hu hv ihu ihv => rw [add_mul]; exact Submodule.add_mem _ ihu ihv
  | smul c u hu ihu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihu

private theorem traceWord_star (l : List ℤ) :
    star (traceWord N l) = traceWord N (l.map Neg.neg) := by
  induction l with
  | nil => simp
  | cons m l ih => simp [star_mul,← tracePower_neg,ih,mul_comm]

private theorem wordDegree_map_neg (l : List ℤ) : wordDegree (l.map Neg.neg) = wordDegree l := by
  simp [wordDegree,List.map_map,Function.comp_def]

theorem traceSpan_star {f : C(SUN N,ℂ)} (hf : f ∈ traceSpan N d) :
    star f ∈ traceSpan N d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l,hl,rfl⟩ := hf
    rw [traceWord_star]
    exact traceWord_mem_traceSpan _ (by rwa [wordDegree_map_neg])
  | zero => simp
  | add u v hu hv ihu ihv => rw [star_add]; exact Submodule.add_mem _ ihu ihv
  | smul c u hu ihu => rw [star_smul]; exact Submodule.smul_mem _ _ ihu

private theorem traceLaplaceNat_mem (n : ℕ) : traceLaplaceNat N n ∈ traceSpan N n := by
  unfold traceLaplaceNat
  apply Submodule.sub_mem
  · apply Submodule.smul_mem
    simpa using (tracePower_mem_traceSpan (N := N) (n : ℤ))
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro r hr
    apply traceSpan_mono ?_ (traceSpan_mul (tracePower_mem_traceSpan _) (tracePower_mem_traceSpan _))
    simp only [Int.natAbs_natCast]
    have hr' := Finset.mem_range.mp hr
    omega

theorem traceLaplace_mem (m : ℤ) : traceLaplace N m ∈ traceSpan N m.natAbs := by
  cases m with
  | ofNat n => exact traceLaplaceNat_mem n
  | negSucc n => exact traceSpan_star (traceLaplaceNat_mem (n+1))

theorem traceCross_mem (m n : ℤ) : traceCross (N := N) m n ∈ traceSpan N (m.natAbs+n.natAbs) := by
  unfold traceCross
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · apply Submodule.neg_mem
    exact traceSpan_mono (Int.natAbs_add_le _ _) (tracePower_mem_traceSpan _)
  · exact Submodule.smul_mem _ _ (traceSpan_mul (tracePower_mem_traceSpan _) (tracePower_mem_traceSpan _))

theorem wordCross_mem (hN : 0 < N) (m : ℤ) (l : List ℤ) :
    wordCross N m l ∈ traceSpan N (m.natAbs+wordDegree l) := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [wordCross_cons hN]
    apply Submodule.add_mem
    · apply traceSpan_mono ?_ (traceSpan_mul (traceCross_mem m n) (traceWord_mem_traceSpan l le_rfl))
      simp; omega
    · apply traceSpan_mono ?_ (traceSpan_mul (tracePower_mem_traceSpan n) ih)
      simp; omega

theorem wordLaplace_mem (hN : 0 < N) (l : List ℤ) :
    wordLaplace N l ∈ traceSpan N (wordDegree l) := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [wordLaplace_cons hN, two_mul]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (traceSpan_mul (traceLaplace_mem m) (traceWord_mem_traceSpan l le_rfl))
      (Submodule.add_mem _ (wordCross_mem hN m l) (wordCross_mem hN m l)))
      (traceSpan_mul (tracePower_mem_traceSpan m) ih)

theorem traceSpan_isClass {f : C(SUN N,ℂ)} (hf : f ∈ traceSpan N d) : CompactHarmonic.IsCentral f := by
  rw [isCentral_iff_conj_apply]
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l,_,rfl⟩ := hf
    exact isCentral_iff_conj_apply.mp (traceWord_isClass l)
  | zero => intro g v; rfl
  | add f g hf hg ihf ihg => intro x v; simp only [ContinuousMap.add_apply,ihf x v,ihg x v]
  | smul c f hf ih => intro x v; simp only [ContinuousMap.smul_apply,ih x v]

/-- Every trace polynomial in the filtration is twice differentiable along
each of the actual frame motions. -/
theorem traceSpan_le_flowC2 (hN : 0 < N) : traceSpan N d ≤ flowC2 (groupMotion hN) := by
  apply Submodule.span_le.mpr
  intro f hf
  obtain ⟨l,_,he⟩ := hf
  rw [he]
  exact traceWord_mem_flowC2 hN l

/-- The actual Casimir on the trace span, with ambient continuous-function codomain. -/
def spanLaplaceAmbient (hN : 0 < N) (d : ℕ) :
    traceSpan N d →ₗ[ℂ] C(SUN N,ℂ) :=
  (flowLaplace (groupMotion hN) (groupMotion_zero hN)).comp
    (Submodule.inclusion (traceSpan_le_flowC2 hN))

theorem spanLaplaceAmbient_mem (hN : 0 < N) (f : C(SUN N,ℂ)) (hf : f ∈ traceSpan N d) :
    spanLaplaceAmbient hN d ⟨f,hf⟩ ∈ traceSpan N d := by
  let B := (traceSpan N d).comap (spanLaplaceAmbient hN d)
  have hle : traceSpan N d ≤ B.map (traceSpan N d).subtype := by
    apply Submodule.span_le.mpr
    intro g hg
    obtain ⟨l,hl,he⟩ := hg
    subst g
    let x : traceSpan N d := ⟨traceWord N l,traceWord_mem_traceSpan l hl⟩
    refine Submodule.mem_map.mpr ⟨x,?_,rfl⟩
    change flowLaplace (groupMotion hN) (groupMotion_zero hN) ⟨traceWord N l,_⟩ ∈ traceSpan N d
    rw [wordLaplace_eq_flowLaplace]
    exact traceSpan_mono hl (wordLaplace_mem hN l)
  obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (hle hf)
  have hxe : x = (⟨f,hf⟩ : traceSpan N d) := Subtype.ext he
  exact hxe ▸ hx

/-- The true Casimir restricts to a linear endomorphism of every
finite-degree filtration space. -/
def spanLaplace (hN : 0 < N) (d : ℕ) : Module.End ℂ (traceSpan N d) :=
  (spanLaplaceAmbient hN d).codRestrict _ (fun f => spanLaplaceAmbient_mem hN f.val f.prop)

theorem spanLaplace_apply (hN : 0 < N) (d : ℕ) (f : traceSpan N d) :
    (spanLaplace hN d f).val =
      flowLaplace (groupMotion hN) (groupMotion_zero hN) ⟨f.val,traceSpan_le_flowC2 hN f.prop⟩ := rfl

theorem spanLaplace_apply_word (hN : 0 < N) (l : List ℤ) (hl : wordDegree l ≤ d) :
    (spanLaplace hN d ⟨traceWord N l, traceWord_mem_traceSpan l hl⟩).val = wordLaplace N l := by
  rw [spanLaplace_apply,wordLaplace_eq_flowLaplace]

theorem integral_spanLaplace_zero (hN : 0 < N) (f : traceSpan N d) :
    (∫ g, (spanLaplace hN d f).val g ∂sunHaar N) = 0 := by
  rw [spanLaplace_apply]
  exact integral_flowLaplace_zero _ (sunHaar N) (continuous_groupMotion hN)
    (groupMotion_zero hN) _

private theorem remove_zero_exponents (l : List ℤ) :
    ∃ k : List ℤ, (∀ m ∈ k, m ≠ 0) ∧ wordDegree k ≤ wordDegree l ∧
      ∃ c : ℂ, traceWord N l = c • traceWord N k := by
  induction l with
  | nil => exact ⟨[],by simp,le_rfl,1,by simp⟩
  | cons m l ih =>
    obtain ⟨k,hk,hdeg,c,hc⟩ := ih
    by_cases hm : m=0
    · subst m
      refine ⟨k,hk,by simpa using hdeg,(N:ℂ)*c,?_⟩
      rw [traceWord_cons, tracePower_zero,hc]
      ext g
      simp [smul_eq_mul,mul_assoc,mul_comm]
    · refine ⟨m::k,?_ ,by simp; omega,c,?_⟩
      · intro n hn
        rcases List.mem_cons.mp hn with rfl|hn
        · exact hm
        · exact hk n hn
      · rw [traceWord_cons,traceWord_cons,hc,mul_smul_comm]

private theorem length_le_wordDegree (l : List ℤ) (hl : ∀ m ∈ l, m ≠ 0) :
    l.length ≤ wordDegree l := by
  induction l with
  | nil => simp
  | cons m l ih =>
    have hm : 0 < m.natAbs := Int.natAbs_pos.mpr (hl m List.mem_cons_self)
    have he := ih (fun n hn => hl n (List.mem_cons_of_mem _ hn))
    simp
    omega

private theorem abs_le_wordDegree {l : List ℤ} {m : ℤ} (hm : m ∈ l) :
    m.natAbs ≤ wordDegree l := by
  induction l with
  | nil => simp at hm
  | cons n l ih =>
    rcases List.mem_cons.mp hm with rfl|hm'
    · simp
    · have hh := ih hm'; simp; omega

private abbrev BoundedWordIndex (d : ℕ) := Σ n : Fin (d+1), (Fin n.val → Fin (2*d+1))

private def boundedWord (d : ℕ) (i : BoundedWordIndex d) : List ℤ :=
  List.ofFn (fun j : Fin i.1.val => ((i.2 j).val : ℤ) - d)

private theorem boundedWord_surj (l : List ℤ) (hd : wordDegree l ≤ d)
    (hl : ∀ m ∈ l, m ≠ 0) : ∃ i : BoundedWordIndex d, boundedWord d i = l := by
  let n : Fin (d+1) := ⟨l.length,by have h := length_le_wordDegree l hl; omega⟩
  let enc (j : Fin n.val) : Fin (2*d+1) :=
    ⟨(l.get j + (d : ℤ)).toNat,by
      have h := (abs_le_wordDegree (List.get_mem l j)).trans hd
      omega⟩
  refine ⟨⟨n,enc⟩,?_⟩
  change List.ofFn (fun j : Fin l.length => ((enc j).val : ℤ) - d) = l
  calc
    _ = List.ofFn (fun j : Fin l.length => l.get j) := by
      congr 1
      funext j
      have h := (abs_le_wordDegree (List.get_mem l j)).trans hd
      change ((l.get j + (d : ℤ)).toNat : ℤ) - d = l.get j
      omega
    _ = l := List.ofFn_get l

/-- Each trace-polynomial filtration is finite dimensional. After removing
zero exponents, the remaining words are contained in the finite index
of all words of length at most d with exponents in [-d,d]. -/
instance finiteDimensional_traceSpan (N d : ℕ) : FiniteDimensional ℂ (traceSpan N d) := by
  let S := Submodule.span ℂ (Set.range (fun i : BoundedWordIndex d => traceWord N (boundedWord d i)))
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hle : traceSpan N d ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hd,rfl⟩
    obtain ⟨k,hk,hdeg,c,hc⟩ := remove_zero_exponents (N := N) l
    obtain ⟨i,hi⟩ := boundedWord_surj k (hdeg.trans hd) hk
    rw [hc,← hi]
    exact Submodule.smul_mem S c (Submodule.subset_span ⟨i,rfl⟩)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
