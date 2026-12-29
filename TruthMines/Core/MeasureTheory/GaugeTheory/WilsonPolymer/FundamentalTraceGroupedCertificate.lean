module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalTraceGraphSymmetry

/-! # Grouped exact multigraph contractions

The original Haar recurrence sums over ordered pairings. Distinct
pairings often induce the same undirected child multigraph. Grouping by
that actual child graph gives the same recurrence with integer fiber
multiplicities and avoids recursively recomputing duplicate children.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {n k : ℕ}

def normalizedContractedGraph (m : Fin (n+1)→Fin (n+1)→ℕ)
    (v : Fin (k+k)→Fin n) (σ : Equiv.Perm (Fin (k+k))) : Fin n→Fin n→ℕ :=
  normalizeTraceGraph (matrixGraphContracted m v σ)

def traceGraphPairings (k : ℕ) : Finset (Equiv.Perm (Fin (k+k))) :=
  permsOfFinset univ

theorem traceGraphPairings_eq_univ (k : ℕ) : traceGraphPairings k = univ := by
  ext σ
  simp [traceGraphPairings,mem_perms_of_finset_iff]

/-- The actual image of the pairing map on undirected child graphs. -/
def contractedGraphSupport (m : Fin (n+1)→Fin (n+1)→ℕ)
    (v : Fin (k+k)→Fin n) : Finset (Fin n→Fin n→ℕ) :=
  (traceGraphPairings k).image (normalizedContractedGraph m v)

/-- Multiplicity is the exact size of the pairing-map fiber. -/
def contractedGraphMultiplicity (m : Fin (n+1)→Fin (n+1)→ℕ)
    (v : Fin (k+k)→Fin n) (b : Fin n→Fin n→ℕ) : ℕ :=
  ((traceGraphPairings k).filter (fun σ => normalizedContractedGraph m v σ=b)).card

theorem matrixTraceGraphMoment_grouped (m : Fin (n+1)→Fin (n+1)→ℕ)
    (v : Fin (k+k)→Fin n) (hv : ∀ i,portMultiplicity v i=zeroPortCount m i) :
    matrixTraceGraphMoment m =
      (2:ℝ)^(m 0 0)*(1/((2:ℝ)^k*(k.factorial:ℝ)*((k+1).factorial:ℝ)))*
        ∑ b ∈ contractedGraphSupport m v,
          (contractedGraphMultiplicity m v b:ℝ)*matrixTraceGraphMoment b := by
  classical
  rw [matrixTraceGraphMoment_eliminate m v hv,← traceGraphPairings_eq_univ k]
  apply congrArg (fun x : ℝ =>
    (2:ℝ)^(m 0 0)*(1/((2:ℝ)^k*(k.factorial:ℝ)*((k+1).factorial:ℝ)))*x)
  calc
    _ = ∑ σ ∈ traceGraphPairings k,matrixTraceGraphMoment (normalizedContractedGraph m v σ) := by
      simp_rw [normalizedContractedGraph,matrixTraceGraphMoment_normalize]
    _ = ∑ b ∈ contractedGraphSupport m v,
          ∑ σ ∈ (traceGraphPairings k).filter (fun σ => normalizedContractedGraph m v σ=b),
            matrixTraceGraphMoment (normalizedContractedGraph m v σ) := by
      symm
      exact sum_fiberwise_of_maps_to (fun _ hσ => mem_image.mpr ⟨_,hσ,rfl⟩) _
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      rw [contractedGraphMultiplicity,← nsmul_eq_mul (α:=ℝ),← sum_const]
      apply sum_congr rfl
      intro σ hσ
      rw [(mem_filter.mp hσ).2]

/-- Each node may choose a vertex relabeling before the exact recurrence;
this allows a minimum-degree vertex to be removed first. The next
certificate is indexed by the actual normalized adjacency data. -/
inductive GroupedTraceCertificate : ℕ→Type where
  | zero : GroupedTraceCertificate 0
  | step {n : ℕ} (perm : Equiv.Perm (Fin (n+1))) (k : ℕ)
      (v : Fin (k+k)→Fin n)
      (next : (Fin n→Fin n→ℕ)→GroupedTraceCertificate n) :
        GroupedTraceCertificate (n+1)

def groupedTraceCertificateValue : {n : ℕ}→(Fin n→Fin n→ℕ)→
    GroupedTraceCertificate n→Option ℚ
  | _,_,.zero => some 1
  | _,m,.step perm k v next =>
      let a := relabelTraceGraph m perm
      if ∀ i,portMultiplicity v i=zeroPortCount a i then
        let val := fun b => groupedTraceCertificateValue b (next b)
        if ∀ b ∈ contractedGraphSupport a v,(val b).isSome then
          some ((2:ℚ)^(a 0 0)*(1/((2:ℚ)^k*(k.factorial:ℚ)*((k+1).factorial:ℚ)))*
            ∑ b ∈ contractedGraphSupport a v,
              (contractedGraphMultiplicity a v b:ℚ)*(val b).getD 0)
        else none
      else none

theorem groupedTraceCertificateValue_sound {n : ℕ} (m : Fin n→Fin n→ℕ)
    (cert : GroupedTraceCertificate n) (q : ℚ)
    (h : groupedTraceCertificateValue m cert=some q) :
    matrixTraceGraphMoment m=(q:ℝ) := by
  classical
  induction cert generalizing q with
  | zero =>
    simp [groupedTraceCertificateValue] at h
    simp [h.symm]
  | @step n perm k v next ih =>
    let a := relabelTraceGraph m perm
    let val := fun b => groupedTraceCertificateValue b (next b)
    change (if ∀ i,portMultiplicity v i=zeroPortCount a i then
      if ∀ b ∈ contractedGraphSupport a v,(val b).isSome then
        some ((2:ℚ)^(a 0 0)*(1/((2:ℚ)^k*(k.factorial:ℚ)*((k+1).factorial:ℚ)))*
          ∑ b ∈ contractedGraphSupport a v,
            (contractedGraphMultiplicity a v b:ℚ)*(val b).getD 0)
      else none else none)=some q at h
    split at h
    next hv =>
      split at h
      next hAll =>
        have he : ∀ b ∈ contractedGraphSupport a v,
            matrixTraceGraphMoment b=(((val b).getD 0:ℚ):ℝ) := by
          intro b hb
          cases hc : val b with
          | none =>
            have hh := hAll b hb
            simp [hc] at hh
          | some r =>
            have hh : groupedTraceCertificateValue b (next b)=some r := hc
            have hj := ih b b r hh
            simpa [hc] using hj
        have hq := Option.some.inj h
        rw [← matrixTraceGraphMoment_relabel m perm, matrixTraceGraphMoment_grouped a v hv,← hq]
        push_cast
        congr 1
        apply sum_congr rfl
        intro b hb
        rw [he b hb]
      next => contradiction
    next => contradiction

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
