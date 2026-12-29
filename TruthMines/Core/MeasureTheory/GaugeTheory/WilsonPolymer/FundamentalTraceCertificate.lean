module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalMatrixTraceGraph

/-! # Exact rational contraction certificates

Each step provides only an inventory of the actual even incident ports
and certificates for the deterministically induced smaller graphs.
The checker tests port multiplicities and computes each value itself,
rather than accepting a claimed tensor norm or claimed contraction.
It fails if a port inventory or any recursive child is invalid.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

/-- Finite contraction certificates. All ordered pairings are covered
by a child indexed by an actual permutation of the port set. -/
inductive TraceGraphCertificate : ℕ → Type where
  | zero : TraceGraphCertificate 0
  | step {n : ℕ} (k : ℕ) (v : Fin (k+k)→Fin n)
      (next : Equiv.Perm (Fin (k+k)) → TraceGraphCertificate n) :
        TraceGraphCertificate (n+1)

/-- Exact rational checker for a contraction certificate. The integer
edge data at every smaller node is determined by its parent and pair
choice; the certificate cannot substitute its own smaller graph. -/
def traceGraphCertificateValue : {n : ℕ} → (Fin n→Fin n→ℕ) →
    TraceGraphCertificate n → Option ℚ
  | _, _, .zero => some 1
  | _, m, .step k v next =>
      if ∀ i,portMultiplicity v i=zeroPortCount m i then
        let val := fun σ => traceGraphCertificateValue (matrixGraphContracted m v σ) (next σ)
        if ∀ σ ∈ permsOfFinset (univ : Finset (Fin (k+k))), (val σ).isSome then
          some ((2:ℚ)^(m 0 0)*(1/((2:ℚ)^k*(k.factorial:ℚ)*((k+1).factorial:ℚ)))*
            ∑ σ ∈ permsOfFinset (univ : Finset (Fin (k+k))),(val σ).getD 0)
        else none
      else none

/-- Soundness of the exact rational certificate: every successful
value is equal to the real integral on actual independent SU(2)
vertex Haar variables. -/
theorem traceGraphCertificateValue_sound {n : ℕ} (m : Fin n→Fin n→ℕ)
    (cert : TraceGraphCertificate n) (q : ℚ)
    (h : traceGraphCertificateValue m cert=some q) :
    matrixTraceGraphMoment m=(q:ℝ) := by
  classical
  induction cert generalizing q with
  | zero =>
    simp [traceGraphCertificateValue] at h
    simp [h.symm]
  | @step n k v next ih =>
    unfold traceGraphCertificateValue at h
    split at h
    next hv =>
      let val := fun σ => traceGraphCertificateValue (matrixGraphContracted m v σ) (next σ)
      change (if ∀ σ ∈ permsOfFinset (univ : Finset (Fin (k+k))),(val σ).isSome then
        some ((2:ℚ)^(m 0 0)*(1/((2:ℚ)^k*(k.factorial:ℚ)*((k+1).factorial:ℚ)))*
          ∑ σ ∈ permsOfFinset (univ : Finset (Fin (k+k))),(val σ).getD 0) else none) = some q at h
      split at h
      next hAll =>
        have hPerm : permsOfFinset (univ : Finset (Fin (k+k))) = univ := by
          ext σ
          simp [mem_perms_of_finset_iff]
        have he : ∀ σ, matrixTraceGraphMoment (matrixGraphContracted m v σ)=
            (((val σ).getD 0:ℚ):ℝ) := by
          intro σ
          cases hc : val σ with
          | none =>
            have hh := hAll σ (by rw [hPerm]; exact mem_univ σ)
            simp [hc] at hh
          | some r =>
            have hh : traceGraphCertificateValue (matrixGraphContracted m v σ) (next σ) =
                some r := hc
            have hj := ih σ (matrixGraphContracted m v σ) r hh
            simpa [hc] using hj
        have hq := Option.some.inj h
        rw [hPerm] at hq
        rw [matrixTraceGraphMoment_eliminate m v hv,← hq]
        push_cast
        simp_rw [he]
      next => contradiction
    next => contradiction

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
