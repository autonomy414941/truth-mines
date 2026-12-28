module

public import TruthMines.Results.StationaryNullConfinement.Statement
import TruthMines.Results.StationaryNullConfinement.Descent
import TruthMines.Results.StationaryNullConfinement.Reset
import TruthMines.Results.ErgoregionNullLifetime.Solution

/-! A uniform stationary-limit gap and quantitative null incompleteness. -/
noncomputable section
open Set
open TruthMines.Core.Geometry.Lorentzian GeodesicExponential
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

/-- With one confinement set, even a family of strict-ergoregion leaves
cannot accumulate at a critical zero. Every such leaf must have an
incomplete generator in the acceleration scale. -/
public theorem confinement : Claim.confinement := by
  intro E M _ _ _ _ _ _ _ _ G D hs ht T τ Φ K Λ dim met hΛ ein hT hk split compact
  obtain ⟨ε,pe,bd⟩ := uniform_gap split met ht hT hk dim ein hΛ compact
  refine ⟨ε,pe,?_⟩
  intro N S ne inv sub leaf planes pos
  -- The time-zero return map also confines the cut of the closure.
  have cm := compact_cut split hT inv compact sub
  obtain ⟨p,hp,zero,_,lower,alt⟩ := lifetime G D hs ht T N τ Φ S Λ dim met hΛ ein hT hk
    split ne inv cm leaf
  -- Each actual point gives a normalized screen launch after translation.
  have lo : ∀ q ∈ S, ε ≤ normT G.toPseudoRiemannianMetric T q := by
    intro q hq
    let r := -τ q
    obtain ⟨v,mv,hv⟩ := launch_over split leaf inv dim pos planes sub (inv r hq)
      ((split.2.2.2.1 r q).trans (add_neg_cancel _))
    have b := bd _ mv
    rw [hv] at b
    exact b.trans_eq (split.norm r q)
  have h := closure_minimal (s := S) (t := {q | ε ≤ normT G.toPseudoRiemannianMetric T q})
    (fun _ hq => lo _ hq) (isClosed_le continuous_const (normT_continuous hT _)) hp
  change ε ≤ G.form p (T p) (T p) at h
  rcases alt with ⟨a,_⟩ | ⟨here,normal,d,_,miss,formula⟩
  · exact ((pe.trans_le h).ne' a).elim
  refine ⟨p,here,zero,h,lower,normal,?_⟩
  rwa [formula (pe.trans_le h)] at miss

end TruthMines.Results.StationaryNullConfinement
