module

public import TruthMines.Results.ErgoregionNullLifetime.Statement
import TruthMines.Results.ErgoregionNullLifetime.Compact
import TruthMines.Results.ErgoregionNullLifetime.Contact

/-! A complete stationary null leaf with compact spatial closure forces
a critical zero of the stationary Killing norm. -/
noncomputable section
open Set
open TruthMines.Core.Geometry.Lorentzian GeodesicExponential
namespace TruthMines.Results.ErgoregionNullLifetime

/-- The critical zero alternative or an incomplete generator on the
original leaf, with explicit endpoint in the strict ergoregion. -/
public theorem lifetime : Claim.lifetime := by
  intro E M _ _ _ _ _ _ _ _ G D hs ht T N τ Φ S Λ dim met hΛ ein hT hk split
    ne inv compact leaf
  have stable : ∀ r, MapsTo (Φ r) (closure S) (closure S) :=
    fun r => (inv r).closure (Φ r).continuous
  obtain ⟨m,nn,lower,nonempty,cm⟩ := split.cut_minimum hT leaf stable ne compact
  rcases split.uniform_rate met ht hT hk leaf stable lower hΛ nn nonempty cm with
    ⟨p,⟨hp,z⟩,zero,critical⟩ | ⟨c,pos,formula,bound⟩
  · refine ⟨p,hp.1,z,?_⟩
    dsimp only
    rw [hp.2]
    exact ⟨nn,lower,.inl ⟨zero,critical⟩⟩
  have hasMin : (minima G.toPseudoRiemannianMetric T S m).Nonempty :=
    nonempty.mono fun _ h => h.1
  obtain ⟨p,⟨hp,z⟩,nz,absent⟩ :=
    split.incomplete met ht hT hk leaf dim lower ein pos bound stable hasMin cm
  have here := minimum_on_leaf split met ht hT hk leaf dim lower ein hp (pos.trans_le (bound _ hp)) nz
  obtain ⟨r,hr⟩ := normal_acceleration met ht hT hk leaf lower hp
    (incident_original N here) (leaf p here).1
  have nr : r ≠ 0 := fun e => nz (hr.trans (by rw [e,zero_smul]))
  refine ⟨p,hp.1,z,?_⟩
  dsimp only
  rw [hp.2]
  refine ⟨nn,lower,.inr ⟨here,⟨r,nr,hr⟩,1/c,by positivity,absent,?_⟩⟩
  intro pm
  rw [formula pm,one_div,inv_div]

end TruthMines.Results.ErgoregionNullLifetime
