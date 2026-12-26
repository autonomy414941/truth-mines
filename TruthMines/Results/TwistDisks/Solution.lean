module

public import TruthMines.Results.TwistDisks.Statement
import TruthMines.Results.TwistDisks.Circle
import TruthMines.Results.TwistDisks.Disk

namespace TruthMines.Results.TwistDisks

open HybridDensity TwistClusters Filter

public theorem manyClearDisks : Claim.manyClearDisks := by
  intro F hf hp ha hs hd hr
  obtain ⟨A,ha',hA⟩ := hp
  obtain ⟨δ,B,hδ,hδ',hB,h⟩ := hd
  let ε := δ/100
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε < 1/400 := by unfold ε;linarith
  let p : Lengths 3 ε (ε/4) :=
    ⟨⟨ε/2,ε,by positivity,by linarith⟩,2*ε,7/4,
      show ε/4 < ε/2 by linarith,by linarith,
      show ε + conductorExponent 3 (2*ε) < 7/4 by
        unfold conductorExponent; push_cast; linarith, by norm_num⟩
  obtain ⟨a,ha₀,h₁⟩ := lower (P := p.P) hf ha hs hr h hB hδ hδ' le_rfl
  obtain ⟨M,hM,h₂⟩ := upper hf ha ha' hA p hε.le (by positivity)
  let c := min (1/2) (a/(4*M))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨ε,c,(a/(2*M))^2,max 2 Q₀,hε,hc,by positivity,le_max_left _ _,?_⟩
  intro Q hQ t ht
  obtain ⟨hlarge,hQ'⟩ := max_le_iff.mp hQ
  have hn : 0 < Q := by linarith
  have hL := Real.log_pos (show 1 < Q by linarith)
  have hb := budget (F := F) ha hn.le
  have hu := (hQ₀ Q hQ').1 t ht
  have hv := (hQ₀ Q hQ').2 t ht
  obtain ⟨U,hU,hcard,hg⟩ := many (hb.card hn.le) hn
    (fun i _ => G_diff hf (ha i) p.P Q 0) (by positivity : 0 < 1/Real.log Q)
    hM hv ha₀ hu hc (min_le_left _ _) (min_le_right _ _)
  refine ⟨U,hcard,fun x hx => ⟨(hb x (hU hx)).1,(hb x (hU hx)).2,fun z hz hz' => ?_⟩⟩
  apply hg x hx z
  · rwa [mul_one_div]
  rw [G,Pi.mul_apply,Family.L,hz']
  simp

end TruthMines.Results.TwistDisks
