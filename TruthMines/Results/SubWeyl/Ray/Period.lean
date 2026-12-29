module

public import TruthMines.Results.SubWeyl.Ray.Energy

/-!
# Differencing in the full period lattice

The coefficient disappears from the correlation. Its contribution to
Cauchy–Schwarz is the complete energy on a translated rectangle.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight Finset

variable (c : Coeff) {B : Frame} {r s p t : ℝ}

theorem periods (hb : 0 < B.vol) (hp : 0 < p) (ht : 0 < t) :
    ∃ D : Finset Points, p*t*(reduce c.modl B).vol ≤ fieldAngle.loss*D.card ∧
      (∀ z ∈ D, ∃ w, z = lat c.modl w) ∧
      ∀ z ∈ D, ∀ w ∈ D, z-w ∈ B.box fieldAngle p t := by
  obtain ⟨U,hU,he⟩ := Frame.supply fieldAngle (reduce_pos c.modl hb) hp ht
  let e : Points ↪ Points := ⟨lat c.modl,lat_inj c.modl⟩
  refine ⟨U.map e,by rw [card_map]; exact hU,?_,?_⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩ := mem_map.mp hz
    exact ⟨w,rfl⟩
  · intro z hz w hw
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    change lat c.modl x - lat c.modl y ∈ _
    rw [← map_sub]
    exact ⟨by rw [lat_left]; exact (he x hx y hy).1,by rw [lat_right]; exact (he x hx y hy).2⟩

theorem period_shift (hb : 0 < B.vol) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {W : Points → ℂ} (hw : ∀ z, W z ≠ 0 → z ∈ B.box fieldAngle r s)
    (hp : 0 < p) (ht : 0 < t) (hp' : p ≤ 1) (ht' : t ≤ 1)
    (hv : fieldAngle.loss < p*t*(reduce c.modl B).vol) :
    ∃ h : Points, h ≠ 0 ∧ h ∈ (reduce c.modl B).box fieldAngle p t ∧
      ‖∑' x, c.val x * W x‖^2 ≤ allowance c.modl B (r+1) (s+1) *
        (‖corr W 0‖ * (fieldAngle.loss*(p*t*(reduce c.modl B).vol)⁻¹) +
          ‖corr W (lat c.modl h)‖) := by
  obtain ⟨D,hD,he,hh⟩ := periods c hb hp ht
  have hd : 1 < (D.card : ℝ) :=
    (lt_mul_iff_one_lt_right fieldAngle.loss_pos).mp (hv.trans_le hD)
  have hd' : 1 < D.card := by exact_mod_cast hd
  have hn : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨d,h₁,e,h₂,hne,hm⟩ := worst_shift W hd'
  obtain ⟨S,_,⟨a,ha⟩,hvS⟩ := enlarged hb hr hs hw hn
    fun a ha b hb => ⟨(hh a ha b hb).1.trans hp', (hh a ha b hb).2.trans ht'⟩
  have hS := mass_bound c hb (by positivity : 0 ≤ r+1) (by positivity : 0 ≤ s+1) S
    (fun z hz w hw => by simpa using rectangle_diff (ha z hz) (ha w hw))
  have hc := shift_weighted c.val (by
    intro x hx y
    obtain ⟨w,rfl⟩ := he x hx
    exact c.invariant y w) hvS hn (norm_nonneg _) hm
  have hi : (D.card : ℝ)⁻¹ ≤ fieldAngle.loss*(p*t*(reduce c.modl B).vol)⁻¹ := by
    have hV := reduce_pos c.modl hb
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    rw [inv_mul_le_iff₀ (zero_lt_one.trans hd), mul_comm _ fieldAngle.loss]
    exact hD
  obtain ⟨x,hx⟩ := he d h₁
  obtain ⟨y,hy⟩ := he e h₂
  have heq : lat c.modl (x-y) = d-e := by rw [map_sub,hx,hy]
  have hb' := hh d h₁ e h₂
  rw [← heq] at hb'
  refine ⟨x-y,sub_ne_zero.mpr (fun h => hne (by rw [hx,hy,h])),
    ⟨by rw [← lat_left]; exact hb'.1,by rw [← lat_right]; exact hb'.2⟩,?_⟩
  rw [heq]
  exact hc.trans (mul_le_mul hS
    (add_le_add_left (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) _)
    (by positivity) (allowance_nn _ _ (by positivity) (by positivity)))

end TruthMines.Results.SubWeyl.Ray
