module

public import TruthMines.Results.PowerTwists.HeightRange
public import TruthMines.Results.RationalTwists.Transport
public import TruthMines.Core.NumberTheory.PowerFree.FiniteCounting

/-!
# The radical estimate for the large power factors

The cover pays for each denominator parameter once. The saving on
the extracted power cancels the slack in the signed triple count
uniformly in the height and the relative label budget.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

open TruthMines.Core.NumberTheory.AbcCounting

private lemma combine_radical {r N : ℕ} {h H K C v V a g z β δ : ℝ} (hn : r+1 ≤ N)
    (hp : 0 < H) (hh : H ≤ h) (hk : 0 < K) (hc : 0 < C) (hz : 0 < z)
    (hv : 0 ≤ v) (hv' : v ≤ V) (ha : 0 ≤ a)
    (hg : g ≤ K*h^(N-(r+1))) (hb : a*H^δ ≤ C*H^r*z^β) :
    g*(a*v) ≤ K*C*V*z^β/(H*H^δ) * h^N := by
  have hh' := hp.trans_le hh
  have hvp := hv.trans hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = g * (a*H^δ) * v * H := by ring
    _ ≤ K*h^(N-(r+1)) * (C*H^r*z^β) * V * H := by gcongr
    _ = K*C*V*z^β * (h^(N-(r+1)) * H^(r+1)) := by rw [pow_succ H]; ring
    _ ≤ K*C*V*z^β * (h^(N-(r+1)) * h^(r+1)) := by gcongr
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hn]

variable {F : ℤ[X]} (f : Pullback F) {m : ℕ} {β : ℝ}

def largeFactor (m : ℕ) (H V z : ℝ) (p : Point) :=
  regular f p ∧ ∃ (s : Fin m → ℕ) (y l d : ℕ), Split F p s y l d ∧
    InRange F m H z p y ∧ (∏ i, (s i:ℝ)) ≤ V ∧ H*z ≤ (y:ℝ)^m

theorem large_count (hm : 0 < m) (ha : 0 < β) (hg : 1 < (m:ℝ)*(1-β)) :
    ∃ B : ℝ, 0 < B ∧ ∀ H V z : ℝ, 1 ≤ H → 0 < V → 0 < z →
      Bound (largeFactor f m H V z) (B*V*H*z^β) := by
  obtain ⟨δ,hd,hu,he⟩ := interpolation_room hm hg
  obtain ⟨A,hA,h⟩ := count_radicals f hd
  obtain ⟨K,hK,hg'⟩ := support_bound f hm
  obtain ⟨C,hC,hc⟩ := form_estimates F
  have hcp := zero_lt_one.trans_le hC
  refine ⟨A*K*C,by positivity,?_⟩
  intro H V z hH hv hz S hs
  have hp := zero_lt_one.trans_le hH
  let U := K*C*V*z^β/(H*H^δ)
  apply (h H U hH (by unfold U; positivity) S ?_).trans_eq
  · rw [rpow_add hp,rpow_two]
    unfold U
    field_simp
  intro p hps
  obtain ⟨hr,s,y,l,d,split,u,hs',hy⟩ := hs p hps
  obtain ⟨g,_,h₁,h₂⟩ := hg' p hr s y l d split
  have hh := Nat.cast_le (α := ℝ) |>.mpr (reduced_support f hr h₂).rad_le
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_prod] at hh
  refine ⟨hr,u.upper,hh.trans (combine_radical (degree_space f le_rfl) hp u.lower hK
    hcp hz (by positivity) hs' (by positivity) h₁ ?_)⟩
  obtain ⟨ha',hb⟩ := hc hp u
  rw [split.value,Nat.cast_mul,Nat.cast_pow] at ha' hb
  exact radical_discount (by positivity) hz (Nat.one_le_cast.mpr u.root)
    hp.le hy ha' hb ha.le hd hu he

end PowerTwists
