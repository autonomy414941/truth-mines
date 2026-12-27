module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterArithmetic

/-! Comparison and Euclidean remainder by a bounded-magnitude unary
register program. Every primitive is the verified register language;
the remainder runs polynomially in the input magnitudes, which are
polynomial for the prime residues. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Set the marker to one exactly when x is at least p, using
saturating subtraction in a separate temporary register. -/
def markGE (x p flag tmp : S) (hp : p ≠ tmp) : RegCmd S A :=
  .seq (.copy p tmp hp)
    (.seq (.sub x tmp) (.seq (.clear flag)
      (.seq (.ifNonzero tmp .skip (.inc flag)) (.clear tmp))))

theorem markGE_exec (M : Registers S A) (x p flag tmp : S)
    (hxt : x ≠ tmp) (hpt : p ≠ tmp) (hft : flag ≠ tmp) (ht : M.scalar tmp = 0) :
    ∃ t ≤ 10*(M.scalar x+M.scalar p+M.scalar flag+1),
      RegExec (markGE x p flag tmp hpt) M
        (M.setScalar flag (if M.scalar p ≤ M.scalar x then 1 else 0)) t := by
  let N₁ := M.setScalar tmp (M.scalar p)
  let N₂ := N₁.setScalar tmp (M.scalar p-M.scalar x)
  let N₃ := N₂.setScalar flag 0
  let b := (if M.scalar p ≤ M.scalar x then 1 else 0)
  let N₄ := N₃.setScalar flag b
  have h₁ := RegExec.copy M p tmp hpt
  rw [ht, mul_zero, zero_add] at h₁
  have h1x : N₁.scalar x = M.scalar x := Registers.scalar_set_ne _ hxt _
  have h1t : N₁.scalar tmp = M.scalar p := by simp [N₁]
  have h₂ := RegExec.sub N₁ x tmp
  rw [h1x,h1t] at h₂
  have h2f : N₂.scalar flag = M.scalar flag := by
    rw [Registers.scalar_set_ne _ hft, Registers.scalar_set_ne _ hft]
  have h₃ := RegExec.clear N₂ flag
  rw [h2f] at h₃
  have h3t : N₃.scalar tmp = M.scalar p-M.scalar x := by
    rw [Registers.scalar_set_ne _ (Ne.symm hft), Registers.scalar_set_same]
  have h3f : N₃.scalar flag = 0 := by simp [N₃]
  have h₄ : RegExec (.ifNonzero tmp .skip (.inc flag)) N₃ N₄ 2 := by
    by_cases hb : M.scalar p ≤ M.scalar x
    · have hh := RegExec.ifFalse (show N₃.scalar tmp = 0 by rw [h3t]; omega)
        (RegExec.inc N₃ flag) (p := (.skip : RegCmd S A))
      simpa [N₄,b,hb,h3f] using hh
    · have he : N₄ = N₃ := by
        dsimp [N₄,b]
        rw [ite_eq_right hb, ← h3f, Registers.setScalar_self]
      rw [he]
      exact RegExec.ifTrue (by rw [h3t]; omega) (RegExec.skip N₃)
  have h4t : N₄.scalar tmp = M.scalar p-M.scalar x := by
    rw [Registers.scalar_set_ne _ (Ne.symm hft),h3t]
  have h₅ := RegExec.clear N₄ tmp
  rw [h4t] at h₅
  have he : N₄.setScalar tmp 0 = M.setScalar flag b := by
    dsimp [N₄,N₃,N₂,N₁]
    simp only [Registers.setScalar_idem]
    rw [Registers.setScalar_comm _ hft, Registers.setScalar_idem, ← ht, Registers.setScalar_self]
  rw [he] at h₅
  have h := RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ (RegExec.seq h₄ h₅)))
  refine ⟨_, ?_, h⟩
  omega

/-- Iterate subtraction while the marker says that x is at least p. -/
def modLoop (x p flag tmp : S) (hpt : p ≠ tmp) : RegCmd S A :=
  .whileNonzero flag (.seq (.sub p x) (markGE x p flag tmp hpt))

/-- The loop consumes only polynomially many instructions in the
magnitudes of x and p, computes the actual Euclidean residue, and
leaves the marker and temporary registers zero. -/
theorem modLoop_exec (M : Registers S A) (x p flag tmp : S)
    (hxp : x ≠ p) (hxf : x ≠ flag) (hxt : x ≠ tmp) (hpf : p ≠ flag)
    (hpt : p ≠ tmp) (hft : flag ≠ tmp) (hp : 0 < M.scalar p)
    (hf : M.scalar flag = (if M.scalar p ≤ M.scalar x then 1 else 0))
    (ht : M.scalar tmp = 0) :
    ∃ t ≤ 20*(M.scalar x+M.scalar p+3)*(M.scalar x+1),
      RegExec (modLoop x p flag tmp hpt) M
        ((M.setScalar x (M.scalar x % M.scalar p)).setScalar flag 0) t := by
  generalize hx : M.scalar x = n at hf ⊢
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
      by_cases hb : M.scalar p ≤ n
      · have hf1 : M.scalar flag = 1 := by simpa [hb] using hf
        let N₁ := M.setScalar x (n-M.scalar p)
        have h₁ := RegExec.sub M p x
        rw [hx] at h₁
        have h1x : N₁.scalar x = n-M.scalar p := by simp [N₁]
        have h1p : N₁.scalar p = M.scalar p := Registers.scalar_set_ne _ (Ne.symm hxp) _
        have h1f : N₁.scalar flag = 1 := by rw [Registers.scalar_set_ne _ (Ne.symm hxf),hf1]
        have h1t : N₁.scalar tmp = 0 := by rw [Registers.scalar_set_ne _ (Ne.symm hxt),ht]
        let N₂ := N₁.setScalar flag (if N₁.scalar p ≤ N₁.scalar x then 1 else 0)
        obtain ⟨t, htb, h₂⟩ := markGE_exec N₁ x p flag tmp hxt hpt hft h1t
        have h2x : N₂.scalar x = n-M.scalar p := by rw [Registers.scalar_set_ne _ hxf,h1x]
        have h2p : N₂.scalar p = M.scalar p := by rw [Registers.scalar_set_ne _ hpf,h1p]
        have h2f : N₂.scalar flag = (if N₂.scalar p ≤ n-M.scalar p then 1 else 0) := by
          rw [Registers.scalar_set_same,h1p,h1x,h2p]
        have h2t : N₂.scalar tmp = 0 := by rw [Registers.scalar_set_ne _ (Ne.symm hft),h1t]
        obtain ⟨u, hub, h₃⟩ := ih (n-M.scalar p) (by omega) N₂ (by rw [h2p]; exact hp)
          h2t h2x h2f
        rw [h2p] at hub h₃
        have he : (N₂.setScalar x ((n-M.scalar p) % M.scalar p)).setScalar flag 0 =
            (M.setScalar x (n%M.scalar p)).setScalar flag 0 := by
          dsimp [N₂,N₁]
          rw [← Nat.mod_eq_sub_mod hb, Registers.setScalar_comm _ (Ne.symm hxf)]
          simp only [Registers.setScalar_idem]
        rw [he] at h₃
        have hh := RegExec.whileTrue (show 0 < M.scalar flag by omega) (RegExec.seq h₁ h₂) h₃
        rw [h1x,h1p,h1f] at htb
        have hu : u ≤ 20*(n+M.scalar p+3)*n := hub.trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
        have ht' : 1+((8*M.scalar p+3)+t) ≤ 20*(n+M.scalar p+3) := by omega
        refine ⟨_, ?_, hh⟩
        calc
          _ ≤ 20*(n+M.scalar p+3)+20*(n+M.scalar p+3)*n := Nat.add_le_add ht' hu
          _ = _ := by ring
      · have hlt : n < M.scalar p := by omega
        have hf0 : M.scalar flag = 0 := by simpa [hb] using hf
        rw [Nat.mod_eq_of_lt hlt, ← hx, Registers.setScalar_self, ← hf0, Registers.setScalar_self]
        refine ⟨1, ?_, RegExec.whileFalse hf0⟩
        have : 1 ≤ 20*(M.scalar x+M.scalar p+3) := by omega
        exact this.trans (Nat.le_mul_of_pos_right _ (by omega))

/-- General positive-modulus remainder routine, computing the marker
before entering the loop and restoring the scratch registers. -/
def modRegister (x p flag tmp : S) (hpt : p ≠ tmp) : RegCmd S A :=
  .seq (markGE x p flag tmp hpt) (modLoop x p flag tmp hpt)

theorem modRegister_exec (M : Registers S A) (x p flag tmp : S)
    (hxp : x ≠ p) (hxf : x ≠ flag) (hxt : x ≠ tmp) (hpf : p ≠ flag)
    (hpt : p ≠ tmp) (hft : flag ≠ tmp) (hp : 0 < M.scalar p)
    (ht : M.scalar tmp = 0) (hf : M.scalar flag = 0) :
    ∃ t ≤ 30*(M.scalar x+M.scalar p+3)*(M.scalar x+1),
      RegExec (modRegister x p flag tmp hpt) M
        (M.setScalar x (M.scalar x % M.scalar p)) t := by
  let N := M.setScalar flag (if M.scalar p ≤ M.scalar x then 1 else 0)
  obtain ⟨n, hn, h₁⟩ := markGE_exec M x p flag tmp hxt hpt hft ht
  have hx' : N.scalar x = M.scalar x := Registers.scalar_set_ne _ hxf _
  have hp' : N.scalar p = M.scalar p := Registers.scalar_set_ne _ hpf _
  have hf' : N.scalar flag = (if N.scalar p ≤ N.scalar x then 1 else 0) := by
    rw [Registers.scalar_set_same,hp',hx']
  have ht' : N.scalar tmp = 0 := by rw [Registers.scalar_set_ne _ (Ne.symm hft),ht]
  obtain ⟨m, hm, h₂⟩ := modLoop_exec N x p flag tmp hxp hxf hxt hpf hpt hft
    (by rw [hp']; exact hp) hf' ht'
  rw [hx',hp'] at hm h₂
  have he : (N.setScalar x (M.scalar x % M.scalar p)).setScalar flag 0 =
      M.setScalar x (M.scalar x % M.scalar p) := by
    dsimp [N]
    rw [Registers.setScalar_comm _ (Ne.symm hxf), Registers.setScalar_idem]
    have hz : (M.setScalar x (M.scalar x % M.scalar p)).scalar flag = 0 :=
      (Registers.scalar_set_ne _ (Ne.symm hxf) _).trans hf
    rw [← hz, Registers.setScalar_self]
  rw [he] at h₂
  have h := RegExec.seq h₁ h₂
  refine ⟨_, ?_, h⟩
  rw [hf, Nat.add_zero] at hn
  have hnb : n ≤ 10*(M.scalar x+M.scalar p+3)*(M.scalar x+1) := by
    refine hn.trans ?_
    exact (by omega : 10*(M.scalar x+M.scalar p+1) ≤ 10*(M.scalar x+M.scalar p+3)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  calc
    _ ≤ 10*(M.scalar x+M.scalar p+3)*(M.scalar x+1)+
      20*(M.scalar x+M.scalar p+3)*(M.scalar x+1) := Nat.add_le_add hnb hm
    _ = _ := by ring

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
