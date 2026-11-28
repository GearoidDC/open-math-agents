import E889HighPanel
import Mathlib.Data.ZMod.Basic

/-! Checking each finite character table once verifies its observation at
every integer base outside the witness prime. -/
namespace Erdos889.HighPanel

def rootOK (p : Panel) (j : ℕ) : Bool :=
  let w := p.rows[j]?.getD default
  decide (w.q.Prime ∧ w.q≤p.low ∧ Nat.ModEq w.q (w.root^p.order) 1 ∧ ¬Nat.ModEq w.q w.root 1)

def valueOK (p : Panel) (j a : ℕ) : Bool :=
  let w := p.rows[j]?.getD default
  let c := logAt p w a
  decide (c<p.order ∧ (a ≠ 0 → Nat.ModEq w.q (a^((w.q-1)/p.order)) (w.root^c)))

def rowOK (p : Panel) (j : ℕ) : Bool :=
  rootOK p j && (List.range (p.rows[j]?.getD default).q).all (valueOK p j)

theorem row_observation (p : Panel) {j : ℕ} (ok : rowOK p j=true) (b : ℕ) :
    let w := p.rows[j]?.getD default
    w.q.Prime ∧ w.q≤p.low ∧ ((w.root : ZMod w.q)^p.order=1) ∧ (w.root : ZMod w.q)≠1 ∧
    logAt p w b<p.order ∧ (¬w.q∣b → (b : ZMod w.q)^((w.q-1)/p.order)=(w.root : ZMod w.q)^(logAt p w b)) := by
  let w := p.rows[j]?.getD default
  obtain ⟨cert,table⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨prime,cap,rt,non⟩ := of_decide_eq_true cert
  have good := List.all_eq_true.mp table (b%w.q) (List.mem_range.mpr (Nat.mod_lt _ prime.pos))
  obtain ⟨small,seen⟩ := of_decide_eq_true good
  have eq : logAt p w (b%w.q) = logAt p w b := by simp only [logAt,Nat.mod_mod]
  refine ⟨prime,cap,?_,?_,eq ▸ small,?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr rt
  · intro h
    exact non ((ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [Nat.cast_one] using h))
  · intro unit
    have hm := seen (fun z => unit (Nat.dvd_of_mod_eq_zero z))
    rw [← eq]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr (((Nat.mod_modEq b w.q).symm.pow _).trans hm)

def killsOK (p : Panel) (b : ℕ) :=
  let v := projected p b
  (List.range p.dimensions).all (fun i => digit p.laneWidth v i % p.order == 0)

/-- A slot either locates the prime or gives a proper factor proving that
the address needs no column. -/
def covers (p : Panel) (index : Tape) (count lo i : ℕ) : Bool :=
  let b := lo+i
  let t := index.get i
  decide ((t<count ∧ p.bases.get t=b) ∨ (1<t ∧ t<b ∧ t∣b))

theorem find_prime (p : Panel) {index : Tape} {count lo n : ℕ} (prime : n.Prime)
    (start : lo≤n) (ok : covers p index count lo (n-lo)=true) :
    ∃ i, i<count ∧ p.bases.get i=n := by
  unfold covers at ok
  dsimp only at ok
  rw [Nat.add_sub_of_le start] at ok
  rcases of_decide_eq_true ok with found|⟨gt,lt,dv⟩
  · exact ⟨_,found⟩
  · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega

end Erdos889.HighPanel
#print axioms Erdos889.HighPanel.row_observation
