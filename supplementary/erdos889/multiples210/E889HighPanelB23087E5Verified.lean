import E889BandClosure
import E889HighPanelB23087E5Bridge
import E889HighPanelB23087E5PrimeCoverage

/-! The first complete lower-band panel: a missing prime between 6500
and 23087 forces a multiple of five in its first-hit exponent. -/
namespace Erdos889.HighPanel.B23087E5

private theorem row_character (i : Fin panel.rows.size) (b : ℕ) :
    let w := panel.rows[i]
    w.q.Prime ∧ w.q≤panel.low ∧ ((w.root : ZMod w.q)^panel.order=1) ∧ (w.root : ZMod w.q)≠1 ∧
    logAt panel w b<panel.order ∧ (¬w.q∣b → (b : ZMod w.q)^((w.q-1)/panel.order)=(w.root : ZMod w.q)^(logAt panel w b)) := by
  let verified (w : Row) := w.q.Prime ∧ w.q≤panel.low ∧ ((w.root : ZMod w.q)^panel.order=1) ∧ (w.root : ZMod w.q)≠1 ∧
    logAt panel w b<panel.order ∧ (¬w.q∣b → (b : ZMod w.q)^((w.q-1)/panel.order)=(w.root : ZMod w.q)^(logAt panel w b))
  have original : verified (panel.rows[i.val]?.getD default) :=
    row_observation panel (characters_checked i.val (Nat.zero_le _) i.isLt) b
  have same : panel.rows[i.val]?.getD default=panel.rows[i] := by simp
  exact (congrArg verified same).mp original

def verifiedPanel : ProjectiveSieve.Panel 5 151 6500 23087 where
  m := panel.rows.size
  d := panel.dimensions
  q := moduli panel
  inj := unique_rows
  c i b := logAt panel panel.rows[i] b
  t i := (panel.rows[i].q-1)/5
  z i := panel.rows[i].root
  T := transform5 panel
  row_bounds i := by
    have row := row_character i 1
    have lower : ∀ j : Fin panel.rows.size, 151 < moduli panel j := by decide +kernel
    exact ⟨row.1,lower i,row.2.1⟩
  order i := ⟨(row_character i 1).2.2.1,(row_character i 1).2.2.2.1⟩
  character i b prime _ ne := (row_character i b).2.2.2.2.2 (fun dv => ne ((Nat.prime_dvd_prime_iff_eq (row_character i b).1 prime).mp dv).symm)
  fixed := fun _ mem => transforms_fixed mem
  separates := fun p r pp lo hi rp cut less => field_comparisons
    (all_primes p (by omega) (by omega) pp) (all_primes r cut (by omega) rp) lo less

theorem five_divides {n p k : ℕ} (sol : v_l 1 n=1) (pp : p.Prime) (lo : 6500<p)
    (hi : p≤23087) (kp : 0<k) (kl : k<p) (hit : p∣n+k) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) :
    5 ∣ (n+k).factorization p := by
  have sx : (n+k).primeFactors=insert p k.primeFactors := by
    rw [SecondMissing.recursive_support sol pp kp kl hit]
    congr 1
    ext b
    simp only [Finset.mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨le,pb⟩,dv⟩
      exact ⟨pb,(Nat.dvd_add_iff_right (prior b pb (le.trans_lt kl))).mpr dv,kp.ne'⟩
    · rintro ⟨pb,dv,_⟩
      have le := Nat.le_of_dvd kp dv
      exact ⟨⟨le,pb⟩,dvd_add (prior b pb (le.trans_lt kl)) dv⟩
  obtain ⟨r,rp,cut,less,cover⟩ := ProjectiveSieve.cover_offset (u:=151) (r₀:=157)
    kp kl hi (by decide) (by decide) (by decide) (by omega)
  exact verifiedPanel.forces pp lo hi rp cut less kp kl sx cover prior

end Erdos889.HighPanel.B23087E5
#print axioms Erdos889.HighPanel.B23087E5.verifiedPanel
#print axioms Erdos889.HighPanel.B23087E5.five_divides
