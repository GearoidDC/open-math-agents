import E889UpperPrimeKeys

/-! Sparse numerical keys witness nonzero and nonproportional ordinary
columns in the order-five projective sieve. -/
namespace Erdos889.UpperPeriodic.PrimeKeys
open HighPanel

def fieldColumn (b : ℕ) := vector5 geometry (HighPanel.projected geometry b)

theorem field_nonzero {b : ℕ} (non : key b≠0) : fieldColumn b≠0 := by
  apply vector_ne_zero geometry rfl
  rwa [←key_eq_code]

theorem field_different {b c : ℕ} (ne : key b≠key c) :
    ProjectiveSieve.key (fieldColumn b) ≠ ProjectiveSieve.key (fieldColumn c) := by
  apply key_ne_of_code_ne geometry rfl
  rwa [←key_eq_code,←key_eq_code]

theorem local_different {start len b c : ℕ} {entries : List Entry}
    (low : 672<start) (high : start+len≤451794) (cover : entries.map Prod.fst=bases start len)
    (keys : ∀ e∈entries, key e.1=e.2 ∧ e.2≠0) (unique : (entries.map Prod.snd).Nodup)
    (bprime : start≤b ∧ b<start+len ∧ b.Prime) (cprime : start≤c ∧ c<start+len ∧ c.Prime)
    (ne : b≠c) : ProjectiveSieve.key (fieldColumn b) ≠ ProjectiveSieve.key (fieldColumn c) := by
  have found {p : ℕ} (range : start≤p ∧ p<start+len ∧ p.Prime) : ∃ e∈entries, e.1=p := by
    have h := (mem_bases low high).mpr range
    rwa [←cover,List.mem_map] at h
  obtain ⟨x,hx,rfl⟩ := found bprime
  obtain ⟨y,hy,rfl⟩ := found cprime
  apply field_different
  intro equal
  rw [(keys x hx).1,(keys y hy).1] at equal
  exact ne (congrArg Prod.fst (List.inj_on_of_nodup_map unique hx hy equal))

end Erdos889.UpperPeriodic.PrimeKeys
#print axioms Erdos889.UpperPeriodic.PrimeKeys.local_different
