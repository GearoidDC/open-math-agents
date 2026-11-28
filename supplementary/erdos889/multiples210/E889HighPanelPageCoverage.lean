import E889HighPanelCharacters

/-! Short packed pages prove prime coverage without a global direct-address
lookup at each composite integer. -/
namespace Erdos889.HighPanel

def PrimeSpan (p : Panel) (count lo hi : ℕ) : Prop :=
  ∀ (b : ℕ), lo ≤ b → b < hi → b.Prime → ∃ i, i<count ∧ p.bases.get i=b

def addressOK (p : Panel) (count b t : ℕ) : Bool :=
  decide ((1<t ∧ t<b ∧ t∣b) ∨ (t<count ∧ p.bases.get t=b))

theorem prime_page (p : Panel) {count lo len : ℕ} (w packed : ℕ)
    (ok : ∀ j : Fin len, addressOK p count (lo+j.val) (digit w packed j.val)=true) :
    PrimeSpan p count lo (lo+len) := by
  intro b low high prime
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le low
  have cert := of_decide_eq_true (ok ⟨d,by omega⟩)
  change (1<digit w packed d ∧ digit w packed d<lo+d ∧ digit w packed d∣lo+d) ∨
      (digit w packed d<count ∧ p.bases.get (digit w packed d)=lo+d) at cert
  rcases cert with ⟨gt,lt,dv⟩|found
  · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  · exact ⟨_,found⟩

theorem prime_join {p : Panel} {count a b c : ℕ} (left : PrimeSpan p count a b)
    (right : PrimeSpan p count b c) : PrimeSpan p count a c := by
  intro n lo hi pr
  by_cases h : n<b
  · exact left n lo h pr
  · exact right n (by omega) hi pr

end Erdos889.HighPanel
