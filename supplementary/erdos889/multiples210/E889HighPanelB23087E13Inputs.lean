import E889HighPanelB23087E13
import E889HighPanelCharacters

/-! Direct address certificate for the prime columns and fixed bases. -/
namespace Erdos889.HighPanel.B23087E13
private def smallPrimes : Tape := ⟨8,#[
  0x837f716d6b67656159534f4947433d3b352f2b29251f1d1713110d0b07050302,
  0x97958b89]⟩

def fixedColumn (i : ℕ) := killsOK panel (smallPrimes.get i)
def rowIsGood := rowOK panel
theorem fixed_prime_coverage : ∀ b : Fin 152, b.val.Prime → ∃ i : Fin 36, smallPrimes.get i.val=b.val := by
  decide +kernel
end Erdos889.HighPanel.B23087E13
