import E889PrimitivePacket
import E889CycloVerifier

/-! Check a character exclusion using isolated valuation rows instead of a tuple table. -/
namespace Erdos889.ForestCharacter

structure Cell where
  power : PrimitivePacket.Power
  left : CycloPanel.Panel
  right : CycloPanel.Panel

def valid (D : ℕ) (c : Cell) : Bool :=
  decide (c.power.valid D ∧ c.power.exponent=12) &&
    CycloPanel.check D c.power.R c.power.d false c.left &&
    CycloPanel.check D c.power.R c.power.d true c.right

theorem close {D : ℕ} (c : Cell) (ok : valid D c=true) : ResidueBranches.EmptyClass D c.power.R := by
  intro n big sol res
  unfold valid at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨proof,order⟩,left⟩,right⟩ := ok
  obtain ⟨z,shape⟩ := c.power.shape proof res sol
  rw [order] at shape
  have large : 1<z := by
    by_contra! small
    have h := Nat.mul_le_mul_left c.power.d (Nat.pow_le_pow_left small 12)
    simp only [one_pow,mul_one] at h
    omega
  exact CycloPanel.obstruct res proof.1 large sol shape c.left c.right left right

end Erdos889.ForestCharacter
#print axioms Erdos889.ForestCharacter.close
