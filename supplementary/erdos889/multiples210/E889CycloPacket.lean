import E889CycloVerifier
import E889PackedTwelfth

/-! A compact certificate couples a twelfth-power shape with one
smoothness panel for each cyclotomic factor. -/
namespace Erdos889.CycloPacket
open PowerResidues ResidueBranches

structure Cell where
  width : ℕ
  shape : Packet width
  left : CycloPanel.Panel
  right : CycloPanel.Panel

def valid (D : ℕ) (c : Cell) : Bool :=
  decide (good D c.shape) && CycloPanel.check D c.shape.R c.shape.d false c.left &&
    CycloPanel.check D c.shape.R c.shape.d true c.right

theorem close {D : ℕ} (c : Cell) (ok : valid D c = true) : EmptyClass D c.shape.R := by
  intro n big sol res
  unfold valid at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨proof,left⟩,right⟩ := ok
  obtain ⟨z,eq⟩ := c.shape.shape proof res sol
  have large : 1<z := by
    by_contra! lo
    have h := Nat.mul_le_mul_left c.shape.d (Nat.pow_le_pow_left lo 12)
    simp only [one_pow,mul_one] at h
    omega
  exact CycloPanel.obstruct res proof.1 large sol eq c.left c.right left right

theorem covered {D : ℕ} (cells : List Cell) (ok : cells.all (valid D) = true) :
    ∀ r ∈ cells.map (fun c => c.shape.R), EmptyClass D r := by
  intro r mem
  obtain ⟨c,hm,rfl⟩ := List.mem_map.mp mem
  exact close c (List.all_eq_true.mp ok c hm)

end Erdos889.CycloPacket
#print axioms Erdos889.CycloPacket.covered
