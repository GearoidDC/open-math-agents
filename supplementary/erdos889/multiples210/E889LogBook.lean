import E889DualLeaf

/-! A finite table of discrete logarithms can be checked once and reused
for every residue of the same witness prime. -/
namespace Erdos889.LogBook

structure Entry where
  generator : ℕ
  packed : ℕ
  deriving Inhabited

abbrev Book := Array Entry

def entry (book : Book) (q : ℕ) : Entry := book[q]?.getD default
def logAt (t : Entry) (a : ℕ) := (t.packed >>> (9*a)) % 512
def log (book : Book) (q a : ℕ) := logAt (entry book q) (a%q)

def checked (t : Entry) (q : ℕ) : Bool :=
  decide (1<q ∧ Nat.ModEq q (t.generator^(q-1)) 1 ∧
    (∀ a ∈ (q-1).primeFactors, ¬Nat.ModEq q (t.generator^((q-1)/a)) 1) ∧
    ∀ i : Fin q, i.val≠0 → Nat.ModEq q i.val (t.generator^(logAt t i.val)))

def Trusted (book : Book) := ∀ q : ℕ, q<book.size → q.Prime → checked (entry book q) q = true

theorem observed {book : Book} (verified : Trusted book) {q x : ℕ} (lt : q<book.size)
    (prime : q.Prime) (unit : ¬q∣x) :
    Nat.ModEq q x ((entry book q).generator^(log book q x)) := by
  obtain ⟨_,_,_,all⟩ := of_decide_eq_true (verified _ lt prime)
  exact (Nat.mod_modEq x q).symm.trans
    (all ⟨x%q,Nat.mod_lt _ prime.pos⟩ (fun h => unit (Nat.dvd_of_mod_eq_zero h)))

end Erdos889.LogBook
#print axioms Erdos889.LogBook.observed
